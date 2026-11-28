import Mathlib.Tactic
import Mathlib
import Project.ParametricHeisenberg

variable {n L : ℕ} {A : Type*} [CStarAlgebra A]
         {O : selfAdjoint A} {x : Fin L → selfAdjoint A} {θ : Fin L → ℝ} open Real

/--
The parameter shift rule as a general statement about a continuous linear map ω : A -> ℂ
and a parametrically Heisenberg evolved self-adjoint operators in a C*-algebra A.

    ∇_θ ω(U†(θ) * O * U(θ)) =
      ∑ᵢ [ω(U†(θ + (π / 4) • eᵢ) * O * U(θ + (π / 4) • eᵢ))
         - ω(U†(θ - (π / 4) • eᵢ) * O * U(θ - (π / 4) • eᵢ))] • eᵢ

where

    U(x; θ) = ∏ᵢᴸ exp(i • Θᵢ • xᵢ)
-/
theorem parameterShiftRule (ω : A →L[ℂ] ℂ) (h : ∀ i, (x i : A) * x i = 1) :
    HasFDerivAt (ω ∘ (paramHeisenberg O x))
    (∑ i : Fin L,
      (ContinuousLinearMap.proj (R := ℝ) i).smulRight
      (ω (paramHeisenberg O x (θ + Pi.single i (π / 4))) - ω (paramHeisenberg O x (θ - Pi.single i (π / 4)))
    )) θ := by
  refine ((ω.restrictScalars ℝ).hasFDerivAt.comp θ (hasFDerivAt_paramHeisenberg' h)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, map_sum, map_smul, ContinuousLinearMap.coe_restrictScalars',
    map_sub, Complex.real_smul]

/--
The parameter shift rule as along a single coordinate.

    (∂/∂θᵢ) ω(U†(θ) * O * U(θ)) =
      ω(U†(θ + (π / 4) • eᵢ) * O * U(θ + (π / 4) • eᵢ))
         - ω(U†(θ - (π / 4) • eᵢ) * O * U(θ - (π / 4) • eᵢ))
-/
theorem parameterShiftRule_single (ω : A →L[ℂ] ℂ) (h : ∀ i, (x i : A) * x i = 1) (i : Fin L) :
    HasLineDerivAt ℝ (ω ∘ (paramHeisenberg O x))
      (ω (paramHeisenberg O x (θ + Pi.single i (π / 4))) -
      ω (paramHeisenberg O x (θ - Pi.single i (π / 4)))) θ (Pi.single i 1) := by
  refine ((parameterShiftRule ω h).hasLineDerivAt (Pi.single i 1)).congr_deriv ?_
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, ite_smul, zero_smul, one_smul, Finset.sum_ite_eq', 
    Finset.mem_univ, ite_true
  ]
