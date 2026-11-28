import Mathlib.Tactic
import Mathlib
import Project.ParametricHeisenberg

variable {L : ℕ} {A : Type*} [CStarAlgebra A]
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
The parameter shift rule along a single coordinate.

    (∂/∂θᵢ) ω(U†(θ) * O * U(θ)) =
      ω(U†(θ + (π / 4) • eᵢ) * O * U(θ + (π / 4) • eᵢ))
         - ω(U†(θ - (π / 4) • eᵢ) * O * U(θ - (π / 4) • eᵢ))
-/
theorem parameterShiftRule_line (ω : A →L[ℂ] ℂ) (h : ∀ i, (x i : A) * x i = 1) (i : Fin L) :
    HasLineDerivAt ℝ (ω ∘ (paramHeisenberg O x))
      (ω (paramHeisenberg O x (θ + Pi.single i (π / 4))) -
      ω (paramHeisenberg O x (θ - Pi.single i (π / 4)))) θ (Pi.single i 1) := by
  refine ((parameterShiftRule ω h).hasLineDerivAt (Pi.single i 1)).congr_deriv ?_
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, ite_smul, zero_smul, one_smul, Finset.sum_ite_eq', 
    Finset.mem_univ, ite_true
  ]

/-
Example usage with complex square matrices.

This is the basic use case for gradient measurements in variational quantum algorithms.
The continuous linear map used here is

    ω(X) = Tr(ρ * X)

where ρ is a density matrix representing an initial state.

    ω(ρ * U†(θ) * O * U(θ))

is then the expectation value of the observable O Heisenberg evolved by the parametric circuit U(θ).
-/
variable {n : Type*} [Fintype n] [DecidableEq n]
         {x : Fin L -> selfAdjoint (Matrix n n ℂ)} {θ : Fin L -> ℝ} {O : selfAdjoint (Matrix n n ℂ)}
         
-- Matrices form a C*-algebra when using the L² operator norm
open Matrix.Norms.L2Operator in
example (h : ∀ i, (x i : Matrix n n ℂ) * x i = 1) (ρ : Matrix n n ℂ) (i : Fin L) :
    HasLineDerivAt ℝ (fun θ => (ρ * paramHeisenberg O x θ).trace)
      ((ρ * paramHeisenberg O x (θ + Pi.single i (π / 4))).trace -
        (ρ * paramHeisenberg O x (θ - Pi.single i (π / 4))).trace) θ (Pi.single i 1) :=
  parameterShiftRule_line
    ((Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.comp (ContinuousLinearMap.mul ℂ _ ρ)) h i

