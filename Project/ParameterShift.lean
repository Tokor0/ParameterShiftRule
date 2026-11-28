import Mathlib.Tactic
import Mathlib
import Project.ParametricHeisenberg

variable {n L : ℕ} {A : Type*} [CStarAlgebra A]
         {O : selfAdjoint A} {x : Fin L → selfAdjoint A} {θ : Fin L → ℝ} open Real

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
  



