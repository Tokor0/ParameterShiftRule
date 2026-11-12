import Mathlib.Tactic
import Mathlib
import Project.ParametricUnitary

variable {n L : ℕ} {A : Type*} [CStarAlgebra A]

theorem parameter_shift_rule' (ω : A →L[ℂ] ℂ) (O : selfAdjoint A)
  (x : Fin L → selfAdjoint A) (θ : Fin L → ℝ):

  True := by
  -- ω ()
  -- (U : parametricUnitary)

