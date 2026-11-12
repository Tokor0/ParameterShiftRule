import Mathlib
import Project.ParametricUnitary

variable {A : Type*} {L : ℕ} [CStarAlgebra A]
variable {O : selfAdjoint A} {x : Fin L → selfAdjoint A}

noncomputable def paramHeisenberg (O : selfAdjoint A) (x : Fin L → selfAdjoint A) (θ : Fin L → ℝ) : A :=
  star (paramUnitary x θ : A) * O * paramUnitary x θ 

@[simp]
lemma paramHeisenberg_zero {x : Fin 0 → selfAdjoint A} {θ : Fin 0 → ℝ} :
    paramHeisenberg O x θ = O := by
  simp only [paramHeisenberg, paramUnitary_zero, OneMemClass.coe_one, star_one, one_mul, mul_one]

lemma paramHeisenberg_selfAdjoint :
    IsSelfAdjoint (paramHeisenberg O x θ) := by
  simp only [IsSelfAdjoint, paramHeisenberg, star_mul, star_star, selfAdjoint.star_val_eq, mul_assoc]
  
@[fun_prop]
lemma continuous_paramHeisenberg :
    Continuous (paramHeisenberg O x) := by
  unfold paramHeisenberg
  fun_prop

@[fun_prop]
lemma differentiable_paramHeisenberg :
    Differentiable ℝ (paramHeisenberg O x) := by
  unfold paramHeisenberg
  fun_prop
  
