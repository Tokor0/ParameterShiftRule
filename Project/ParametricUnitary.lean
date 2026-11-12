import Mathlib.Tactic
import Mathlib
-- import Mathlib.Algebra.Star.SelfAdjoint
-- import Mathlib.Algebra.Star.Unitary
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Exponential

variable {L : ℕ} {A : Type*} [CStarAlgebra A]

open List

/-- Parametric unitary as ℝ^L -> U. Index 0 is first applied layer.
-/
noncomputable def paramUnitary (x : Fin L → selfAdjoint A) (θ : Fin L → ℝ) : unitary A :=
  (ofFn (fun i => selfAdjoint.expUnitary (θ i • x i))).reverse.prod

-- Essentially selfAdjoint.expUnitary_coe translated to paramUnitary.
@[simp]
lemma coe_paramUnitary (x : Fin L → selfAdjoint A) (θ : Fin L → ℝ) :
    paramUnitary x θ =
    (ofFn (fun i => NormedSpace.exp (Complex.I • (θ i • (x i).val)))).reverse.prod := by
  simp only [paramUnitary, Submonoid.coe_list_prod, map_reverse, map_ofFn, Function.comp_def,
    selfAdjoint.expUnitary_coe, selfAdjoint.val_smul]

-- These are very similar to the theorem proofs in List.OfFn.
@[simp, grind =]
lemma paramUnitary_zero {x : Fin 0 → selfAdjoint A} {θ : Fin 0 → ℝ} : paramUnitary x θ = 1 := by
  simp only [paramUnitary, ofFn_zero, reverse_nil, prod_nil]

lemma paramUnitary_succ {x : Fin (L + 1) → selfAdjoint A} {θ : Fin (L + 1) → ℝ} :
    paramUnitary x θ =
    paramUnitary (fun i => x i.succ) (fun i => θ i.succ) *
    (selfAdjoint.expUnitary (θ 0 • x 0)) := by
  simp only [paramUnitary, ofFn_succ, reverse_cons, prod_append, prod_cons, prod_nil, mul_one]

lemma paramUnitary_succ_last {x : Fin (L + 1) → selfAdjoint A} {θ : Fin (L + 1) → ℝ} :
    paramUnitary x θ =
    (selfAdjoint.expUnitary (θ (Fin.last L) • x (Fin.last L))) *
    paramUnitary (fun i => x i.castSucc) (fun i => θ i.castSucc) := by
  induction L with
  | zero =>
    simp only [Nat.reduceAdd, paramUnitary_succ, paramUnitary_zero, Fin.isValue, one_mul,
      Fin.last_zero, mul_one]
  | succ L ih =>
    rw [paramUnitary_succ]
    conv => rhs; rw [paramUnitary_succ]
    rw [ih]
    simp only [Fin.succ_last, Nat.succ_eq_add_one, Fin.castSucc_succ, Fin.castSucc_zero, mul_assoc]

lemma paramUnitary_add {L' : ℕ} {x : Fin (L + L') → selfAdjoint A} {θ : Fin (L + L') → ℝ} :
    paramUnitary x θ =
    (paramUnitary (fun i => x (i.natAdd L)) (fun i => θ (i.natAdd L))) *
    paramUnitary (fun i => x (i.castAdd L')) (fun i => θ (i.castAdd L')) := by
  -- simp [paramUnitary]
  induction L' with
  | zero => simp only [paramUnitary_zero, one_mul, Nat.add_zero, Fin.castAdd_zero,
      Fin.cast_eq_self]
  | succ L' ih =>
    simp only [paramUnitary_succ_last, ih, mul_assoc, Nat.add_eq, Fin.castSucc_natAdd,
      Fin.castSucc_castAdd, Fin.natAdd_last]

@[fun_prop]
lemma continuous_paramUnitary {x : Fin L → selfAdjoint A} :
    Continuous (fun θ => paramUnitary x θ) := by
  -- Technique found from source code of selfAdjoint.expUnitary.
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  simp only [continuous_induced_rng, Function.comp_def]
  induction L with
  | zero => exact continuous_const
  | succ L ih =>
    simp only [paramUnitary_succ, Submonoid.coe_mul, selfAdjoint.expUnitary_coe, selfAdjoint.val_smul]
    refine Continuous.mul ?_ ?_
    . 
      have h : Continuous fun (θ : Fin (L + 1) → ℝ) (i : Fin L) => θ i.succ := by fun_prop
      exact ih.comp h
    . fun_prop

@[fun_prop]
lemma differentiable_paramUnitary {x : Fin L → selfAdjoint A} :
    -- Note that this statement treats paramUnitary x θ as being of type A
    -- instead of unitary A. This is because Differentiable expects
    -- the codomain to be an AddCommGroup, which is true for a C*-algebra, but
    -- not its unitary group. This proof is otherwise extremely similar to continuity
    Differentiable ℝ (fun θ => (paramUnitary x θ : A)) := by
  -- let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  induction L with
  | zero => exact differentiable_const _
  | succ L ih =>
    simp only [paramUnitary_succ, Submonoid.coe_mul, selfAdjoint.expUnitary_coe, selfAdjoint.val_smul]
    refine Differentiable.mul ?_ ?_
    .
      have h : Differentiable ℝ fun (θ : Fin (L + 1) → ℝ) (i : Fin L) => θ i.succ := by fun_prop
      exact ih.comp h
    .
      simp only [smul_comm Complex.I]
      -- Split into a composition this way, so we can use some convenient lemmas
      refine Differentiable.comp
        (g := fun t : ℝ => NormedSpace.exp (t • ((Complex.I • x 0) : A)))
        (f := fun θ : Fin (L + 1) -> ℝ => θ 0) ?_ ?_
      . exact differentiable_exp_smul_const ℝ ((Complex.I • x 0) : A)
      . exact differentiable_apply 0
      
      
  

  
    

    
