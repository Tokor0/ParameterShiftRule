import Mathlib.Tactic
import Mathlib
-- import Mathlib.Algebra.Star.SelfAdjoint
-- import Mathlib.Algebra.Star.Unitary
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Exponential
import Project.Exp

variable {L : ℕ} {A : Type*} [CStarAlgebra A]
variable {x : Fin L → selfAdjoint A} {θ : Fin L → ℝ}
open List

/-- Parametric unitary as ℝ^L -> U. Index 0 is first applied layer.
-/
noncomputable def paramUnitary (x : Fin L → selfAdjoint A) (θ : Fin L → ℝ) : A :=
  (ofFn (fun i => selfAdjoint.expUnitary (θ i • x i))).reverse.prod

-- Essentially selfAdjoint.expUnitary_coe translated to paramUnitary.
lemma coe_paramUnitary :
    paramUnitary x θ =
    (ofFn (fun i => NormedSpace.exp (Complex.I • (θ i • (x i).val)))).reverse.prod := by
  simp only [paramUnitary, Submonoid.coe_list_prod, map_reverse, map_ofFn, Function.comp_def,
    selfAdjoint.expUnitary_coe, selfAdjoint.val_smul]

-- These are very similar to the theorem proofs in List.OfFn.
@[simp, grind =]
lemma paramUnitary_zero {x : Fin 0 → selfAdjoint A} {θ : Fin 0 → ℝ} : paramUnitary x θ = 1 := by
  simp only [paramUnitary, ofFn_zero, reverse_nil, prod_nil, OneMemClass.coe_one]

lemma paramUnitary_succ {x : Fin (L + 1) → selfAdjoint A} {θ : Fin (L + 1) → ℝ} :
    paramUnitary x θ =
    paramUnitary (fun i => x i.succ) (fun i => θ i.succ) *
    (selfAdjoint.expUnitary (θ 0 • x 0)) := by
  simp only [paramUnitary, ofFn_succ, reverse_cons, prod_append, prod_cons, prod_nil, mul_one, Submonoid.coe_mul,
    SubmonoidClass.coe_list_prod, map_reverse, map_ofFn, selfAdjoint.expUnitary_coe,
    selfAdjoint.val_smul]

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

lemma paramUnitary_mem_unitary : paramUnitary x θ ∈ unitary A := by
  -- Really, it's funny
  exact SetLike.coe_mem _
  -- simp only [paramUnitary]
  -- induction L with
  -- | zero => simp only [paramUnitary_zero, one_mem]
  -- | succ L ih =>
  --   simp only [paramUnitary_succ]
  --   refine mul_mem ?_ ?_
  --   . exact ih
  --   . exact SetLike.coe_mem (selfAdjoint.expUnitary (θ 0 • x 0))

@[fun_prop]
lemma continuous_paramUnitary :
    Continuous (paramUnitary x) := by
  -- Technique found from source code of selfAdjoint.expUnitary.
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  induction L with
  | zero => exact continuous_const
  | succ L ih =>
    show Continuous fun θ => paramUnitary x θ
    simp only [paramUnitary_succ, selfAdjoint.expUnitary_coe, selfAdjoint.val_smul]
    refine Continuous.mul ?_ ?_
    . 
      have h : Continuous fun (θ : Fin (L + 1) → ℝ) (i : Fin L) => θ i.succ := by fun_prop
      exact ih.comp h
    . fun_prop

@[fun_prop]
lemma differentiable_paramUnitary :
    Differentiable ℝ (paramUnitary x) := by
  -- let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  induction L with
  | zero => exact differentiable_const _
  | succ L ih =>
    show Differentiable ℝ fun θ => paramUnitary x θ
    simp only [paramUnitary_succ, selfAdjoint.expUnitary_coe, selfAdjoint.val_smul]
    refine Differentiable.mul ?_ ?_
    .
      have h : Differentiable ℝ fun (θ : Fin (L + 1) → ℝ) (i : Fin L) => θ i.succ := by fun_prop
      exact ih.comp h
    .
      simp only [smul_comm Complex.I]
      -- Split into a composition this way, so we can use some convenient lemmas
      refine Differentiable.comp
        (g := fun t : ℝ => NormedSpace.exp (t • Complex.I • (x 0 : A)))
        (f := fun θ : Fin (L + 1) -> ℝ => θ 0) ?_ ?_
      . exact differentiable_exp_smul_const ℝ ((Complex.I • x 0) : A)
      . exact differentiable_apply 0


lemma paramUnitary_eq_map_prod :
    paramUnitary x =
      fun (θ : Fin L -> ℝ) =>
        (map (fun i => (selfAdjoint.expUnitary (θ i • x i) : A)) (finRange L).reverse).prod := by
  unfold paramUnitary
  simp only [ofFn_eq_map, Submonoid.coe_list_prod, <- map_reverse, map_map, Function.comp_def]

-- Taking means retaining the first l layers that would be applied,
-- dropping means discarding the first l layers that would be applied.
noncomputable def paramUnitaryTake (x : Fin L → selfAdjoint A) (θ : Fin L → ℝ) (l : Fin L) : A :=
    (map (fun i => (selfAdjoint.expUnitary (θ i • x i) : A)) (drop (L - l) (finRange L).reverse)).prod
  
noncomputable def paramUnitaryDrop (x : Fin L → selfAdjoint A) (θ : Fin L → ℝ) (l : Fin L) : A :=
    (map (fun i => (selfAdjoint.expUnitary (θ i • x i) : A)) (take (L - l) (finRange L).reverse)).prod
    
noncomputable def paramUnitaryPartial (x : Fin L → selfAdjoint A) (θ : Fin L → ℝ) (i : Fin L) : A :=
    paramUnitaryDrop x θ i * (Complex.I • (x i : A)) * (paramUnitaryTake x θ i)

lemma paramUnitary_eq_drop_mul_take (i : Fin L) :
    paramUnitary x θ = paramUnitaryDrop x θ i * paramUnitaryTake x θ i := by
  unfold paramUnitaryDrop
  unfold paramUnitaryTake
  simp only [map_take, map_reverse, map_drop,
    prod_take_mul_prod_drop]
  rw [paramUnitary_eq_map_prod]
  simp only [map_reverse]

lemma paramUnitaryTake_add_single {α : ℝ} {i : Fin L} :
  paramUnitaryTake x (θ + Pi.single i α) i = paramUnitaryTake x θ i := by
  unfold paramUnitaryTake
  congr 1
  simp only [map_reverse, drop_reverse, reverse_inj, length_finRange]
  refine map_congr_left fun i' hi' => ?_
  rw [Pi.add_apply, Pi.single_eq_of_ne ?_, add_zero]
  obtain ⟨j, hj, h_get_i'⟩ := mem_take_iff_getElem.mp hi'
  simp only [getElem_finRange] at h_get_i'
  simp only [<- h_get_i', Fin.ne_iff_vne, Fin.val_cast]
  omega

lemma paramUnitaryDrop_add_single {α : ℝ} {i : Fin L} :
    paramUnitaryDrop x (θ + Pi.single i α) i = paramUnitaryDrop x θ i * selfAdjoint.expUnitary (α • x i)
  := by

  have h_succ_i : L - i.val = L - (i.val + 1) + 1 := by omega
  have h_getElem_i : L - 1 - (L - (i.val + 1)) = i.val := by omega
  have h_drop_i : L - (L - (i.val + 1)) = i.val + 1 := by omega
  unfold paramUnitaryDrop

  simp only [map_take, h_succ_i]
  -- I have no clue why simp doesn't work for this
  rw [prod_take_succ _ _ (by simp; omega)]
  rw [prod_take_succ _ _ (by simp; omega)]
  simp only [map_reverse, getElem_reverse, length_map, length_finRange, h_getElem_i,
    getElem_map, getElem_finRange, Fin.cast_mk, Fin.eta, Pi.add_apply, expUnitary_coeff_add,
    Pi.single_eq_same, mul_assoc]
  congr 2
  simp only [take_reverse, length_map, length_finRange, reverse_inj, h_drop_i, <- map_drop];
  refine map_congr_left fun i' hi' => ?_
  -- This rewrite is pretty awesome sauce, now the goal is just i' ≠ i
  rw [Pi.single_eq_of_ne ?_, zero_smul, selfAdjoint.expUnitary_zero, OneMemClass.coe_one, mul_one]
  obtain ⟨j, hj, h_get_i'⟩ := mem_drop_iff_getElem.mp hi'
  simp only [getElem_finRange] at h_get_i'
  simp only [<- h_get_i', Fin.ne_iff_vne, Fin.val_cast]
  omega
   
-- This makes me enjoy Lean
lemma paramUnitary_add_single {α : ℝ} {i : Fin L} :
    paramUnitary x (θ + Pi.single i α)
    = paramUnitaryDrop x θ i * selfAdjoint.expUnitary (α • x i) * paramUnitaryTake x θ i := by
  simp only [paramUnitary_eq_drop_mul_take i, paramUnitaryDrop_add_single, paramUnitaryTake_add_single]

lemma paramUnitary_sub_single {α : ℝ} {i : Fin L} :
    paramUnitary x (θ - Pi.single i α)
    = paramUnitaryDrop x θ i * selfAdjoint.expUnitary (-α • x i) * paramUnitaryTake x θ i := by
  simp only [sub_eq_add_neg, <- Pi.single_neg, paramUnitary_add_single]

-- Monstrous
lemma hasFDerivAt_paramUnitary :
    HasFDerivAt (paramUnitary x)
      (∑ i : Fin L, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (paramUnitaryPartial x θ i)) θ := by
  have h_hasFDerivAt_comp :=
    fun (i : Fin L) => HasFDerivAt.comp
        (g := fun t : ℝ => NormedSpace.exp (t • Complex.I • (x (Fin.rev i) : A))) θ
        (hasFDerivAt_exp_smul_const ℝ _ _)
        (hasFDerivAt_apply (Fin.rev i) θ)

  simp only [
    Function.comp_def,
    ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
    ContinuousLinearMap.toSpanSingleton_comp (R₁ := ℝ) ?_ (Complex.I • (x ?_ : A))
  ] at h_hasFDerivAt_comp

  have h := (hasFDerivAt_list_prod_finRange' (𝕜:=ℝ)).comp θ (hasFDerivAt_pi.mpr h_hasFDerivAt_comp)
  simp only [
    Function.comp_def, map_drop, map_take,
    ContinuousLinearMap.finsetSum_comp,
    ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.proj_pi,
  ] at h

  simp only [paramUnitaryPartial, paramUnitaryDrop, paramUnitaryTake, paramUnitary_eq_map_prod,
      map_take, map_drop,
      finRange_reverse, map_map, 
      selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, smul_comm Complex.I,
      Function.comp_def,
    ]

  refine h.congr_fderiv ?_

  have h_drop_index {i : Fin L} : L - (i.val + 1) + 1 = L - i.val := by omega

  rw [<- Equiv.sum_comp Fin.revPerm]
  simp only [Fin.revPerm_apply, Fin.val_rev, Nat.succ_eq_add_one, Fin.rev_rev,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    h_drop_index
  ]

  -- Each term of the sums is equal -> the sum is equal
  refine Finset.sum_congr rfl fun i _ => ?_
  ext v
  -- simp? is busted B)
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Algebra.mul_smul_comm, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    Algebra.smul_mul_assoc]

  -- Discard some trivally equal multiplicants
  congr 2
  simp only [<- h_drop_index]
  rw [prod_take_succ]
  . 
    have h_rev_eq {i : Fin L} : Fin.rev (n := L) ⟨L - (i + 1), (by omega)⟩ = i := by ext; simp; omega
    rw [
      getElem_map (fun i : Fin L => NormedSpace.exp (θ i.rev • Complex.I • (x i.rev : A))),
      getElem_finRange (by simp only [length_finRange]; omega),
      Fin.cast_mk,
      h_rev_eq
    ]
    simp only [mul_assoc]
  .
    simp only [length_map, length_finRange]
    omega

-- Absolute peak
lemma fderiv_paramUnitary :
    fderiv ℝ (paramUnitary x) θ =
      ∑ i : Fin L, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (paramUnitaryPartial x θ i) :=
  hasFDerivAt_paramUnitary.fderiv

  
   
