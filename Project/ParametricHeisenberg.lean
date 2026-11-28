import Mathlib
import Project.ParametricUnitary
import Project.Exp

variable {A : Type*} {L : ℕ} [CStarAlgebra A]
variable {O : selfAdjoint A} {x : Fin L → selfAdjoint A} {θ : Fin L → ℝ}

/--
A self-adjoint operator conjugated by a parametric unitary of the form

    U(x; θ) = ∏ᵢᴸ exp(i • Θᵢ • xᵢ).

This is the operator O evolved by the unitary U(θ) in the Heisenberg picture.
-/
noncomputable def paramHeisenberg (O : selfAdjoint A) (x : Fin L → selfAdjoint A) (θ : Fin L → ℝ) : A :=
  star (paramUnitary x θ : A) * O * paramUnitary x θ 

@[simp]
lemma paramHeisenberg_zero {x : Fin 0 → selfAdjoint A} {θ : Fin 0 → ℝ} :
    paramHeisenberg O x θ = O := by
  simp only [paramHeisenberg, paramUnitary_zero, star_one, one_mul, mul_one]

@[simp]
lemma isSelfAdjoint_paramHeisenberg :
    IsSelfAdjoint (paramHeisenberg O x θ) := by
  simp only [isSelfAdjoint_iff, paramHeisenberg, star_mul, star_star, selfAdjoint.star_val_eq, mul_assoc]

@[simp]
lemma paramHeisenberg_mem_selfAdjoint :
    paramHeisenberg O x θ ∈ selfAdjoint A := by
  exact isSelfAdjoint_paramHeisenberg
  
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

open Real
lemma hasFDerivAt_paramHeisenberg :
    HasFDerivAt (paramHeisenberg O x)
      (∑ i : Fin L,
        (ContinuousLinearMap.proj (R := ℝ) i).smulRight
        (star (paramUnitaryPartial x θ i) * (O : A) * (paramUnitary x θ) +
        star (paramUnitary x θ) * O * (paramUnitaryPartial x θ i))
      ) θ := by
  
  have h := ((hasFDerivAt_paramUnitary (x := x) (θ := θ)).star.mul_const' O).mul'
    (hasFDerivAt_paramUnitary (x := x) (θ := θ))

  unfold paramHeisenberg
  refine h.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, map_sum, map_smul,
    ContinuousLinearEquiv.coe_coe, starL'_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    smul_add]
  simp only [add_comm, Finset.mul_sum, mul_smul_comm, Finset.sum_add_distrib,
    Finset.sum_mul, smul_mul_assoc]

lemma hasFDerivAt_paramHeisenberg' (h : ∀ i, (x i : A) * x i = 1):
    HasFDerivAt (paramHeisenberg O x)
      (∑ i : Fin L,
        (ContinuousLinearMap.proj (R := ℝ) i).smulRight
        (paramHeisenberg O x (θ + Pi.single i (π / 4)) - paramHeisenberg O x (θ - Pi.single i (π / 4)))
      ) θ := by
    -- Evil algebra, might move to a new file
    have h_commutator {U V : A} {x : selfAdjoint A} {a : ℝ} :
      star U * a • ((1 : A) - Complex.I • (x : A)) * star V * (O : A) * V *
        a • ((1 : A) + Complex.I • (x : A)) * U -
      star U * a • ((1 : A) + Complex.I • (x : A)) * star V * (O : A) * V *
        a • ((1 : A) - Complex.I • (x : A)) * U
      = 2 • a • a • Complex.I • star U * (star V * O * V * x - x * star V * O * V) * U
      := by
      have h_commutator' (y : A) :
        star U * a • ((1 : A) - y) * star V * (O : A) * V * a • ((1 : A) + y) * U -
        star U * a • ((1 : A) + y) * star V * (O : A) * V * a • ((1 : A) - y) * U
        = 2 • a • a • star U * (star V * O * V * y - y * star V * O * V) * U
        := by
          simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, nsmul_eq_mul,
            Nat.cast_ofNat, <- smul_sub]
          congr
          noncomm_ring
      rw [h_commutator' (Complex.I • x)]
      simp only [mul_smul_comm, smul_mul_assoc, <- smul_sub, smul_comm Complex.I]

    refine hasFDerivAt_paramHeisenberg.congr_fderiv ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold paramUnitaryPartial
    unfold paramHeisenberg
    ext v

    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, star_smul, RCLike.star_def,
      Complex.conj_I, star_mul, selfAdjoint.star_val_eq, neg_smul, neg_mul,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_add, smul_neg]
    simp only [add_comm,
      <- smul_neg,
      <- smul_add, <- sub_eq_add_neg,
    ]
    simp only [
      paramUnitary_add_single (i := i),
      paramUnitary_sub_single (i := i),
      star_mul,
      expUnitary_star_eq_neg_coeff,
      expUnitary_pi_div_four (h i),
      neg_neg,
    ]
    simp only [
      <- expUnitary_star_eq_neg_coeff,
      expUnitary_pi_div_four (h i),
      star_smul,
      star_add,
      star_one,
      selfAdjoint.star_val_eq,
      Complex.star_def,
      Complex.conj_I,
      star_trivial,
    ]
    congr 1
    simp only [neg_smul, <- sub_eq_add_neg, <- mul_assoc, h_commutator,
      paramUnitary_eq_drop_mul_take i, star_mul,
      <- Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    ring_nf; norm_num; noncomm_ring
      
lemma fderiv_paramHeisenberg' (h : ∀ i, (x i : A) * x i = 1):
    fderiv ℝ (paramHeisenberg O x) θ =
      ∑ i : Fin L,
        (ContinuousLinearMap.proj (R := ℝ) i).smulRight
        (paramHeisenberg O x (θ + Pi.single i (π / 4)) - paramHeisenberg O x (θ - Pi.single i (π / 4))
      ) := (hasFDerivAt_paramHeisenberg' h).fderiv
