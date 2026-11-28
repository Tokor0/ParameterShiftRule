import Mathlib

variable {A : Type*} [CStarAlgebra A]

/--
The trigonometric function expansion of exp(i • θ • x) when x is self-adjoint and unitary,
i.e., self-inverse.

    exp(i • θ • x) = cos θ • 1 + i • sin θ • x
-/
lemma exp_eq_cos_add_sin {θ : ℝ} {x : A} (h : x * x = 1) :
      NormedSpace.exp (Complex.I • θ • x) = (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • x := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [NormedSpace.exp_eq_tsum ℂ]
  refine HasSum.tsum_eq ?_
  simp only [smul_pow]
  refine HasSum.even_add_odd ?_ ?_
  . simp only [
      pow_mul x, sq, h, one_pow,
      Complex.real_smul, <- smul_assoc,
      smul_comm, smul_eq_mul, inv_mul_eq_div, push_cast, <- mul_pow
     ]
    exact HasSum.smul_const (Complex.hasSum_cos' (θ : ℂ)) (1 : A)
  . simp only [
      pow_add x, pow_one, pow_mul x, sq, h, one_pow, one_mul,
      Complex.real_smul, <- smul_assoc, smul_comm, smul_eq_mul, inv_mul_eq_div, push_cast, <- mul_pow
    ]
    have h_sin := HasSum.smul_const (Complex.hasSum_sin' (θ : ℂ)) (Complex.I • x)
    simp only [smul_smul, mul_comm (Complex.sin _), div_mul_cancel₀ _ Complex.I_ne_zero] at h_sin
    exact h_sin

lemma expUnitary_coeff_add {x : selfAdjoint A} {a b : ℝ} :
    selfAdjoint.expUnitary ((a + b) • x)
    = (selfAdjoint.expUnitary (a • x) : A) * selfAdjoint.expUnitary (b • x) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  simp only [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, add_smul,
    AddSubgroup.coe_add, selfAdjoint.val_smul, smul_add]
  rw [NormedSpace.exp_add_of_commute ?_]
  simp only [ne_eq, Complex.I_ne_zero, not_false_eq_true, Commute.smul_right_iff₀,
    Commute.smul_left_iff₀]
  apply Commute.smul_left
  apply Commute.smul_right
  exact Commute.refl (x : A)

lemma expUnitary_pi_div_four {x : selfAdjoint A} (h : (x : A) * x = 1) :
    (selfAdjoint.expUnitary ((Real.pi / 4) • x) : A) = (√2 / 2) • (1 + Complex.I • x) := by
  simp only [
    selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, smul_add,
    exp_eq_cos_add_sin h, Real.cos_pi_div_four, Real.sin_pi_div_four,
    mul_smul, Complex.coe_smul, <- smul_comm Complex.I
  ]

lemma expUnitary_star_eq_neg_coeff {x : selfAdjoint A} {a : ℝ} :
    star (selfAdjoint.expUnitary (a • x) : A) = selfAdjoint.expUnitary ((-a) • x) := by
  simp only [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, neg_smul, NegMemClass.coe_neg,
    smul_neg]
  rw [NormedSpace.star_exp]
  simp only [star_smul, RCLike.star_def, Complex.conj_I, star_trivial, selfAdjoint.star_val_eq,
    neg_smul]


 
  
