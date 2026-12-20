import ProductInterpolation

open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

def phaseChar (m : ℤ) (θ : ℝ) : ℂ := Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ))

lemma uniformAngle_integral_complex (f : ℝ → ℂ) :
    (∫ x, f x ∂uniformAngle) =
      (2 * Real.pi : ℝ)⁻¹ • ∫ x in (0 : ℝ)..2 * Real.pi, f x := by
  have hp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [uniformAngle, ProbabilityTheory.cond, integral_smul_measure,
    Real.volume_Ico, sub_zero, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp,
    integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le hp]

lemma phaseChar_integral (m : ℤ) :
    (∫ θ, phaseChar m θ ∂uniformAngle) = if m=0 then 1 else 0 := by
  by_cases hm : m=0
  · subst m
    simp [phaseChar, probReal_univ]
  · rw [ite_eq_right hm, uniformAngle_integral_complex]
    unfold phaseChar
    rw [integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero)]
    have he : Complex.exp ((m:ℂ)*Complex.I*((2*Real.pi:ℝ):ℂ)) = 1 := by
      push_cast
      rw [show (m:ℂ)*Complex.I*(2*(Real.pi:ℂ)) =
        (m:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [he]
    simp

lemma phaseChar_add (m n : ℤ) (θ : ℝ) :
    phaseChar (m+n) θ = phaseChar m θ * phaseChar n θ := by
  unfold phaseChar
  push_cast
  simp only [add_mul, Complex.exp_add]

lemma phaseChar_star (m : ℤ) (θ : ℝ) :
    star (phaseChar m θ) = phaseChar (-m) θ := by
  unfold phaseChar
  simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, map_intCast, Int.cast_neg]
  congr 1
  ring

variable {ι : Type*} [Fintype ι]

def torusChar (f : ι → ℤ) (θ : ι → ℝ) : ℂ :=
  ∏ i, phaseChar (f i) (θ i)

lemma torusChar_add (f g : ι → ℤ) (θ : ι → ℝ) :
    torusChar (f+g) θ = torusChar f θ * torusChar g θ := by
  unfold torusChar
  simp only [Pi.add_apply, phaseChar_add, Finset.prod_mul_distrib]

lemma torusChar_star (f : ι → ℤ) (θ : ι → ℝ) :
    star (torusChar f θ) = torusChar (-f) θ := by
  unfold torusChar
  simp only [star_prod, phaseChar_star, Pi.neg_apply]

lemma torusChar_integral (f : ι → ℤ) :
    (∫ θ, torusChar f θ ∂angleProduct ι) = if f=0 then 1 else 0 := by
  classical
  unfold torusChar angleProduct
  rw [integral_fintype_prod_eq_prod]
  simp only [phaseChar_integral]
  by_cases hf : f=0
  · subst f
    simp
  · obtain ⟨i,hi⟩ : ∃ i, f i ≠ 0 := by simpa [funext_iff] using hf
    rw [ite_eq_right hf]
    apply Finset.prod_eq_zero (i := i) (mem_univ i)
    simp [hi]

lemma torusChar_continuous (f : ι → ℤ) : Continuous (torusChar f) := by
  unfold torusChar phaseChar
  apply continuous_finsetProd
  intro i _
  fun_prop

lemma complex_continuous_integrable_angleProduct {f : (ι → ℝ) → ℂ}
    (hf : Continuous f) : Integrable f (angleProduct ι) := by
  obtain ⟨C,hC⟩ := (isCompact_pi_infinite (fun _ : ι =>
    isCompact_Icc (a := (0:ℝ)) (b := 2*Real.pi))).exists_bound_of_continuousOn
      hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  apply (Filter.eventually_all.2 (fun i : ι =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => uniformAngle) (i := i)).eventually
      (ProbabilityTheory.ae_cond_mem (μ := volume) (s := Ico (0:ℝ) (2*Real.pi))
        measurableSet_Ico))).mono
  intro x hx
  exact hC x (fun i => Ico_subset_Icc_self (hx i))

lemma torusChar_orthogonal (f g : ι → ℤ) :
    (∫ θ, torusChar f θ * star (torusChar g θ) ∂angleProduct ι) =
      if f=g then 1 else 0 := by
  simp_rw [torusChar_star, ← torusChar_add]
  rw [torusChar_integral]
  simp only [add_neg_eq_zero]

end ButterflyVariance
