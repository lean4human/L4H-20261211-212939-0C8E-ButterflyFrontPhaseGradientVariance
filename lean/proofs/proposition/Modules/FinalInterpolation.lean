import Mathlib

open MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace ButterflyVariance

def uniformAngle : Measure ℝ :=
    ProbabilityTheory.cond volume (Ico 0 (2 * Real.pi))

lemma uniformAngle_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂uniformAngle) =
      (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..2 * Real.pi, f x := by
  have hp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [uniformAngle, ProbabilityTheory.cond, integral_smul_measure,
    Real.volume_Ico, sub_zero, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp,
    integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le hp, smul_eq_mul]

def harmonic (a b c θ : ℝ) : ℝ := a + b * Real.cos (2 * θ) + c * Real.sin (2 * θ)

lemma harmonic_continuous (a b c : ℝ) : Continuous (harmonic a b c) := by
  unfold harmonic
  fun_prop

lemma harmonic_square_expand (a b c θ : ℝ) :
    harmonic a b c θ ^ 2 =
      (a^2 + (b^2+c^2)/2) + (2*a*b)*Real.cos (2*θ) +
        (2*a*c)*Real.sin (2*θ) + ((b^2-c^2)/2)*Real.cos (4*θ) +
        (b*c)*Real.sin (4*θ) := by
  have hθ : (4:ℝ)*θ = 2*(2*θ) := by ring
  rw [hθ]
  rw [show Real.cos (2 * (2 * θ)) = 2 * Real.cos (2 * θ) ^ 2 - 1 from Real.cos_two_mul _]
  rw [show Real.sin (2 * (2 * θ)) = 2 * Real.sin (2 * θ) * Real.cos (2 * θ) from Real.sin_two_mul _]
  have hs := Real.sin_sq_add_cos_sq (2*θ)
  unfold harmonic
  linear_combination (c^2) * hs

lemma integral_cos_even (m : ℕ) (hm : m ≠ 0) :
    (∫ x in (0:ℝ)..2*Real.pi, Real.cos ((m:ℝ)*x)) = 0 := by
  have hn : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  rw [intervalIntegral.integral_comp_mul_left Real.cos hn, integral_cos]
  have hh : (m:ℝ) * (2 * Real.pi) = (m * 2 : ℕ) * Real.pi := by push_cast; ring
  rw [hh, Real.sin_nat_mul_pi]
  simp

lemma integral_sin_even (m : ℕ) (hm : m ≠ 0) :
    (∫ x in (0:ℝ)..2*Real.pi, Real.sin ((m:ℝ)*x)) = 0 := by
  have hn : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  rw [intervalIntegral.integral_comp_mul_left Real.sin hn, integral_sin]
  rw [Real.cos_nat_mul_two_pi]
  simp

lemma cos_integrable (k c : ℝ) :
    IntervalIntegrable (fun x : ℝ => c * Real.cos (k*x)) volume 0 (2*Real.pi) :=
  (show Continuous (fun x : ℝ => c * Real.cos (k*x)) by fun_prop).intervalIntegrable _ _

lemma sin_integrable (k c : ℝ) :
    IntervalIntegrable (fun x : ℝ => c * Real.sin (k*x)) volume 0 (2*Real.pi) :=
  (show Continuous (fun x : ℝ => c * Real.sin (k*x)) by fun_prop).intervalIntegrable _ _

lemma harmonic_square_integral (a b c : ℝ) :
    (∫ θ, (harmonic a b c θ)^2 ∂uniformAngle) = a^2 + (b^2+c^2)/2 := by
  rw [uniformAngle_integral]
  simp_rw [harmonic_square_expand]
  let A := a^2 + (b^2+c^2)/2
  let f₀ := fun _ : ℝ => A
  let f₁ := fun θ : ℝ => (2*a*b)*Real.cos (2*θ)
  let f₂ := fun θ : ℝ => (2*a*c)*Real.sin (2*θ)
  let f₃ := fun θ : ℝ => ((b^2-c^2)/2)*Real.cos (4*θ)
  let f₄ := fun θ : ℝ => (b*c)*Real.sin (4*θ)
  have h₀ : IntervalIntegrable f₀ volume 0 (2*Real.pi) := continuous_const.intervalIntegrable _ _
  have h₁ : IntervalIntegrable f₁ volume 0 (2*Real.pi) := cos_integrable _ _
  have h₂ : IntervalIntegrable f₂ volume 0 (2*Real.pi) := sin_integrable _ _
  have h₃ : IntervalIntegrable f₃ volume 0 (2*Real.pi) := cos_integrable _ _
  have h₄ : IntervalIntegrable f₄ volume 0 (2*Real.pi) := sin_integrable _ _
  change (2*Real.pi)⁻¹ * (∫ θ in (0:ℝ)..2*Real.pi,
      f₀ θ + f₁ θ + f₂ θ + f₃ θ + f₄ θ) = A
  rw [intervalIntegral.integral_add (((h₀.add h₁).add h₂).add h₃) h₄,
    intervalIntegral.integral_add ((h₀.add h₁).add h₂) h₃,
    intervalIntegral.integral_add (h₀.add h₁) h₂,
    intervalIntegral.integral_add h₀ h₁]
  dsimp only [f₀, f₁, f₂, f₃, f₄]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul]
  rw [show (∫ x in (0:ℝ)..2*Real.pi, Real.cos (2*x)) = 0 from integral_cos_even 2 (by decide),
    show (∫ x in (0:ℝ)..2*Real.pi, Real.sin (2*x)) = 0 from integral_sin_even 2 (by decide),
    show (∫ x in (0:ℝ)..2*Real.pi, Real.cos (4*x)) = 0 from integral_cos_even 4 (by decide),
    show (∫ x in (0:ℝ)..2*Real.pi, Real.sin (4*x)) = 0 from integral_sin_even 4 (by decide)]
  simp only [mul_zero, add_zero]
  have h : (2*Real.pi)⁻¹ * (2*Real.pi) = 1 :=
    inv_mul_cancel₀ (by positivity)
  rw [← mul_assoc, h, one_mul]

lemma harmonic_square_point (a b c θ : ℝ) :
    (harmonic a b c θ)^2 ≤ 3 * (a^2+(b^2+c^2)/2) := by
  have h := Real.sin_sq_add_cos_sq (2*θ)
  unfold harmonic
  nlinarith [sq_nonneg (a * Real.cos (2*θ) * 2 - b),
    sq_nonneg (a * Real.sin (2*θ) * 2 - c),
    sq_nonneg (b * Real.sin (2*θ) - c * Real.cos (2*θ)),
    congrArg (fun x : ℝ => a^2*x) h,
    congrArg (fun x : ℝ => b^2*x) h,
    congrArg (fun x : ℝ => c^2*x) h]

theorem harmonic_eval_le (a b c θ : ℝ) :
    (harmonic a b c θ)^2 ≤ 3 * ∫ x, (harmonic a b c x)^2 ∂uniformAngle := by
  rw [harmonic_square_integral]
  exact harmonic_square_point a b c θ

/-- The quadratic dependence on one rotation angle has the same bound. -/
theorem rotationQuadratic_eval_le (a b c θ : ℝ) :
    (a * Real.cos θ ^2 + b * Real.sin θ ^2 + c * Real.cos θ * Real.sin θ)^2 ≤
      3 * ∫ x, (a * Real.cos x ^2 + b * Real.sin x ^2 +
        c * Real.cos x * Real.sin x)^2 ∂uniformAngle := by
  have h (x : ℝ) : a * Real.cos x ^2 + b * Real.sin x ^2 +
      c * Real.cos x * Real.sin x = harmonic ((a+b)/2) ((a-b)/2) (c/2) x := by
    rw [harmonic, Real.cos_two_mul, Real.sin_two_mul]
    have hs := Real.sin_sq_add_cos_sq x
    linear_combination (b) * hs
  simp_rw [h]
  exact harmonic_eval_le _ _ _ _

end ButterflyVariance
