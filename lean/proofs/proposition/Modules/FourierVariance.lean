import PhaseOrthogonality

open MeasureTheory Finset Function
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

variable {ι α : Type*} [Fintype ι] [Fintype α]

def phasePolynomial (c : α → ℂ) (freq : α → ι → ℤ) (θ : ι → ℝ) : ℂ :=
    ∑ a, c a * torusChar (freq a) θ

lemma phasePolynomial_continuous (c : α → ℂ) (freq : α → ι → ℤ) :
    Continuous (phasePolynomial c freq) := by
  unfold phasePolynomial
  apply continuous_finsetSum
  intro a _
  exact continuous_const.mul (torusChar_continuous _)

lemma phasePolynomial_square_integral (c : α → ℂ) (freq : α → ι → ℤ)
    (hsep : ∀ a b, freq a + freq b ≠ 0) :
    (∫ θ, (phasePolynomial c freq θ)^2 ∂angleProduct ι) = 0 := by
  classical
  unfold phasePolynomial
  simp only [pow_two]
  have h (θ : ι → ℝ) : (∑ a, c a * torusChar (freq a) θ) *
      (∑ b, c b * torusChar (freq b) θ) =
      ∑ a, ∑ b, (c a*c b)*torusChar (freq a+freq b) θ := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [torusChar_add]
    ring
  simp_rw [h]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro a _
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro b _
      rw [integral_const_mul, torusChar_integral, ite_eq_right (hsep a b), mul_zero]
    · intro b _
      exact complex_continuous_integrable_angleProduct
        (continuous_const.mul (torusChar_continuous _))
  · intro a _
    apply complex_continuous_integrable_angleProduct
    exact continuous_finsetSum _ fun b _ => continuous_const.mul (torusChar_continuous _)

lemma phasePolynomial_parseval (c : α → ℂ) (freq : α → ι → ℤ)
    (hinj : Injective freq) :
    (∫ θ, phasePolynomial c freq θ * star (phasePolynomial c freq θ) ∂angleProduct ι) =
      ∑ a, c a * star (c a) := by
  classical
  unfold phasePolynomial
  simp only [star_sum, star_mul]
  have h (θ : ι → ℝ) : (∑ a, c a*torusChar (freq a) θ) *
      (∑ b, star (torusChar (freq b) θ)*star (c b)) =
      ∑ a, ∑ b, (c a * star (c b)) *
        (torusChar (freq a) θ * star (torusChar (freq b) θ)) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp_rw [h]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a _
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, torusChar_orthogonal, hinj.eq_iff]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ite_true]
    · intro b _
      exact complex_continuous_integrable_angleProduct (continuous_const.mul
        ((torusChar_continuous _).mul (torusChar_continuous _).star))
  · intro a _
    apply complex_continuous_integrable_angleProduct
    exact continuous_finsetSum _ fun b _ => continuous_const.mul
      ((torusChar_continuous _).mul (torusChar_continuous _).star)

lemma complex_square_variance (c : α → ℂ) (freq : α → ι → ℤ)
    (hinj : Injective freq) (hsep : ∀ a b, freq a + freq b ≠ 0) :
    (∫ θ, ((phasePolynomial c freq θ).im)^2 ∂angleProduct ι) =
      (∑ a, Complex.normSq (c a))/2 := by
  let F := phasePolynomial c freq
  have hF := phasePolynomial_continuous c freq
  have hz := phasePolynomial_square_integral c freq hsep
  have hp := phasePolynomial_parseval c freq hinj
  have hZ : (∫ θ, (F θ).re^2 - (F θ).im^2 ∂angleProduct ι) = 0 := by
    have h := congrArg Complex.re hz
    have hi : Integrable (fun θ => (F θ)^2) (angleProduct ι) :=
      complex_continuous_integrable_angleProduct (hF.pow 2)
    have hre : (∫ θ, ((F θ)^2).re ∂angleProduct ι) =
        (∫ θ, (F θ)^2 ∂angleProduct ι).re := integral_re hi
    rw [← hre] at h
    change (∫ θ, ((F θ)^2).re ∂angleProduct ι) = 0 at h
    simp only [pow_two, Complex.mul_re] at h
    simpa only [pow_two] using h
  have hP : (∫ θ, (F θ).re^2 + (F θ).im^2 ∂angleProduct ι) =
      ∑ a, Complex.normSq (c a) := by
    have h := congrArg Complex.re hp
    have hi : Integrable (fun θ => F θ * star (F θ)) (angleProduct ι) :=
      complex_continuous_integrable_angleProduct (hF.mul hF.star)
    have hre : (∫ θ, (F θ*star (F θ)).re ∂angleProduct ι) =
        (∫ θ, F θ*star (F θ) ∂angleProduct ι).re := integral_re hi
    rw [← hre] at h
    change (∫ θ, (F θ * star (F θ)).re ∂angleProduct ι) =
      (∑ a, c a * star (c a)).re at h
    simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, ← Complex.ofReal_sum] at h
    simpa only [Complex.normSq_apply, pow_two] using h
  have hr : Integrable (fun θ => (F θ).re^2) (angleProduct ι) :=
    continuous_integrable_angleProduct ((Complex.continuous_re.comp hF).pow 2)
  have hi : Integrable (fun θ => (F θ).im^2) (angleProduct ι) :=
    continuous_integrable_angleProduct ((Complex.continuous_im.comp hF).pow 2)
  rw [integral_sub hr hi] at hZ
  rw [integral_add hr hi] at hP
  linarith

end ButterflyVariance
