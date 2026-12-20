import VarianceIntegration

open scoped BigOperators
open MeasureTheory Finset

namespace ButterflyWalsh

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem integrated_first_bound (μ : Measure Ω) (Z : Ω → ι → ι → ℂ) (M : Ω → ι → ℝ)
    (R : ι → ι → ι → ℂ) (S : ι → ι → ℂ) (p : ι) (w : ι → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hw : ∀ a, 0 ≤ w a)
    (hr : ∀ ω i, ∑ j, Complex.normSq (Z ω i j) = M ω i)
    (hR : ∀ a b d, Complex.normSq (R a b d) ≤ c*w a)
    (hS : ∀ a b, Complex.normSq (S a b) ≤ c*w a)
    (hint : Integrable (varianceDisjoint Z R p) μ)
    (hint' : Integrable (varianceShared Z S p) μ)
    (hMass : Integrable (fun ω => M ω p * ∑ a, w a*M ω a) μ) :
    (∫ ω, varianceDisjoint Z R p ω ∂μ) +
      (∫ ω, varianceShared Z S p ω ∂μ) ≤ 2*c * ∫ ω, M ω p * ∑ a, w a*M ω a ∂μ := by
  have h1 := integral_mono hint (hMass.const_mul c) (fun ω => by
    simpa only [varianceDisjoint, ← mul_assoc] using disjoint_weighted_first_le (Z ω) (M ω) w p c (hr ω) hc hw R hR)
  have h2 := integral_mono hint' (hMass.const_mul c) (fun ω => by
    simpa only [varianceShared, ← mul_assoc] using sharedSum_first_le (Z ω) (M ω) c p (hr ω) w hw S hS hc)
  rw [integral_const_mul] at h1 h2
  linarith

theorem integrated_second_bound (μ : Measure Ω) (Z : Ω → ι → ι → ℂ) (M : Ω → ι → ℝ)
    (R : ι → ι → ι → ℂ) (S : ι → ι → ℂ) (p : ι) (w : ι → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hw : ∀ a, 0 ≤ w a)
    (hr : ∀ ω i, ∑ j, Complex.normSq (Z ω i j) = M ω i)
    (hsym : ∀ ω a b, Complex.normSq (Z ω a b) = Complex.normSq (Z ω b a))
    (hp : ∀ ω a b, Complex.normSq (Z ω a b) ≤ M ω a * M ω b)
    (hM : ∀ ω, ∑ i, M ω i=2)
    (hR : ∀ a b d, Complex.normSq (R a b d) ≤ c*w b)
    (hS : ∀ a b, Complex.normSq (S a b) ≤ c*w b)
    (hint : Integrable (varianceDisjoint Z R p) μ)
    (hint' : Integrable (varianceShared Z S p) μ)
    (hMass : Integrable (fun ω => M ω p * ∑ a, w a*M ω a) μ) :
    (∫ ω, varianceDisjoint Z R p ω ∂μ) +
      (∫ ω, varianceShared Z S p ω ∂μ) ≤ 3*c * ∫ ω, M ω p * ∑ a, w a*M ω a ∂μ := by
  have h1 := integral_mono hint (hMass.const_mul c) (fun ω => by
    simpa only [varianceDisjoint, ← mul_assoc] using disjoint_weighted_second_le (Z ω) (M ω) w p c (hr ω) (hsym ω) hc hw R hR)
  have h2 := integral_mono hint' (hMass.const_mul (2*c)) (fun ω => by
    simpa only [varianceShared, ← mul_assoc] using sharedSum_second_le (Z ω) (M ω) c p (hr ω) (hp ω) (hM ω) w hw S hS hc)
  rw [integral_const_mul] at h1 h2
  linarith

end ButterflyWalsh
