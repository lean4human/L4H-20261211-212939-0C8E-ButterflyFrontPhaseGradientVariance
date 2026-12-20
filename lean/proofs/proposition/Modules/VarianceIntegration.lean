import WedgeTotal
import VarianceScale

open scoped BigOperators
open MeasureTheory Finset

namespace ButterflyWalsh

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] [LinearOrder ι]

noncomputable def varianceDisjoint (Z : Ω → ι → ι → ℂ) (R : ι → ι → ι → ℂ) (p : ι) (ω : Ω) : ℝ :=
  ∑ d, ∑ a, ∑ b, if a < b then Complex.normSq (Z ω p d) *
    Complex.normSq (Z ω a b) * Complex.normSq (R a b d) else 0

noncomputable def varianceShared (Z : Ω → ι → ι → ℂ) (R : ι → ι → ℂ) (p : ι) (ω : Ω) : ℝ :=
  ∑ a, Complex.normSq (∑ b, R a b * Z ω p b * star (Z ω a b))

theorem integrated_const_bound (μ : Measure Ω) (Z : Ω → ι → ι → ℂ) (M : Ω → ι → ℝ)
    (R : ι → ι → ι → ℂ) (S : ι → ι → ℂ) (p : ι) (c : ℝ) (hc : 0 ≤ c)
    (hr : ∀ ω i, ∑ j, Complex.normSq (Z ω i j) = M ω i)
    (hM : ∀ ω, ∑ i, M ω i = 2) (hZ : ∀ ω, wedgeMassTotal (Z ω) = 1)
    (hR : ∀ a b d, Complex.normSq (R a b d) ≤ c)
    (hS : ∀ a b, Complex.normSq (S a b) ≤ c)
    (hint : Integrable (varianceDisjoint Z R p) μ)
    (hint' : Integrable (varianceShared Z S p) μ)
    (hMass : Integrable (fun ω => M ω p) μ) :
    (∫ ω, varianceDisjoint Z R p ω ∂μ) +
      (∫ ω, varianceShared Z S p ω ∂μ) ≤ 3*c * ∫ ω, M ω p ∂μ := by
  have h1 := integral_mono hint (hMass.const_mul c) (fun ω =>
    disjoint_const_le (Z ω) (M ω) p c (hr ω p) (hZ ω) hc R hR)
  have h2 := integral_mono hint' (hMass.const_mul (2*c)) (fun ω =>
    sharedSum_const_le (Z ω) (M ω) c p (hr ω) (hM ω) S hS hc)
  rw [integral_const_mul] at h1 h2
  linarith

end ButterflyWalsh
