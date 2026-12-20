import IntegratedWeighted

open scoped BigOperators
open MeasureTheory Finset

namespace ButterflyWalsh

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [LinearOrder ι] in
theorem integral_weighted_moment (μ : Measure Ω) (M : Ω → ι → ℝ) (p : ι)
    (weight bound : ι → ℝ) (hw : ∀ a, 0 ≤ weight a)
    (hInt : ∀ a, Integrable (fun ω => M ω p * M ω a) μ)
    (hBound : ∀ a, (∫ ω, M ω p*M ω a ∂μ) ≤ bound a) :
    (∫ ω, M ω p * ∑ a, weight a*M ω a ∂μ) ≤ ∑ a, weight a*bound a := by
  simp_rw [Finset.mul_sum, mul_left_comm (M _ p)]
  rw [integral_finsetSum]
  · apply Finset.sum_le_sum
    intro a ha
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hBound a) (hw a)
  · intro a ha
    exact (hInt a).const_mul _

theorem numerical_upper_from_masses (B n m1 m2 V A D F : ℝ)
    (hB : 1 ≤ B) (hn : 0 < n)
    (h1 : m1 ≤ 2/n) (h2 : m2 ≤ 2*B/n)
    (ha : A ≤ 3*(64*B^2/n^4)*m1)
    (hd : D ≤ 2*(16*B^2/n^4)*m2)
    (hf : F ≤ 3*(16*B^2/n^4)*m2)
    (hv : V ≤ 6*(A+D+F)) : V ≤ 408*(2*B)^3/n^5 := by
  apply combine_upper B n A D F V hB hn _ _ _ hv
  · calc
      A ≤ 3*(64*B^2/n^4)*(2/n) :=
        ha.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ = _ := by field_simp; ring
  · calc
      D ≤ 2*(16*B^2/n^4)*(2*B/n) :=
        hd.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = _ := by field_simp; ring
  · calc
      F ≤ 3*(16*B^2/n^4)*(2*B/n) :=
        hf.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = _ := by field_simp; ring

end ButterflyWalsh
