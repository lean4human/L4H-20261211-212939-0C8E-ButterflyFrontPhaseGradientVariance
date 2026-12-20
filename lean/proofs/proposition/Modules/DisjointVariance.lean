import PointwiseVariance

open scoped BigOperators
open Finset

namespace ButterflyWalsh

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

noncomputable def wedgeMassTotal (Z : ι → ι → ℂ) :=
  ∑ a, ∑ b, if a < b then Complex.normSq (Z a b) else 0

theorem disjoint_const_le (Z : ι → ι → ℂ) (M : ι → ℝ)
    (p : ι) (c : ℝ) (hr : ∑ b, Complex.normSq (Z p b) = M p)
    (hZ : wedgeMassTotal Z = 1) (_hc : 0 ≤ c)
    (R : ι → ι → ι → ℂ) (hR : ∀ a b d, Complex.normSq (R a b d) ≤ c) :
    (∑ d, ∑ a, ∑ b, if a < b then Complex.normSq (Z p d) *
      Complex.normSq (Z a b) * Complex.normSq (R a b d) else 0) ≤ c*M p := by
  calc
    _ ≤ ∑ d, Complex.normSq (Z p d)*c*wedgeMassTotal Z := by
      apply Finset.sum_le_sum
      intro d hd
      unfold wedgeMassTotal
      simp_rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      split <;> rename_i h
      ·
        calc
          _ ≤ (Complex.normSq (Z p d) * Complex.normSq (Z a b)) * c :=
            mul_le_mul_of_nonneg_left (hR a b d) (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
          _ = _ := by ring
      · simp
    _ = _ := by rw [hZ]; simp only [mul_one, ← Finset.sum_mul, hr]; ring

end ButterflyWalsh
