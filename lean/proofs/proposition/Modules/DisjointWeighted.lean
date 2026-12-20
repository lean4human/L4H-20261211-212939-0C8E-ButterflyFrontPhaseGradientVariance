import DisjointVariance

open scoped BigOperators
open Finset

namespace ButterflyWalsh

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem disjoint_weighted_first_le (Z : ι → ι → ℂ) (M w : ι → ℝ)
    (p : ι) (c : ℝ) (hr : ∀ a, ∑ b, Complex.normSq (Z a b) = M a)
    (hc : 0 ≤ c) (hw : ∀ a, 0 ≤ w a)
    (R : ι → ι → ι → ℂ) (hR : ∀ a b d, Complex.normSq (R a b d) ≤ c*w a) :
    (∑ d, ∑ a, ∑ b, if a < b then Complex.normSq (Z p d) *
      Complex.normSq (Z a b) * Complex.normSq (R a b d) else 0) ≤
      c*M p*∑ a, w a*M a := by
  calc
    _ ≤ ∑ d, ∑ a, ∑ b, Complex.normSq (Z p d) *
      Complex.normSq (Z a b) * (c*w a) := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      split
      · exact mul_le_mul_of_nonneg_left (hR a b d)
          (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      · exact mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
          (mul_nonneg hc (hw a))
    _ = _ := by
      have he (d a : ι) : (∑ b, Complex.normSq (Z p d) *
          Complex.normSq (Z a b) * (c*w a)) =
          (Complex.normSq (Z p d) * c) * (w a*M a) := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, hr]
        ring
      simp_rw [he, ← Finset.mul_sum, ← Finset.sum_mul, hr]
      ring

theorem disjoint_weighted_second_le (Z : ι → ι → ℂ) (M w : ι → ℝ)
    (p : ι) (c : ℝ) (hr : ∀ a, ∑ b, Complex.normSq (Z a b) = M a)
    (hsym : ∀ a b, Complex.normSq (Z a b) = Complex.normSq (Z b a))
    (hc : 0 ≤ c) (hw : ∀ a, 0 ≤ w a)
    (R : ι → ι → ι → ℂ) (hR : ∀ a b d, Complex.normSq (R a b d) ≤ c*w b) :
    (∑ d, ∑ a, ∑ b, if a < b then Complex.normSq (Z p d) *
      Complex.normSq (Z a b) * Complex.normSq (R a b d) else 0) ≤
      c*M p*∑ a, w a*M a := by
  calc
    _ ≤ ∑ d, ∑ a, ∑ b, Complex.normSq (Z p d) *
      Complex.normSq (Z a b) * (c*w b) := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      split
      · exact mul_le_mul_of_nonneg_left (hR a b d)
          (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      · exact mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
          (mul_nonneg hc (hw b))
    _ = _ := by
      have he (d : ι) :
          (∑ a, ∑ b, Complex.normSq (Z p d) * Complex.normSq (Z a b) * (c*w b)) =
          (∑ b, ∑ a, Complex.normSq (Z p d) * Complex.normSq (Z b a) * (c*w b)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b hb
        apply Finset.sum_congr rfl
        intro a ha
        rw [hsym a b]
      simp_rw [he]
      have he' (d a : ι) : (∑ b, Complex.normSq (Z p d) *
          Complex.normSq (Z a b) * (c*w a)) =
          (Complex.normSq (Z p d) * c) * (w a*M a) := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, hr]
        ring
      simp_rw [he', ← Finset.mul_sum, ← Finset.sum_mul, hr]
      ring

end ButterflyWalsh
