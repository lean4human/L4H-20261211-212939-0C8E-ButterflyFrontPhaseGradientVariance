import VarianceCauchy

open scoped BigOperators
open Finset

namespace ButterflyWalsh

variable {ι : Type*} [Fintype ι]

/-- Squared shared-frequency amplitude is bounded by two row masses. -/
theorem shared_mass_bound (z a b : ι → ℂ) (w : ι → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : 0 ≤ c)
    (hz : ∀ i, Complex.normSq (z i) ≤ c * w i) :
    Complex.normSq (∑ i, z i * a i * star (b i)) ≤
      c * (∑ i, w i * Complex.normSq (a i)) * (∑ i, Complex.normSq (b i)) := by
  rw [mul_assoc, ← mul_assoc]
  have h := normSq_sum_le_mul_sum (fun i => z i * a i * star (b i))
    (fun i => c * (w i * Complex.normSq (a i))) (fun i => Complex.normSq (b i))
    (fun i => by positivity [hw i, Complex.normSq_nonneg (a i)])
    (fun i => Complex.normSq_nonneg _)
    (fun i => by
      simp only [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
      calc
        _ ≤ c * w i * Complex.normSq (a i) * Complex.normSq (b i) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hz i)
            (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
        _ = _ := by ring)
  rw [← Finset.mul_sum] at h
  exact h

/-- The wedge of two orthonormal rows has squared row mass equal to their sum. -/
theorem wedge_mass (x y : ι → ℂ) (hx : ∑ i, Complex.normSq (x i) = 1)
    (hy : ∑ i, Complex.normSq (y i) = 1)
    (hxy : ∑ i, x i * star (y i) = 0) (p : ι) :
    ∑ i, Complex.normSq (x p * y i - x i * y p) =
      Complex.normSq (x p) + Complex.normSq (y p) := by
  have hpoint (i : ι) : Complex.normSq (x p * y i - x i * y p) =
      Complex.normSq (x p) * Complex.normSq (y i) +
        Complex.normSq (y p) * Complex.normSq (x i) -
        2 * ((star (x p) * y p) * (x i * star (y i))).re := by
    rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul]
    simp only [Complex.star_def, map_mul]
    rw [show x p * y i * (starRingEnd ℂ (x i) * starRingEnd ℂ (y p)) =
      starRingEnd ℂ ((starRingEnd ℂ (x p) * y p) * (x i * starRingEnd ℂ (y i))) by
      simp only [map_mul, Complex.conj_conj]
      ring]
    rw [Complex.conj_re]
    rw [mul_comm (Complex.normSq (x i)) (Complex.normSq (y p))]
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hy, hx, mul_one]
  have he : ∑ i, ((star (x p) * y p) * (x i * star (y i))).re =
      ((star (x p) * y p) * ∑ i, x i * star (y i)).re := by
    rw [Finset.mul_sum, Complex.re_sum]
  rw [he,hxy,mul_zero,Complex.zero_re,mul_zero,sub_zero]

end ButterflyWalsh
