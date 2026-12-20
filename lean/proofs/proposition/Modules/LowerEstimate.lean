import NormalizedSpread

open scoped BigOperators
open Finset

namespace ButterflyWalsh

/-- The lower bound uses only the shared frequencies with positive low digit 1. -/
theorem shared_weighted_lower {d r B : ℕ} (hr : r ≤ d) (hB : B ≤ 2^r)
    (hpos : 0 < B) (u : Bits (d-r))
    (Y : Fin 4 × Bits (d+1) → ℝ) (hY : ∀ c, 0 ≤ Y c)
    (hMass : 1/4 ≤ ∑ c : Fin 4 × Bits (d+1), if c.1 = 1 then Y c else 0) :
    (B : ℝ)^2 ≤ ∑ c : Fin 4 × Bits (d+1),
      Y c * spreadNumerator B c.1 0 c.1 c.2 (lowerSupport hr u) c.2 := by
  have hh (c : Fin 4 × Bits (d+1)) :=
    spreadNumerator_shared hB c.1 c.2 (lowerSupport hr u) (lowerSupport_low hr u)
  simp_rw [hh]
  calc
    (B : ℝ)^2 ≤ (4 * (B : ℝ)^2) *
        ∑ c : Fin 4 × Bits (d+1), if c.1=1 then Y c else 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hMass (show 0 ≤ 4 * (B : ℝ)^2 by positivity)]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro c hc
      split
      · rename_i h
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by simpa only [h] using (
          sharedCoefficient_low_one B (prefixTransform B c.2))) (hY c)
      · rw [mul_zero]
        exact mul_nonneg (hY c) (sharedCoefficient_nonnegative B hpos c.1
          (abs_prefixTransform B c.2))

theorem aggregate_lower {B d r : ℕ} (hpos : 0 < B) (hr : r ≤ d) (hsmall : 2^r < 2*B)
    (term : Bits (d-r) → ℝ) (hterm : ∀ u, (B : ℝ)^4 ≤ term u) :
    (2:ℝ)^d * (B:ℝ)^3 / 2 ≤ ∑ u : Bits (d-r), term u := by
  have hcard : (2:ℝ)^d / (2*B) ≤ (2:ℝ)^(d-r) := by
    have hc := sparseSupport_card_lower hr hpos hsmall
    rwa [lowerSupport_card, Nat.cast_pow, Nat.cast_ofNat] at hc
  have hb : (B:ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  calc
    _ = ((2:ℝ)^d / (2*B))* (B:ℝ)^4 := by field_simp
    _ ≤ (2:ℝ)^(d-r) * (B:ℝ)^4 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _ : Bits (d-r), (B:ℝ)^4 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum (fun u _ => hterm u)

end ButterflyWalsh
