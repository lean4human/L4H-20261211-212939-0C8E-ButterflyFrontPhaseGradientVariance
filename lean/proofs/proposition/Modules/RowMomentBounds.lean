import LowerEstimate

open scoped BigOperators
open Finset

namespace ButterflyWalsh

/-- The normalized single-row joint fourth moment for a separation at bit t. -/
noncomputable def rowMoment (K t : ℕ) : ℝ :=
  (1/2) * (4:ℝ)⁻¹ ^ K * (3/2)^(K-1-t)

/-- The two-row moment, based on the interval of overlapping reverse paths. -/
noncomputable def crossRowMoment (K t r : ℕ) : ℝ :=
  (4:ℝ)⁻¹ ^ K * if r < t then 1 else if t=r then 3/2 else (1/4)*(3/2)^(r-t-1)

theorem crossRowMoment_le (K t r : ℕ) (hr : r < K) :
    crossRowMoment K t r ≤ 3 * rowMoment K t := by
  have hmul (n : ℕ) : (1:ℝ) ≤ (3/2)^n := one_le_pow₀ (by norm_num)
  unfold crossRowMoment rowMoment
  calc
    _ ≤ (4:ℝ)⁻¹ ^ K * ((3/2)*(3/2)^(K-1-t)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      split
      · nlinarith [hmul (K-1-t)]
      · split
        · exact le_mul_of_one_le_right (by norm_num) (hmul (K-1-t))
        · have hl : (3/2:ℝ)^(r-t-1) ≤ (3/2)^(K-1-t) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith [hmul (K-1-t)]
    _ = _ := by ring

theorem four_joint_moments_le (K t r : ℕ) (hr : r < K) :
    2 * rowMoment K t + 2 * crossRowMoment K t r ≤ 8 * rowMoment K t := by
  linarith [crossRowMoment_le K t r hr]

theorem highShell_weighted_moment (d B : ℕ) :
    (∑ j : Fin (d+1), rowMoment (d+3) (j.val+2) *
        (∑ h : Bits j.val, (prefixTransform B (embeddedShell j h))^2)) ≤
      (B:ℝ) / (4 * 2^(d+3)) := by
  have he (j : Fin (d+1)) : d+3-1-(j.val+2) = d-j := by omega
  simp_rw [rowMoment, he]
  simp_rw [mul_assoc ((1/2 : ℝ) * 4⁻¹^(d+3))]
  rw [← Finset.mul_sum]
  calc
    _ ≤ ((1/2:ℝ)*4⁻¹^(d+3)) * (4*2^d*B) :=
      mul_le_mul_of_nonneg_left (weighted_embeddedShell B) (by positivity)
    _ = _ := by
      have hs : (4:ℝ) ^ (d+3) = (2:ℝ)^d * 2^(d+3) * 8 := by
        rw [show (4:ℝ)=2*2 by norm_num, mul_pow]
        nth_rw 1 [pow_add 2 d 3]
        ring
      rw [inv_pow, hs]
      field_simp
      norm_num

end ButterflyWalsh
