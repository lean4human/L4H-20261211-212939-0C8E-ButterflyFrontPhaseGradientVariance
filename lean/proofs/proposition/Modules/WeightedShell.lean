import PrefixShell

open scoped BigOperators
open Finset

namespace ButterflyWalsh

theorem geometric_weight_le (d : ℕ) :
    (∑ j ∈ Finset.range (d+1), (3/2 : ℝ)^(d-j) * 2^j) ≤ 4 * 2^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have heq : (∑ j ∈ Finset.range (d+1), (3/2 : ℝ)^(d+1-j) * 2^j) =
        (3/2) * ∑ j ∈ Finset.range (d+1), (3/2 : ℝ)^(d-j) * 2^j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ d := by simpa using hj
      rw [show d+1-j = (d-j)+1 by omega, pow_succ]
      ring
    rw [heq, Nat.sub_self, pow_zero, one_mul, pow_succ]
    linarith

/-- Summing the exact prefix-shell energies with fourth-moment weights. -/
theorem weighted_prefix_shell_le (d B : ℕ) :
    (∑ j ∈ Finset.range (d+1), (3/2 : ℝ)^(d-j) *
        (∑ h : Bits j, (shellTransform B h)^2)) ≤ 4 * 2^d * B := by
  calc
    _ ≤ ∑ j ∈ Finset.range (d+1), (3/2 : ℝ)^(d-j) * (2^j * B) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (prefix_shell_energy B) (by positivity)
    _ = (∑ j ∈ Finset.range (d+1), (3/2 : ℝ)^(d-j) * 2^j) * B := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (geometric_weight_le d) (by positivity)

end ButterflyWalsh
