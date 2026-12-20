import WalshParseval

open scoped BigOperators
open Finset

namespace ButterflyWalsh

/-- Alternating residue contributions at one more binary digit. -/
def parityPrefix (B m r : ℕ) : ℝ :=
  if r < m ∧ r < B % (2*m) ∧ B % (2*m) ≤ r+m then 1 else 0

theorem parityPrefix_zero_one (B m r : ℕ) :
    parityPrefix B m r = 0 ∨ parityPrefix B m r = 1 := by
  unfold parityPrefix
  split <;> simp

theorem parityPrefix_zero_large (B m r : ℕ) (hr : B ≤ r) :
    parityPrefix B m r = 0 := by
  have hrem := Nat.mod_le B (2*m)
  unfold parityPrefix
  split
  · omega
  · rfl

theorem parityPrefix_squared_sum (j B : ℕ) :
    (∑ r : Bits j, (parityPrefix B (2^j) (finFunctionFinEquiv r).val)^2) ≤ B := by
  classical
  let e : Bits j ≃ Fin (2^j) := finFunctionFinEquiv
  calc
    _ ≤ ∑ r : Bits j, if (finFunctionFinEquiv r).val < B then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro r hr
      split
      · rcases parityPrefix_zero_one B (2^j) (finFunctionFinEquiv r).val with h|h <;> rw [h] <;> norm_num
      · rw [parityPrefix_zero_large B (2^j) (finFunctionFinEquiv r).val (by omega)]
        norm_num
    _ = ∑ r : Fin (2^j), if r.val < B then (1:ℝ) else 0 := by
      exact e.sum_comp (fun r : Fin (2^j) => if r.val < B then (1:ℝ) else 0)
    _ ≤ B := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc := (Finset.card_le_card_of_injOn (fun r : Fin (2^j) => r.val)
        (by intro r hr; simp_all) (by intro a ha b hb hab; exact Fin.ext hab) :
          (Finset.univ.filter (fun r : Fin (2^j) => r.val < B)).card ≤ (Finset.range B).card)
      rw [Finset.card_range] at hc
      exact_mod_cast hc

end ButterflyWalsh
