import ResiduePrefix

open scoped BigOperators
open Finset

namespace ButterflyWalsh

theorem parityPrefix_step (B m r : ℕ) (hm : 0 < m) (hr : r < m) :
    parityPrefix (B+1) m r = parityPrefix B m r +
      (if B % m = r then (-1 : ℝ) ^ (B / m % 2) else 0) := by
  let R := B % (2*m)
  have hR : R < 2*m := Nat.mod_lt _ (by omega)
  have hdiv : B / m % 2 = R / m := by
    dsimp [R]
    rw [Nat.mod_mul_left_div_self]
  have hmod : B % m = R % m := by
    dsimp [R]
    rw [Nat.mod_mul_left_mod]
  have hsucc : (B+1) % (2*m) = (R+1) % (2*m) := by
    dsimp [R]
    have hh : 1 % (2*m) = 1 := Nat.mod_eq_of_lt (by omega)
    nth_rw 1 [Nat.add_mod]
    rw [hh]
  rw [hdiv,hmod]
  unfold parityPrefix
  change (if r < m ∧ r < (B+1) % (2*m) ∧ (B+1) % (2*m) ≤ r+m then (1:ℝ) else 0) =
    (if r < m ∧ r < R ∧ R ≤ r+m then 1 else 0) +
      if R % m = r then (-1 : ℝ)^(R/m) else 0
  rw [hsucc]
  by_cases hlt : R < m
  · have hd : R/m = 0 := Nat.div_eq_of_lt hlt
    have hmod' : R%m = R := Nat.mod_eq_of_lt hlt
    have hnext : (R+1)%(2*m) = R+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hmod',hnext,pow_zero]
    split <;> split <;> split <;> first | omega | simp
  · have hd : R/m = 1 := by
      have hh := Nat.div_add_mod R m
      have hp := Nat.mod_lt R hm
      have hle : R / m ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
      have hge : 1 ≤ R / m := (Nat.le_div_iff_mul_le hm).2 (by omega)
      omega
    have hmod' : R%m = R-m := by
      have hh := Nat.div_add_mod R m
      rw [hd, mul_one] at hh
      omega
    rw [hd,hmod',pow_one]
    by_cases he : R+1 = 2*m
    · rw [he, Nat.mod_self]
      split <;> split <;> split <;> first | omega | simp
    · have hnext : (R+1)%(2*m) = R+1 := Nat.mod_eq_of_lt (by omega)
      rw [hnext]
      split <;> split <;> split <;> first | omega | simp

theorem parityPrefix_eq_sum (B m r : ℕ) (hm : 0 < m) (hr : r < m) :
    parityPrefix B m r = ∑ b ∈ Finset.range B,
      if b % m = r then (-1 : ℝ)^(b / m % 2) else 0 := by
  induction B with
  | zero => simp [parityPrefix]
  | succ B ih =>
    rw [parityPrefix_step B m r hm hr, Finset.sum_range_succ, ih]

end ButterflyWalsh
