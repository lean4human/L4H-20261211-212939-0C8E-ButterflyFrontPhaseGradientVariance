import FlatSupport

open scoped BigOperators
open Finset

namespace ButterflyWalsh

theorem exists_sparse_exponent (B d : ℕ) (hB : 0 < B) (hBd : B ≤ 2^d) :
    ∃ r : ℕ, r ≤ d ∧ B ≤ 2^r ∧ 2^r < 2*B := by
  have hex : ∃ r : ℕ, B ≤ 2^r := ⟨d,hBd⟩
  let r := Nat.find hex
  have hr : r ≤ d := Nat.find_min' hex hBd
  have hh : B ≤ 2^r := Nat.find_spec hex
  refine ⟨r,hr,hh,?_⟩
  by_cases hz : r = 0
  · rw [hz, pow_zero]
    omega
  · have hp : r-1 < r := by omega
    have hn : ¬ B ≤ 2^(r-1) := Nat.find_min hex hp
    have he : 2^r = 2^(r-1)*2 := by
      rw [← pow_succ]
      congr 1
      omega
    rw [he]
    omega

theorem sparseSupport_card_lower {d r B : ℕ} (hr : r ≤ d) (hB : 0 < B)
    (hsmall : 2^r < 2*B) :
    (2 : ℝ)^d / (2*B) ≤ ((Finset.univ.image (lowerSupport hr)).card : ℝ) := by
  rw [lowerSupport_card]
  push_cast
  apply (div_le_iff₀ (by positivity)).mpr
  have he : (2:ℝ)^d = (2:ℝ)^(d-r) * 2^r := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast hsmall.le

end ButterflyWalsh
