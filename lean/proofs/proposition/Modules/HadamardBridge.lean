import RDMSpreadIdentity
import Target

open scoped BigOperators
open Finset

namespace ButterflyWalsh

abbrev LowBits := Fin 2 → Fin 2

def lowDigits (s : Fin 4) : LowBits := finFunctionFinEquiv.symm s

def joinMode {j : ℕ} (x : Mode j) : ButterflyMode (2+j) :=
  Fin.append (lowDigits x.1) x.2

theorem lowCharacter_eq (a s : Fin 4) :
    (lowCharacter a s : ℝ) = character (lowDigits s) (lowDigits a) := by
  unfold character
  rw [Fin.prod_univ_two]
  unfold lowCharacter lowDigits
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, finDigits_val]
  norm_num [pow_add, Nat.mul_comm]
  have ha : a.val / 2 < 2 := by have := a.isLt; omega
  have hs : s.val / 2 < 2 := by have := s.isLt; omega
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hs]

theorem character_eq_pow {j : ℕ} (r h : Bits j) :
    character r h = (-1 : ℝ)^(∑ i : Fin j, (r i).val*(h i).val) := by
  unfold character
  rw [Finset.prod_pow_eq_pow_sum]

theorem butterflyHadamard_join {j : ℕ} (x s : Mode j) :
    butterflyHadamard (2+j) (joinMode x) (joinMode s) =
      (walshEntry x s : ℂ) / (Real.sqrt ((2 : ℝ)^(2+j)) : ℂ) := by
  unfold butterflyHadamard walshEntry joinMode
  rw [lowCharacter_eq, character_eq_pow, character_eq_pow, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one]
  rw [pow_add]
  congr 2
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_comm _ _
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_comm _ _

end ButterflyWalsh
