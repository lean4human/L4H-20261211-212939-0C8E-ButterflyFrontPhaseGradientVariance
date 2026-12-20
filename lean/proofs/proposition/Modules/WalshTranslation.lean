import ActualWeightedSum

open Finset
open scoped BigOperators

namespace ButterflyWalsh

def lowXor (a b : Fin 4) : Fin 4 :=
  finFunctionFinEquiv (fun i => lowDigits a i + lowDigits b i)

def modeXor {d : ℕ} (x p : Mode d) : Mode d :=
  (lowXor x.1 p.1, fun i => x.2 i + p.2 i)

theorem lowDigits_xor (a b : Fin 4) :
    lowDigits (lowXor a b) = fun i => lowDigits a i + lowDigits b i := by
  unfold lowDigits lowXor
  rw [Equiv.symm_apply_apply]
  rfl

theorem walshEntry_xor {d : ℕ} (x p s : Mode d) :
    walshEntry (modeXor x p) s = walshEntry x s * walshEntry p s := by
  unfold walshEntry modeXor
  simp only [lowCharacter_eq,lowDigits_xor,character_add]
  ring

theorem walshEntry_sq {d : ℕ} (x s : Mode d) : walshEntry x s ^ 2 = 1 := by
  unfold walshEntry
  rw [mul_pow]
  have h : character s.2 x.2 ^ 2 = 1 := by
    rw [← sq_abs, abs_character, one_pow]
  rw [h,mul_one]
  generalize x.1 = a
  generalize s.1 = b
  fin_cases a <;> fin_cases b <;> norm_num [lowCharacter]

theorem walshBlockGram_xor {d : ℕ} (B : ℕ) (x y p : Mode d) :
    walshBlockGram B (modeXor x p) (modeXor y p) = walshBlockGram B x y := by
  unfold walshBlockGram
  simp_rw [walshEntry_xor]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro s hs
  calc
    _ = walshEntry x (s,blockDigits b d) * walshEntry y (s,blockDigits b d) *
        walshEntry p (s,blockDigits b d)^2 := by ring
    _ = _ := by rw [walshEntry_sq,mul_one]

theorem entryDet_xor {d : ℕ} (x y p s t : Mode d) :
    entryDet (modeXor x p) (modeXor y p) s t =
      entryDet x y s t * (walshEntry p s * walshEntry p t) := by
  unfold entryDet
  simp_rw [walshEntry_xor]
  ring

theorem block_coherence_sign {d : ℕ} (p : Mode d) (b : Bits d) :
    walshEntry p (0,b) * walshEntry p (1,b) =
      walshEntry p (2,b) * walshEntry p (3,b) := by
  unfold walshEntry
  have h : character b p.2 * character b p.2 = 1 := by
    rw [← pow_two,← sq_abs,abs_character,one_pow]
  calc
    _ = (lowCharacter p.1 0 : ℝ) * (lowCharacter p.1 1 : ℝ) := by
      rw [mul_mul_mul_comm,h,mul_one]
    _ = (lowCharacter p.1 2 : ℝ) * (lowCharacter p.1 3 : ℝ) := by
      generalize p.1 = a
      fin_cases a <;> norm_num [lowCharacter]
    _ = _ := by rw [mul_mul_mul_comm,h,mul_one]

end ButterflyWalsh
