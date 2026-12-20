import WalshTranslation

open Finset
open scoped BigOperators

namespace ButterflyWalsh

private theorem entrySign_sq {d : ℕ} (p s t : Mode d) :
    (walshEntry p s * walshEntry p t)^2 = 1 := by
  rw [mul_pow,walshEntry_sq,walshEntry_sq,one_mul]

theorem blockCorrection_xor {d : ℕ} (x y u v p : Mode d) (b : Bits d) :
    blockCorrection (modeXor x p) (modeXor y p) (modeXor u p) (modeXor v p) b =
      blockCorrection x y u v b := by
  unfold blockCorrection
  simp_rw [entryDet_xor]
  have hsum :
      (∑ s : Fin 4, ∑ t : Fin 4, if s < t then
        entryDet x y (s,b) (t,b) * (walshEntry p (s,b)*walshEntry p (t,b)) *
        (entryDet u v (s,b) (t,b) * (walshEntry p (s,b)*walshEntry p (t,b))) else 0) =
      ∑ s : Fin 4, ∑ t : Fin 4, if s < t then
        entryDet x y (s,b) (t,b) * entryDet u v (s,b) (t,b) else 0 := by
    apply Finset.sum_congr rfl
    intro s hs
    apply Finset.sum_congr rfl
    intro t ht
    split
    · calc
        _ = entryDet x y (s,b) (t,b) * entryDet u v (s,b) (t,b) *
            (walshEntry p (s,b)*walshEntry p (t,b))^2 := by ring
        _ = _ := by rw [entrySign_sq,mul_one]
    · rfl
  rw [hsum, ← block_coherence_sign p b]
  have h := entrySign_sq p (0,b) (1,b)
  have hs : (walshEntry p (0,b) * walshEntry p (1,b)) *
      (walshEntry p (0,b) * walshEntry p (1,b)) = 1 := by
    rw [← pow_two,h]
  rw [← add_mul, ← add_mul, mul_mul_mul_comm, hs, mul_one]

theorem spreadFromBlocks_xor {d : ℕ} (B : ℕ) (x y u v p : Mode d) :
    spreadFromBlocks B (modeXor x p) (modeXor y p) (modeXor u p) (modeXor v p) =
      spreadFromBlocks B x y u v := by
  unfold spreadFromBlocks
  simp_rw [walshBlockGram_xor,blockCorrection_xor]

theorem normalizedSpread_xor {d : ℕ} (B : ℕ) (x y u v p : Mode d) :
    normalizedSpread B (modeXor x p) (modeXor y p) (modeXor u p) (modeXor v p) =
      normalizedSpread B x y u v := by
  rw [normalizedSpread_eq,spreadFromBlocks_xor,normalizedSpread_eq]

theorem joinMode_xor {d : ℕ} (a p : Mode d) :
    joinMode (modeXor a p) = fun i => joinMode a i + joinMode p i := by
  funext i
  unfold joinMode modeXor
  simp only [lowDigits_xor]
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp
  · intro j
    simp

theorem modeXor_self {d : ℕ} (p : Mode d) :
    modeXor p p = (0,0) := by
  apply joinMode_injective
  rw [joinMode_xor]
  funext i
  have h (x : Fin 2) : x+x=0 := by fin_cases x <;> decide
  rw [h]
  change _ = Fin.append (lowDigits 0) (0 : Bits d) i
  refine Fin.addCases ?_ ?_ i <;> intro j
  · rw [Fin.append_left]; fin_cases j <;> decide
  · simp

theorem modeXor_involutive {d : ℕ} (a p : Mode d) :
    modeXor (modeXor a p) p = a := by
  apply joinMode_injective
  simp only [joinMode_xor]
  funext i
  have h (x : Fin 2) : x+x=0 := by fin_cases x <;> decide
  rw [add_assoc,h,add_zero]

end ButterflyWalsh
