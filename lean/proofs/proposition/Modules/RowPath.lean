import Target
import Mathlib

open Matrix Finset
open scoped BigOperators

namespace ButterflyWalsh

variable {K : ℕ}


/-- The unique reverse path uses the output bits below s and input bits otherwise. -/
def pathMode (i a : ButterflyMode K) (s : ℕ) : ButterflyMode K :=
  fun b => if b.val < s then i b else a b

@[simp] theorem pathMode_zero (i a : ButterflyMode K) : pathMode i a 0 = a := by
  funext b
  simp [pathMode]

@[simp] theorem pathMode_top (i a : ButterflyMode K) : pathMode i a K = i := by
  funext b
  exact ite_eq_left b.isLt

theorem pathMode_off (i a : ButterflyMode K) (s : Fin K) (b : Fin K) (hb : b ≠ s) :
    pathMode i a (s.val+1) b = pathMode i a s.val b := by
  have hv : b.val ≠ s.val := fun h => hb (Fin.ext h)
  have he : b.val < s.val+1 ↔ b.val < s.val := by omega
  simp only [pathMode, he]

theorem pathMode_in (i a : ButterflyMode K) (s : Fin K) :
    pathMode i a s.val s = a s := by simp [pathMode]

theorem pathMode_out (i a : ButterflyMode K) (s : Fin K) :
    pathMode i a (s.val+1) s = i s := by
  simp [pathMode]

noncomputable def butterflyStride (angles : ButterflyAngles K) (s : Fin K) :
    Matrix (ButterflyMode K) (ButterflyMode K) ℂ :=
  butterflyRotation angles s * butterflyDiagonal (fun a => angles (Sum.inr (s,a)))

theorem stride_apply (angles : ButterflyAngles K) (s : Fin K) (r c : ButterflyMode K) :
    butterflyStride angles s r c = butterflyRotation angles s r c *
      (Circle.exp (-angles (Sum.inr (s,c))) : ℂ) := by
  simp [butterflyStride, butterflyDiagonal]

theorem stride_zero_of_off (angles : ButterflyAngles K) (s : Fin K) (r c : ButterflyMode K)
    (b : Fin K) (hb : b ≠ s) (hne : r b ≠ c b) :
    butterflyStride angles s r c = 0 := by
  rw [stride_apply]
  unfold butterflyRotation
  have h : ¬ ∀ bit : Fin K, bit ≠ s → r bit = c bit := by
    exact fun he => hne (he b hb)
  simp [h]

end ButterflyWalsh
