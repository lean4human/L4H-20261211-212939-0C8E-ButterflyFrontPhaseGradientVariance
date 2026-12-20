import JointMomentBounds

open Matrix Function Finset
open scoped BigOperators

namespace ButterflyWalsh

variable {K : ℕ}

def flipBit (s : Fin K) (r : ButterflyMode K) : ButterflyMode K :=
  Function.update r s (1-r s)

theorem flipBit_at (s : Fin K) (r : ButterflyMode K) : flipBit s r s ≠ r s := by
  simp only [flipBit, update_self]
  generalize r s = x
  fin_cases x <;> decide

theorem flipBit_off (s : Fin K) (r : ButterflyMode K) (b : Fin K) (hb : b ≠ s) :
    flipBit s r b = r b := by
  simp [flipBit, hb]

theorem flipBit_ne (s : Fin K) (r : ButterflyMode K) : flipBit s r ≠ r :=
  fun h => flipBit_at s r (congrFun h s)

theorem flipBit_involutive (s : Fin K) (r : ButterflyMode K) :
    flipBit s (flipBit s r) = r := by
  funext b
  by_cases hb : b=s
  · subst b
    simp only [flipBit, update_self]
    generalize r s = x
    fin_cases x <;> decide
  · simp [flipBit_off, hb]

theorem gate_support (s : Fin K) (r c : ButterflyMode K) :
    (∀ b : Fin K, b ≠ s → r b = c b) ↔ c=r ∨ c=flipBit s r := by
  constructor
  · intro h
    by_cases hs : c s=r s
    · left
      funext b
      by_cases hb : b=s
      · simpa [hb] using hs
      · exact (h b hb).symm
    · right
      funext b
      by_cases hb : b=s
      · subst b
        simp only [flipBit, update_self]
        generalize c s = x at hs ⊢
        generalize r s = y at hs ⊢
        fin_cases x <;> fin_cases y <;> simp_all
      · rw [flipBit_off s r b hb]
        exact (h b hb).symm
  · rintro (rfl | rfl)
    · exact fun _ _ => rfl
    · exact fun b hb => (flipBit_off s r b hb).symm

def gateLabel (s : Fin K) (r : ButterflyMode K) : ButterflyPairLabel s :=
  fun b => r b.val

noncomputable def rotationAngle (angles : ButterflyAngles K) (s : Fin K) (r : ButterflyMode K) : ℝ :=
  angles (Sum.inl ⟨s, gateLabel s r⟩)

theorem rotationAngle_flip (angles : ButterflyAngles K) (s : Fin K) (r : ButterflyMode K) :
    rotationAngle angles s (flipBit s r) = rotationAngle angles s r := by
  have h : gateLabel s (flipBit s r) = gateLabel s r := by
    funext b
    exact flipBit_off s r b.val b.property
  simp [rotationAngle,h]

theorem rotation_apply_diag (angles : ButterflyAngles K) (s : Fin K) (r : ButterflyMode K) :
    butterflyRotation angles s r r = (Real.cos (rotationAngle angles s r):ℂ) := by
  unfold butterflyRotation rotationAngle
  simp only [implies_true, ite_true]
  rfl

theorem rotation_apply_flip (angles : ButterflyAngles K) (s : Fin K) (r : ButterflyMode K) :
    butterflyRotation angles s r (flipBit s r) =
      if r s=0 then -(Real.sin (rotationAngle angles s r):ℂ)
      else (Real.sin (rotationAngle angles s r):ℂ) := by
  unfold butterflyRotation
  rw [ite_eq_left ((gate_support s r (flipBit s r)).mpr (Or.inr rfl))]
  have hn : r s ≠ flipBit s r s := (flipBit_at s r).symm
  rw [ite_eq_right hn]
  have he : (fun b : {b : Fin K // b ≠ s} => flipBit s r b.val) = gateLabel s r := by
    funext b
    exact flipBit_off s r b.val b.property
  rw [he]
  rfl

theorem rotation_apply_zero (angles : ButterflyAngles K) (s : Fin K) (r c : ButterflyMode K)
    (h₁ : c ≠ r) (h₂ : c ≠ flipBit s r) : butterflyRotation angles s r c = 0 := by
  unfold butterflyRotation
  rw [ite_eq_right (fun h => ((gate_support s r c).mp h).elim h₁ h₂)]

end ButterflyWalsh
