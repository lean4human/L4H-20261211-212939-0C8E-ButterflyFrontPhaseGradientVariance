import ActualMassJoint

open MeasureTheory Matrix Finset
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

noncomputable def highWeight {d : ℕ} (B : ℕ) (x : ButterflyMode (2+d)) : ℝ :=
  let a := (Equiv.ofBijective joinMode ⟨joinMode_injective,joinMode_surjective⟩).symm x
  if a.1=0 ∧ a.2≠0 then (prefixTransform B a.2)^2 else 0

theorem highWeight_join {d : ℕ} (B : ℕ) (a : Mode d) :
    highWeight B (joinMode a) =
      if a.1=0 ∧ a.2≠0 then (prefixTransform B a.2)^2 else 0 := by
  unfold highWeight
  rw [show (Equiv.ofBijective joinMode ⟨joinMode_injective,joinMode_surjective⟩).symm (joinMode a) = a from
    Equiv.symm_apply_apply (Equiv.ofBijective joinMode ⟨joinMode_injective,joinMode_surjective⟩) a]

theorem join_zero_highest {d : ℕ} (j : Fin d) (h : Bits j.val) :
    let a := joinMode (0, embeddedShell j h)
    let t : Fin (2+d) := Fin.natAdd 2 j
    (0 : ButterflyMode (2+d)) t ≠ a t ∧
    ∀ k : Fin (2+d), t.val<k.val → (0 : ButterflyMode (2+d)) k=a k := by
  dsimp only
  constructor
  · change (0 : Fin 2) ≠ (Fin.append (lowDigits 0) (embeddedShell j h)) (Fin.natAdd 2 j)
    rw [Fin.append_right,embeddedShell_highest]
    decide
  · intro k hk
    have hge : 2 ≤ k.val := by simp only [Fin.val_natAdd] at hk; omega
    let l : Fin d := ⟨k.val-2,by omega⟩
    have he : k=Fin.natAdd 2 l := by apply Fin.ext; simp [l]; omega
    rw [he]
    change (0 : Fin 2) = (Fin.append (lowDigits 0) (embeddedShell j h)) (Fin.natAdd 2 l)
    rw [Fin.append_right, embeddedShell_above]
    simp only [Fin.val_natAdd] at hk
    dsimp [l]
    omega

end ButterflyWalsh
