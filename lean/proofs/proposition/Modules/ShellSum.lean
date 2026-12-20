import HighestBit

open Finset
open scoped BigOperators

namespace ButterflyWalsh

theorem embeddedShell_low {d : ℕ} (j : Fin d) (h : Bits j.val) (k : Fin j.val) :
    embeddedShell j h ⟨k.val,by have := k.isLt; omega⟩ = h k := by
  unfold embeddedShell zeroExtend
  rw [dite_eq_left (by change k.val < j.val+1; omega)]
  change shellMode h (Fin.castSucc k) = h k
  unfold shellMode
  rw [Fin.snoc_castSucc]

theorem embeddedShell_nonzero {d : ℕ} (j : Fin d) (h : Bits j.val) :
    embeddedShell j h ≠ 0 := by
  intro he
  have h := congrFun he j
  rw [embeddedShell_highest] at h
  exact (show (1 : Fin 2) ≠ 0 by decide) h

theorem embeddedShell_inj_index {d : ℕ} (j k : Fin d) (x : Bits j.val) (y : Bits k.val)
    (he : embeddedShell j x = embeddedShell k y) : j=k := by
  rcases lt_trichotomy j k with h|h|h
  · have hh := congrFun he k
    rw [embeddedShell_above j x k h, embeddedShell_highest] at hh
    exact (Fin.zero_ne_one hh).elim
  · exact h
  · have hh := congrFun he j
    rw [embeddedShell_highest, embeddedShell_above k y j h] at hh
    exact (show (1 : Fin 2) ≠ 0 by decide) hh |>.elim

noncomputable def shellEquiv (d : ℕ) :
    (Σ j : Fin d, Bits j.val) ≃ {x : Bits d // x≠0} :=
  Equiv.ofBijective (fun p => ⟨embeddedShell p.1 p.2,embeddedShell_nonzero p.1 p.2⟩) (by
    constructor
    · rintro ⟨j,x⟩ ⟨k,y⟩ he
      have hh := congrArg Subtype.val he
      have hj := embeddedShell_inj_index j k x y hh
      subst k
      congr 1
      funext i
      have hi := congrFun hh (⟨i.val, by have := i.isLt; omega⟩ : Fin d)
      change embeddedShell j x ⟨i.val, _⟩ = embeddedShell j y ⟨i.val, _⟩ at hi
      rwa [embeddedShell_low,embeddedShell_low] at hi
    · intro x
      obtain ⟨j,h,he⟩ := shell_decomposition x.val x.property
      exact ⟨⟨j,h⟩,Subtype.ext he⟩)

theorem nonzero_shell_sum {d : ℕ} (f : Bits d → ℝ) :
    (∑ x : {x : Bits d // x≠0}, f x.val) =
      ∑ j : Fin d, ∑ h : Bits j.val, f (embeddedShell j h) := by
  classical
  rw [← (shellEquiv d).sum_comp (fun x => f x.val), Fintype.sum_sigma]
  rfl

end ButterflyWalsh
