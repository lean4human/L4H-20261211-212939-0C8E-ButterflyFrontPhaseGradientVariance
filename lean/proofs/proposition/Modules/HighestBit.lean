import CircuitUnitaryFull
import IntegratedBounds

open Finset MeasureTheory
open scoped BigOperators

namespace ButterflyWalsh

variable {K : ℕ}

theorem highest_differing_bit (a b : ButterflyMode K) (h : a≠b) :
    ∃ t : Fin K, a t≠b t ∧ ∀ k : Fin K, t.val<k.val → a k=b k := by
  classical
  let S := Finset.univ.filter (fun k : Fin K => a k≠b k)
  have hs : S.Nonempty := by
    by_contra! he
    apply h
    funext k
    by_contra hk
    have hm : k ∈ S := by simp [S,hk]
    rw [he] at hm
    exact Finset.notMem_empty k hm
  let t := S.max' hs
  have hm := S.max'_mem hs
  refine ⟨t,(Finset.mem_filter.mp hm).2,?_⟩
  intro k hk
  by_contra hn
  have hkm : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
  have hl := S.le_max' k hkm
  exact (not_lt_of_ge hl) hk

theorem lowest_differing_bit (i j : ButterflyMode K) (h : i≠j) :
    ∃ r : Fin K, i r≠j r ∧ ∀ k : Fin K, k.val<r.val → i k=j k := by
  classical
  let S := Finset.univ.filter (fun k : Fin K => i k≠j k)
  have hs : S.Nonempty := by
    by_contra! he
    apply h
    funext k
    by_contra hk
    have hm : k ∈ S := by simp [S,hk]
    rw [he] at hm
    exact Finset.notMem_empty k hm
  let r := S.min' hs
  have hm := S.min'_mem hs
  refine ⟨r,(Finset.mem_filter.mp hm).2,?_⟩
  intro k hk
  by_contra hn
  have hkm : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
  have hl := S.min'_le k hkm
  exact (not_lt_of_ge hl) hk

theorem embeddedShell_highest {d : ℕ} (j : Fin d) (h : Bits j.val) :
    embeddedShell j h j = 1 := by
  unfold embeddedShell zeroExtend
  rw [dite_eq_left (by omega)]
  change shellMode h (Fin.last j.val) = 1
  simp [shellMode]

theorem embeddedShell_above {d : ℕ} (j : Fin d) (h : Bits j.val) (k : Fin d)
    (hk : j.val<k.val) : embeddedShell j h k = 0 := by
  unfold embeddedShell zeroExtend
  rw [dite_eq_right (by omega)]

theorem shell_decomposition {d : ℕ} (x : Bits d) (hx : x≠0) :
    ∃ j : Fin d, ∃ h : Bits j.val, embeddedShell j h=x := by
  obtain ⟨j,hj,ht⟩ := highest_differing_bit x 0 hx
  refine ⟨j,fun k => x ⟨k.val,by have := k.isLt; omega⟩,?_⟩
  funext k
  by_cases hk : j.val < k.val
  · rw [embeddedShell_above _ _ _ hk]
    exact (ht k hk).symm
  · by_cases hkj : k=j
    · subst k
      rw [embeddedShell_highest]
      have hh : ∀ v : Fin 2, v ≠ 0 → v=1 := by
        intro v hv
        fin_cases v <;> simp_all
      exact (hh (x j) hj).symm
    · have hlt : k.val<j.val := by
        have hne : k.val≠j.val := fun h => hkj (Fin.ext h)
        omega
      unfold embeddedShell zeroExtend
      rw [dite_eq_left (by omega)]
      change shellMode (fun k : Fin j.val => x ⟨k.val,by have := k.isLt; omega⟩) (Fin.castSucc ⟨k.val,hlt⟩) = x k
      unfold shellMode
      rw [Fin.snoc_castSucc]

end ButterflyWalsh
