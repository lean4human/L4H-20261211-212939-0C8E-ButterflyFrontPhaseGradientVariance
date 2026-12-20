import SameRowIntegral
open MeasureTheory Finset
open scoped BigOperators
namespace ButterflyWalsh
variable {K : ℕ}

theorem bit_match_flip (x y z w : Fin 2) (h : x≠y) (h' : z≠w) :
    decide (x=z) = decide (y=w) := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> simp_all

theorem bit_match_one_flip (x y z : Fin 2) (h : y≠z) :
    decide (x=y) ≠ decide (x=z) := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

theorem moment_cross_row (i a j b : ButterflyMode K) (t r : Fin K)
    (hdef : a t ≠ b t) (htop : ∀ k : Fin K, t.val < k.val → a k=b k)
    (hrow : i r ≠ j r) (hbot : ∀ k : Fin K, k.val < r.val → i k=j k) (s : Fin K) :
    jointAngleMoment (pathGate i a s) (pathGate j b s)
        (decide (i s=a s)) (decide (j s=b s)) =
      if t.val ≤ s.val ∧ s.val ≤ r.val then
        if (s=t ∧ s≠r) ∨ (s=r ∧ s≠t) then 1/8 else 3/8
      else 1/4 := by
  have hgate : pathGate i a s = pathGate j b s ↔ t.val ≤ s.val ∧ s.val ≤ r.val := by
    rw [gate_overlap_iff]
    constructor
    · rintro ⟨hi,ha⟩
      constructor
      · by_contra! h
        exact hdef (ha t h)
      · by_contra! h
        exact hrow (hi r h)
    · rintro ⟨ht,hr⟩
      exact ⟨fun k hk => hbot k (by omega),fun k hk => htop k (by omega)⟩
  by_cases he : t.val ≤ s.val ∧ s.val ≤ r.val
  · have hg := hgate.mpr he
    rw [jointAngleMoment,ite_eq_left hg,ite_eq_left he]
    by_cases hst : s=t
    · subst s
      by_cases htr : t=r
      · subst r
        simp [bit_match_flip _ _ _ _ hrow hdef]
      · have hlt : t.val<r.val := by
          have hn : t.val≠r.val := fun he => htr (Fin.ext he)
          omega
        have hr' := hbot t hlt
        have hmatch := bit_match_one_flip (i t) (a t) (b t) hdef
        simp [hr'.symm,hmatch,htr]
    · by_cases hsr : s=r
      · subst s
        have hlt : t.val<r.val := by
          have hn : r.val≠t.val := fun he => hst (Fin.ext he)
          omega
        have ha := htop r hlt
        have hmatch : decide (i r=a r) ≠ decide (j r=a r) := by
          generalize i r = x at hrow
          generalize j r = y at hrow
          generalize a r = z
          fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
        simp [ha.symm,hmatch,hst]
      · have ht : t.val<s.val := by
          have hn : s.val≠t.val := fun he => hst (Fin.ext he)
          omega
        have hr : s.val<r.val := by
          have hn : s.val≠r.val := fun he => hsr (Fin.ext he)
          omega
        simp [hbot s hr,htop s ht,hst,hsr]
  · have hg := fun h => he (hgate.mp h)
    rw [jointAngleMoment, ite_eq_right hg, ite_eq_right he]

end ButterflyWalsh
