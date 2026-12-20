import FourierVariance

open Finset
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

variable {ι : Type*} [LinearOrder ι]

abbrev DisjointTriple (p : ι) :=
  {v : ι × ι × ι // v.1 ≠ p ∧ v.2.1 ≠ p ∧ v.2.2 ≠ p ∧
    v.1 ≠ v.2.1 ∧ v.1 ≠ v.2.2 ∧ v.2.1 < v.2.2}

abbrev SharedIndex (p : ι) := {a : ι // a ≠ p}

def charge (a : ι) (x : ι) : ℤ := if x=a then 1 else 0

def pairFrequency (p : ι) (v : DisjointTriple p ⊕ SharedIndex p) : ι → ℤ :=
  match v with
  | .inl v => fun x => charge p x + charge v.1.1 x - charge v.1.2.1 x - charge v.1.2.2 x
  | .inr a => fun x => charge p x - charge a.1 x

lemma pairFrequency_at_p (p : ι) (v : DisjointTriple p ⊕ SharedIndex p) :
    pairFrequency p v p = 1 := by
  rcases v with v|a
  · obtain ⟨v,hc,ha,hb,_,_,_⟩ := v
    simp [pairFrequency,charge,Ne.symm hc,Ne.symm ha,Ne.symm hb]
  · simp [pairFrequency,charge,Ne.symm a.2]

lemma frequency_no_opposite (p : ι) (v w : DisjointTriple p ⊕ SharedIndex p) :
    pairFrequency p v + pairFrequency p w ≠ 0 := by
  intro h
  have hh := congrFun h p
  change pairFrequency p v p + pairFrequency p w p = 0 at hh
  rw [pairFrequency_at_p,pairFrequency_at_p] at hh
  omega

lemma disjoint_frequency_positive_iff (p : ι) (v : DisjointTriple p) (x : ι) (hx : x ≠ p) :
    pairFrequency p (.inl v) x = 1 ↔ x=v.1.1 := by
  obtain ⟨v,hc,ha,hb,hca,hcb,hab⟩ := v
  rcases v with ⟨c,a,b⟩
  by_cases hxc : x=c
  · subst x; simp [pairFrequency, charge, hx, hca,hcb]
  · by_cases hxa : x=a <;> by_cases hxb : x=b <;>
      simp [pairFrequency,charge,hx,hxc,hxa,hxb] <;> aesop

lemma disjoint_frequency_negative_iff (p : ι) (v : DisjointTriple p) (x : ι) :
    pairFrequency p (.inl v) x = -1 ↔ x=v.1.2.1 ∨ x=v.1.2.2 := by
  obtain ⟨v,hc,ha,hb,hca,hcb,hab⟩ := v
  rcases v with ⟨c,a,b⟩
  by_cases hxa : x=a
  · subst x
    simp [pairFrequency,charge,ha,Ne.symm hca,hab.ne]
  · by_cases hxb : x=b
    · subst x
      simp [pairFrequency,charge,hb,Ne.symm hcb,hab.ne.symm]
    · by_cases hxp : x=p <;> by_cases hxc : x=c <;>
        simp [pairFrequency,charge,hxa,hxb,hxp,hxc] <;> aesop

lemma shared_frequency_negative_iff (p : ι) (v : SharedIndex p) (x : ι) :
    pairFrequency p (.inr v) x = -1 ↔ x=v.1 := by
  by_cases h : x=v.1
  · subst x
    simp [pairFrequency,charge,v.2]
  · by_cases h' : x=p <;> simp [pairFrequency,charge,h,h',Ne.symm v.2]

lemma shared_frequency_not_positive (p : ι) (v : SharedIndex p) (x : ι) (hx : x≠p) :
    pairFrequency p (.inr v) x ≠ 1 := by
  by_cases h : x=v.1
  · subst x; simp [pairFrequency,charge,v.2]
  · simp [pairFrequency,charge,h,hx]

theorem pairFrequency_injective (p : ι) : Function.Injective (pairFrequency p) := by
  intro v w h
  rcases v with v|v <;> rcases w with w|w
  · apply congrArg Sum.inl
    apply Subtype.ext
    have hc : v.1.1=w.1.1 := (disjoint_frequency_positive_iff p w v.1.1 v.2.1).mp
      (by rw [← congrFun h v.1.1]; exact (disjoint_frequency_positive_iff p v _ v.2.1).mpr rfl)
    have ha : v.1.2.1=w.1.2.1 ∨ v.1.2.1=w.1.2.2 := (disjoint_frequency_negative_iff p w _).mp
      (by rw [← congrFun h v.1.2.1]; exact (disjoint_frequency_negative_iff p v _).mpr (Or.inl rfl))
    have hb : v.1.2.2=w.1.2.1 ∨ v.1.2.2=w.1.2.2 := (disjoint_frequency_negative_iff p w _).mp
      (by rw [← congrFun h v.1.2.2]; exact (disjoint_frequency_negative_iff p v _).mpr (Or.inr rfl))
    have hv := v.2.2.2.2.2.2
    have hw := w.2.2.2.2.2.2
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact False.elim (hv.ne (ha.trans hb.symm))
    · exact Prod.ext hc (Prod.ext ha hb)
    · exact False.elim (hw.not_gt (ha ▸ hb ▸ hv))
    · exact False.elim (hv.ne (ha.trans hb.symm))
  · exact False.elim (shared_frequency_not_positive p w v.1.1 v.2.1
      (by rw [← congrFun h v.1.1]; exact (disjoint_frequency_positive_iff p v _ v.2.1).mpr rfl))
  · exact False.elim (shared_frequency_not_positive p v w.1.1 w.2.1
      (by rw [congrFun h w.1.1]; exact (disjoint_frequency_positive_iff p w _ w.2.1).mpr rfl))
  · apply congrArg Sum.inr
    apply Subtype.ext
    apply (shared_frequency_negative_iff p w v.1).mp
    rw [← congrFun h v.1]
    exact (shared_frequency_negative_iff p v _).mpr rfl

end ButterflyVariance
