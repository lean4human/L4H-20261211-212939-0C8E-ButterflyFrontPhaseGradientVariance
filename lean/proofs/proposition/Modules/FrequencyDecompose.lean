import CrossPhase

open Finset
open scoped BigOperators
noncomputable section
namespace ButterflyVariance
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def phasePairFreq (p d a b : ι) : ι → ℤ :=
  charge p + charge d - charge a - charge b

def sharedCoeff (p : ι) (F : (ι × ι) → (ι × ι) → ℂ) (a : ι) : ℂ :=
  ∑ d, F (p,d) (a,d)

def groupedCoeff (p : ι) (F : (ι × ι) → (ι × ι) → ℂ)
    (v : DisjointTriple p ⊕ SharedIndex p) : ℂ :=
  match v with
  | .inl v => F (p,v.1.1) (v.1.2.1,v.1.2.2)
  | .inr a => sharedCoeff p F a.1

lemma sum_shared_terms (p : ι) (F : (ι × ι) → (ι × ι) → ℂ) (θ : ι → ℝ)
    (hdiag : ∀ q, F (p,p) q = 0)
    (hdiag' : ∀ q a, F q (a,a) = 0)
    (hs' : ∀ a b q, F q (a,b) = F q (b,a)) :
    (∑ d, ∑ a, ∑ b, if a≠p ∧ b≠p ∧ a<b ∧ (d=a ∨ d=b) then
      F (p,d) (a,b)*torusChar (phasePairFreq p d a b) θ else 0) =
    ∑ a, if a≠p then sharedCoeff p F a * torusChar (charge p - charge a) θ else 0 := by
  classical
  let G (d a : ι) := F (p,d) (a,d)*torusChar (charge p-charge a) θ
  have hf (d a b : ι) :
    (if a≠p ∧ b≠p ∧ a<b ∧ (d=a ∨ d=b) then
      F (p,d) (a,b)*torusChar (phasePairFreq p d a b) θ else 0) =
    (if a≠p ∧ b≠p ∧ a<b ∧ d=b then G b a else 0) +
    (if a≠p ∧ b≠p ∧ a<b ∧ d=a then G a b else 0) := by
    by_cases h : a≠p ∧ b≠p ∧ a<b
    · obtain ⟨ha,hb,hab⟩ := h
      by_cases hd : d=a
      · subst d
        have he : phasePairFreq p a a b = charge p-charge b := by unfold phasePairFreq; abel
        simp [ha,hb,hab,hab.ne,he,G,hs' a b]
      · by_cases hd' : d=b
        · subst d
          have he : phasePairFreq p b a b = charge p-charge a := by unfold phasePairFreq; abel
          simp [ha,hb,hab,hab.ne.symm,he,G]
        · simp [ha,hb,hab,hd,hd']
    · have h1 : ¬(a≠p ∧ b≠p ∧ a<b ∧ (d=a ∨ d=b)) := by tauto
      have h2 : ¬(a≠p ∧ b≠p ∧ a<b ∧ d=b) := by tauto
      have h3 : ¬(a≠p ∧ b≠p ∧ a<b ∧ d=a) := by tauto
      simp [h1,h2,h3]
  simp_rw [hf,Finset.sum_add_distrib]
  have h1 : (∑ d, ∑ a, ∑ b, if a≠p ∧ b≠p ∧ a<b ∧ d=b then G b a else 0) =
      ∑ a, ∑ b, if a≠p ∧ b≠p ∧ a<b then G b a else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : a≠p ∧ b≠p ∧ a<b
    · obtain ⟨ha,hb,hab⟩ := h
      simp [ha,hb,hab]
    · have hh (d : ι) : ¬(a≠p ∧ b≠p ∧ a<b ∧ d=b) := by tauto
      simp [h,hh]
  have h2 : (∑ d, ∑ a, ∑ b, if a≠p ∧ b≠p ∧ a<b ∧ d=a then G a b else 0) =
      ∑ a, ∑ b, if a≠p ∧ b≠p ∧ a<b then G a b else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : a≠p ∧ b≠p ∧ a<b
    · obtain ⟨ha,hb,hab⟩ := h
      simp [ha,hb,hab]
    · have hh (d : ι) : ¬(a≠p ∧ b≠p ∧ a<b ∧ d=a) := by tauto
      simp [h,hh]
  rw [h1,h2]
  rw [Finset.sum_comm (f := fun a b => if a≠p ∧ b≠p ∧ a<b then G a b else 0)]
  simp_rw [sharedCoeff,Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  have he (a : ι) : (if a≠p then ∑ d, F (p,d) (a,d)*torusChar (charge p-charge a) θ else 0) =
      ∑ d, if a≠p then G d a else 0 := by
    by_cases ha : a≠p <;> simp [ha,G]
  simp_rw [he]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases ha : a=p
  · subst a; simp
  · by_cases hb : b=p
    · subst b; simp [G,hdiag,ha]
    · rcases lt_trichotomy a b with h|h|h
      · simp [ha,hb,h,h.not_gt]
      · subst b; simp [G,hdiag',ha]
      · simp [ha,hb,h,h.not_gt]

end ButterflyVariance
