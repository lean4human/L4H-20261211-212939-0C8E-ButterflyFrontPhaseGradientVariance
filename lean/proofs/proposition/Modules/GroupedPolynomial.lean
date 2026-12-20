import FrequencyDecompose

open MeasureTheory
open Finset
open scoped BigOperators
noncomputable section
namespace ButterflyVariance
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

lemma subtype_sum_indicator {κ A : Type*} [Fintype κ] [AddCommMonoid A]
    (P : κ → Prop) [DecidablePred P] (f : κ → A) :
    (∑ x : Subtype P, f x.1) = ∑ x, if P x then f x else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (univ.filter P) (fun x => by simp) f).symm

lemma grouped_polynomial_eq_cross (p : ι) (F : (ι × ι) → (ι × ι) → ℂ)
    (θ : ι → ℝ) (hdiag : ∀ q, F (p,p) q = 0)
    (hdiag' : ∀ q a, F q (a,a) = 0)
    (hs' : ∀ a b q, F q (a,b) = F q (b,a)) :
    phasePolynomial (groupedCoeff p F) (pairFrequency p) θ =
      crossSum p (fun q r => F q r * torusChar (phasePairFreq q.1 q.2 r.1 r.2) θ) := by
  classical
  unfold phasePolynomial
  rw [Fintype.sum_sum_type]
  unfold crossSum
  have hd : (∑ v : DisjointTriple p,
      groupedCoeff p F (.inl v)*torusChar (pairFrequency p (.inl v)) θ) =
      ∑ d, ∑ a, ∑ b, if d≠p ∧ a≠p ∧ b≠p ∧ d≠a ∧ d≠b ∧ a<b then
        F (p,d) (a,b)*torusChar (phasePairFreq p d a b) θ else 0 := by
    change (∑ v : DisjointTriple p, F (p,v.1.1) (v.1.2.1,v.1.2.2)*
      torusChar (phasePairFreq p v.1.1 v.1.2.1 v.1.2.2) θ) = _
    unfold DisjointTriple
    rw [subtype_sum_indicator _ (fun v : ι × ι × ι =>
      F (p,v.1) (v.2.1,v.2.2)*torusChar (phasePairFreq p v.1 v.2.1 v.2.2) θ),
      Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
  have hs : (∑ v : SharedIndex p,
      groupedCoeff p F (.inr v)*torusChar (pairFrequency p (.inr v)) θ) =
      ∑ a, if a≠p then sharedCoeff p F a*torusChar (charge p-charge a) θ else 0 := by
    change (∑ v : SharedIndex p, sharedCoeff p F v.1*torusChar (charge p-charge v.1) θ) = _
    unfold SharedIndex
    exact subtype_sum_indicator _ (fun a => sharedCoeff p F a*torusChar (charge p-charge a) θ)
  rw [hd,hs, ← sum_shared_terms p F θ hdiag hdiag' hs']
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : a≠p ∧ b≠p ∧ a<b
  · obtain ⟨ha,hb,hab⟩ := h
    by_cases hd : d=p
    · subst d; simp [ha,hb,hdiag,hab,Ne.symm]
    · by_cases hda : d=a <;> by_cases hdb : d=b <;> simp [hd,ha,hb,hab,hda,hdb]
  · have h₁ : ¬(d≠p ∧ a≠p ∧ b≠p ∧ d≠a ∧ d≠b ∧ a<b) := by tauto
    have h₂ : ¬(a≠p ∧ b≠p ∧ a<b ∧ (d=a ∨ d=b)) := by tauto
    simp [h,h₁,h₂]

theorem grouped_phase_integral (p : ι) (F : (ι × ι) → (ι × ι) → ℂ)
    (hdiag : ∀ q, F (p,p) q = 0)
    (hdiag' : ∀ q a, F q (a,a) = 0)
    (hs' : ∀ a b q, F q (a,b) = F q (b,a)) :
    (∫ θ, (2*(crossSum p (fun q r => F q r *
       torusChar (phasePairFreq q.1 q.2 r.1 r.2) θ)).im)^2
      ∂angleProduct ι) = 2 * ∑ v, Complex.normSq (groupedCoeff p F v) := by
  simp_rw [← grouped_polynomial_eq_cross p F _ hdiag hdiag' hs']
  have he (θ : ι → ℝ) : (2*(phasePolynomial (groupedCoeff p F) (pairFrequency p) θ).im)^2 =
      4*(phasePolynomial (groupedCoeff p F) (pairFrequency p) θ).im^2 := by ring
  simp_rw [he,MeasureTheory.integral_const_mul]
  rw [complex_square_variance _ _ (pairFrequency_injective p) (frequency_no_opposite p)]
  ring

end ButterflyVariance
