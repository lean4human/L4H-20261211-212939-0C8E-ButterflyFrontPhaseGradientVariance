import MaskedComponents

open MeasureTheory Matrix Finset
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
theorem maskedDisjoint_add (p : ι) (f g : ι→ι→ι→ℂ) (a b d : ι) :
    maskedDisjoint (fun d a b => f d a b+g d a b) p a b d =
      maskedDisjoint f p a b d+maskedDisjoint g p a b d := by
  unfold maskedDisjoint
  split <;> simp_all

omit [Fintype ι] in
theorem maskedShared_add (p : ι) (f g : ι→ι→ι→ℂ) (a d : ι) :
    maskedShared (fun d a b => f d a b+g d a b) p a d =
      maskedShared f p a d+maskedShared g p a d := by
  unfold maskedShared
  split <;> simp_all

theorem disjointSquare_masked (p : ι) (z : ι→ι→ℂ) (f : ι→ι→ι→ℂ) :
    disjointSquare p (fun q r => z q.1 q.2 * f q.2 r.1 r.2 * star (z r.1 r.2)) =
      varianceDisjoint (Ω:=Unit) (fun _ => z) (maskedDisjoint f p) p () := by
  unfold disjointSquare varianceDisjoint
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  unfold disjointMask maskedDisjoint threeMask
  by_cases hh : d≠p ∧ a≠p ∧ b≠p ∧ d≠a ∧ d≠b
  · by_cases hab : a<b
    · have hfull : d≠p ∧ a≠p ∧ b≠p ∧ d≠a ∧ d≠b ∧ a<b := by tauto
      rw [ite_eq_left hfull, ite_eq_left hab, ite_eq_left hh]
      simp only [Complex.normSq_mul,Complex.star_def,Complex.normSq_conj]
      ring
    · simp [hh,hab]
  · have hx : ¬(d≠p ∧ a≠p ∧ b≠p ∧ d≠a ∧ d≠b ∧ a<b) := by tauto
    simp [hx,hh]

theorem sharedSquare_masked (p : ι) (z : ι→ι→ℂ) (f : ι→ι→ι→ℂ) (hz : z p p=0) :
    sharedSquare p (fun q r => z q.1 q.2 * f q.2 r.1 r.2 * star (z r.1 r.2)) =
      varianceShared (Ω:=Unit) (fun _ => z) (maskedShared f p) p () := by
  unfold sharedSquare varianceShared sharedCoeff
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hh : a≠p
  · rw [ite_eq_left hh]
    congr 1
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hd' : d≠p
    · rw [maskedShared,ite_eq_left (And.intro hh hd')]
      ring
    · have e : d=p := not_ne_iff.mp hd'
      subst d
      simp [hz,maskedShared]
  · simp [hh,maskedShared]

theorem disjoint_three_le (p : ι) (z : ι→ι→ℂ) (f g h : ι→ι→ι→ℂ) :
    varianceDisjoint (Ω:=Unit) (fun _ => z)
      (maskedDisjoint (fun d a b => f d a b+g d a b+h d a b) p) p () ≤
      3*(varianceDisjoint (Ω:=Unit) (fun _ => z) (maskedDisjoint f p) p ()+
        varianceDisjoint (Ω:=Unit) (fun _ => z) (maskedDisjoint g p) p ()+
        varianceDisjoint (Ω:=Unit) (fun _ => z) (maskedDisjoint h p) p ()) := by
  unfold varianceDisjoint
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  apply Finset.sum_le_sum
  intro a ha
  apply Finset.sum_le_sum
  intro b hb
  by_cases hh : a<b
  · simp only [hh,ite_true,maskedDisjoint_add]
    have hle := mul_le_mul_of_nonneg_left
      (normSq_add_three_le (maskedDisjoint f p a b d) (maskedDisjoint g p a b d)
        (maskedDisjoint h p a b d))
      (mul_nonneg (Complex.normSq_nonneg (z p d)) (Complex.normSq_nonneg (z a b)))
    convert hle using 1
    ring
  · simp [hh]

theorem shared_three_le (p : ι) (z : ι→ι→ℂ) (f g h : ι→ι→ι→ℂ) :
    varianceShared (Ω:=Unit) (fun _ => z)
      (maskedShared (fun d a b => f d a b+g d a b+h d a b) p) p () ≤
      3*(varianceShared (Ω:=Unit) (fun _ => z) (maskedShared f p) p ()+
        varianceShared (Ω:=Unit) (fun _ => z) (maskedShared g p) p ()+
        varianceShared (Ω:=Unit) (fun _ => z) (maskedShared h p) p ()) := by
  unfold varianceShared
  simp only [maskedShared_add,add_mul,Finset.sum_add_distrib]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => normSq_add_three_le _ _ _

end ButterflyWalsh
