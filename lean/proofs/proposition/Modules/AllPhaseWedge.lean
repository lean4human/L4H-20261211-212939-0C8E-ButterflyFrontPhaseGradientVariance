import GroupedPolynomial
import MeanZero

open Matrix Function Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace ButterflyVariance
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
lemma phaseChar_neg_angle (m : ℤ) (θ : ℝ) :
    phaseChar m (-θ) = phaseChar (-m) θ := by
  unfold phaseChar
  push_cast
  congr 1
  ring

omit [LinearOrder ι] in
lemma torusChar_neg_angle (v : ι → ℤ) (θ : ι → ℝ) :
    torusChar v (-θ) = torusChar (-v) θ := by
  unfold torusChar
  simp_rw [Pi.neg_apply,phaseChar_neg_angle]

lemma torusChar_charge (a : ι) (θ : ι → ℝ) :
    torusChar (charge a) θ = phaseChar 1 (θ a) := by
  unfold torusChar charge
  have he (x : ι) : phaseChar (if x=a then 1 else 0) (θ x) =
      if x=a then phaseChar 1 (θ x) else 1 := by
    split <;> simp [phaseChar]
  simp_rw [he]
  exact Fintype.prod_ite_eq' a _

def allPhaseWedge (z : ι × ι → ℂ) (θ : ι → ℝ) : ι × ι → ℂ :=
  fun a => z a * phaseChar (-1) (θ a.1) * phaseChar (-1) (θ a.2)

lemma allPhase_term (z : ι × ι → ℂ) (R : (ι × ι) → (ι × ι) → ℂ)
    (θ : ι → ℝ) (q r : ι × ι) :
    allPhaseWedge z θ q * R q r * star (allPhaseWedge z θ r) =
      (z q * R q r * star (z r))*torusChar (phasePairFreq q.1 q.2 r.1 r.2) (-θ) := by
  unfold phasePairFreq allPhaseWedge
  rw [torusChar_neg_angle]
  have he : -(charge q.1+charge q.2-charge r.1-charge r.2) =
      -charge q.1 + (-charge q.2) + charge r.1 + charge r.2 := by abel
  rw [he]
  simp_rw [torusChar_add,← torusChar_star,torusChar_charge,phaseChar_star,star_mul]
  simp only [phaseChar_star,neg_neg]
  ring

theorem allPhase_cross_integral (p : ι) (F : (ι × ι) → (ι × ι) → ℂ)
    (hdiag : ∀ q, F (p,p) q = 0)
    (hdiag' : ∀ q a, F q (a,a) = 0)
    (hs' : ∀ a b q, F q (a,b) = F q (b,a)) :
    (∫ θ, (2*(crossSum p (fun q r => F q r *
      torusChar (phasePairFreq q.1 q.2 r.1 r.2) (-θ))).im)^2
      ∂angleProduct ι) = 2 * ∑ v, Complex.normSq (groupedCoeff p F v) := by
  simp_rw [← grouped_polynomial_eq_cross p F _ hdiag hdiag' hs']
  have hp (θ : ι → ℝ) :
      phasePolynomial (groupedCoeff p F) (pairFrequency p) (-θ) =
        phasePolynomial (groupedCoeff p F) (fun v => -pairFrequency p v) θ := by
    unfold phasePolynomial
    simp_rw [torusChar_neg_angle]
  simp_rw [hp]
  have hi : Injective (fun v => -pairFrequency p v) := by
    intro v w hw
    apply pairFrequency_injective p
    exact neg_injective hw
  have hs : ∀ v w, -pairFrequency p v + -pairFrequency p w ≠ 0 := by
    intro v w h
    apply frequency_no_opposite p v w
    rw [← neg_add,neg_eq_zero] at h
    exact h
  have he (θ : ι → ℝ) : (2*(phasePolynomial (groupedCoeff p F)
     (fun v => -pairFrequency p v) θ).im)^2 =
      4*(phasePolynomial (groupedCoeff p F) (fun v => -pairFrequency p v) θ).im^2 := by ring
  simp_rw [he,integral_const_mul]
  rw [complex_square_variance _ _ hi hs]
  ring

end ButterflyVariance
