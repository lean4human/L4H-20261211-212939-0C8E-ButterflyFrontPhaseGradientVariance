import HalfJoint
import GroupedMask
import RouteVariance

open MeasureTheory Matrix Finset Function
open scoped BigOperators
noncomputable section
namespace ButterflyVariance
variable {K blocks : ℕ}

lemma topBit_ne_complement (a : ButterflyMode (K+1)) : topBit a ≠ topBit a+1 := by
  generalize topBit a = b
  fin_cases b <;> decide

lemma topBit_eq_complement (a p : ButterflyMode (K+1)) : topBit a ≠ topBit p ↔ topBit a=topBit p+1 := by
  generalize topBit a = x
  generalize topBit p = y
  fin_cases x <;> fin_cases y <;> decide

def routedRow (angles : ButterflyAngles (K+1)) (i j p : ButterflyMode (K+1)) :=
  butterflyCircuit (setFrontPhase (routedAngles angles i j p) 0)

lemma routedRow_norm_i (angles : ButterflyAngles (K+1)) (i j p a : ButterflyMode (K+1)) :
    Complex.normSq (routedRow angles i j p i a) =
      if topBit a=topBit p then halfPathMass angles i a else 0 := by
  unfold routedRow
  rw [← route_front_commute,routed_mass_i,halfPathMass_front]

lemma routedRow_norm_j (angles : ButterflyAngles (K+1)) (i j p a : ButterflyMode (K+1)) (hij : i≠j) :
    Complex.normSq (routedRow angles i j p j a) =
      if topBit a=topBit p+1 then halfPathMass angles j a else 0 := by
  unfold routedRow
  rw [← route_front_commute,routed_mass_j _ _ _ _ _ hij,halfPathMass_front]

lemma routedWedge_cross (angles : ButterflyAngles (K+1)) (i j p a c : ButterflyMode (K+1))
    (hij : i≠j) (ha : topBit a=topBit p) (hc : topBit c≠topBit p) :
    frozenWedge (routedAngles angles i j p) i j (a,c) =
      routedRow angles i j p i a * routedRow angles i j p j c := by
  have h1 : routedRow angles i j p i c=0 := by
    apply Complex.normSq_eq_zero.mp
    rw [routedRow_norm_i,ite_eq_right hc]
  have h2 : routedRow angles i j p j a=0 := by
    apply Complex.normSq_eq_zero.mp
    rw [routedRow_norm_j _ _ _ _ _ hij,ite_eq_right (by rw [ha]; exact topBit_ne_complement p)]
  change twoMinor (routedRow angles i j p) i j a c = _
  rw [twoMinor,h2,h1,zero_mul,sub_zero]

lemma routedWedge_same_half (angles : ButterflyAngles (K+1)) (i j p a c : ButterflyMode (K+1))
    (hij : i≠j) (ha : topBit a=topBit p) (hc : topBit c=topBit p) :
    frozenWedge (routedAngles angles i j p) i j (a,c) = 0 := by
  have hz (b : ButterflyMode (K+1)) (hb : topBit b=topBit p) : routedRow angles i j p j b=0 := by
    apply Complex.normSq_eq_zero.mp
    rw [routedRow_norm_j _ _ _ _ _ hij,ite_eq_right (by rw [hb]; exact topBit_ne_complement p)]
  change twoMinor (routedRow angles i j p) i j a c = 0
  rw [twoMinor,hz a ha,hz c hc]
  ring

lemma routed_sharedCoeff_factor (angles : ButterflyAngles (K+1)) (i j p a : ButterflyMode (K+1))
    (hij : i≠j) (ha : topBit a=topBit p)
    (R : (ButterflyMode (K+1) × ButterflyMode (K+1)) →
      (ButterflyMode (K+1) × ButterflyMode (K+1)) → ℂ) :
    sharedCoeff p (wedgeTerm (frozenWedge (routedAngles angles i j p) i j) R) a =
      (routedRow angles i j p i p * star (routedRow angles i j p i a)) *
      (∑ c, if topBit c≠topBit p then
        R (p,c) (a,c) * (halfPathMass angles j c : ℂ) else 0) := by
  unfold sharedCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  unfold wedgeTerm
  by_cases hc : topBit c=topBit p
  · rw [routedWedge_same_half _ _ _ _ _ _ hij rfl hc]
    simp [hc]
  · rw [routedWedge_cross _ _ _ _ _ _ hij ha hc,
      routedWedge_cross _ _ _ _ _ _ hij rfl hc]
    rw [ite_eq_left hc]
    have hn : routedRow angles i j p j c * star (routedRow angles i j p j c) =
      (halfPathMass angles j c : ℂ) := by
      rw [Complex.star_def,Complex.mul_conj,routedRow_norm_j _ _ _ _ _ hij,
        ite_eq_left ((topBit_eq_complement c p).mp hc)]
    rw [star_mul]
    calc
      _ = (routedRow angles i j p i p*star (routedRow angles i j p i a)) *
          (R (p,c) (a,c) * (routedRow angles i j p j c * star (routedRow angles i j p j c))) := by ring
      _ = _ := by rw [hn]

theorem routed_sharedCoeff_normSq (angles : ButterflyAngles (K+1)) (i j p a : ButterflyMode (K+1))
    (hij : i≠j) (ha : topBit a=topBit p)
    (R : (ButterflyMode (K+1) × ButterflyMode (K+1)) →
      (ButterflyMode (K+1) × ButterflyMode (K+1)) → ℂ) :
    Complex.normSq (sharedCoeff p (wedgeTerm (frozenWedge (routedAngles angles i j p) i j) R) a) =
      (halfPathMass angles i p*halfPathMass angles i a) *
      Complex.normSq (∑ c, if topBit c≠topBit p then
        R (p,c) (a,c) * (halfPathMass angles j c : ℂ) else 0) := by
  rw [routed_sharedCoeff_factor angles i j p a hij ha]
  simp only [Complex.normSq_mul,Complex.star_def,Complex.normSq_conj,
    routedRow_norm_i,ite_true,ha]

end ButterflyVariance
