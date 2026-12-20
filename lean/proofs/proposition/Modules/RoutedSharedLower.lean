import RoutedShared
import WeightedJensen

open MeasureTheory Matrix Finset Function
open scoped BigOperators
noncomputable section
namespace ButterflyVariance
variable {K : ℕ}

def halfWeightedCoeff (j p : ButterflyMode (K+2))
    (c : ButterflyMode (K+2) → ℝ) (angles : ButterflyAngles (K+2)) : ℝ :=
  ∑ a, if topBit a≠topBit p then c a * halfPathMass angles j a else 0

lemma halfWeightedCoeff_continuous (j p : ButterflyMode (K+2))
    (c : ButterflyMode (K+2) → ℝ) : Continuous (halfWeightedCoeff j p c) := by
  unfold halfWeightedCoeff
  apply continuous_finsetSum
  intro a _
  split
  · exact continuous_const.mul (halfPathMass_continuous j a)
  · exact continuous_const

lemma halfWeightedCoeff_joint_integral (i j p a : ButterflyMode (K+2))
    (hhalf : topBit a=topBit p) (hdef : a (Fin.last K).castSucc ≠ p (Fin.last K).castSucc)
    (c : ButterflyMode (K+2) → ℝ) :
    (∫ angles, (halfPathMass angles i p * halfPathMass angles i a)*halfWeightedCoeff j p c angles
      ∂butterflyInitialization (K+2)) =
      ((1/4:ℝ)^K/8) * ((1/2:ℝ)^(K+1) *
        ∑ b, if topBit b≠topBit p then c b else 0) := by
  unfold halfWeightedCoeff
  let X (angles : ButterflyAngles (K+2)) := halfPathMass angles i p*halfPathMass angles i a
  have hX : Continuous X := (halfPathMass_continuous _ _).mul (halfPathMass_continuous _ _)
  have h (angles : ButterflyAngles (K+2)) :
      X angles * (∑ b, if topBit b≠topBit p then c b*halfPathMass angles j b else 0) =
      ∑ b, if topBit b≠topBit p then c b*(X angles*halfPathMass angles j b) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    split <;> ring
  change (∫ angles, X angles * (∑ b, if topBit b≠topBit p then _ else 0)
      ∂angleProduct _) = _
  simp_rw [h]
  rw [integral_finsetSum]
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : topBit b≠topBit p
    · simp only [ite_eq_left hb]
      rw [integral_const_mul]
      have he := halfTripleMoment_highest i j p a b hhalf hdef hb
      change (∫ angles, X angles*halfPathMass angles j b ∂angleProduct _) = _ at he
      rw [he]; ring
    · simp [hb]
  · intro b _
    apply continuous_integrable_angleProduct
    split
    · exact continuous_const.mul (hX.mul (halfPathMass_continuous _ _))
    · exact continuous_const

theorem routed_shared_integral_lower (i j p a : ButterflyMode (K+2))
    (hij : i≠j) (hhalf : topBit a=topBit p)
    (hdef : a (Fin.last K).castSucc ≠ p (Fin.last K).castSucc)
    (R : (ButterflyMode (K+2) × ButterflyMode (K+2)) →
      (ButterflyMode (K+2) × ButterflyMode (K+2)) → ℂ)
    (c : ButterflyMode (K+2) → ℝ)
    (hc : ∀ b, topBit b≠topBit p → R (p,b) (a,b) = (c b:ℂ)) :
    ((1/4:ℝ)^K/8) * (((1/2:ℝ)^(K+1)) *
      ∑ b, if topBit b≠topBit p then c b else 0)^2 ≤
    ∫ angles, Complex.normSq (sharedCoeff p
      (wedgeTerm (frozenWedge (routedAngles angles i j p) i j) R) a)
      ∂butterflyInitialization (K+2) := by
  let X (angles : ButterflyAngles (K+2)) := halfPathMass angles i p * halfPathMass angles i a
  let Z := halfWeightedCoeff j p c
  let m := (1/4:ℝ)^K/8
  let s := (1/2:ℝ)^(K+1) * ∑ b, if topBit b≠topBit p then c b else 0
  have hX : Continuous X := (halfPathMass_continuous i p).mul (halfPathMass_continuous i a)
  have hZ : Continuous Z := halfWeightedCoeff_continuous _ _ _
  have hm : 0 < m := by unfold m; positivity
  have hXM : (∫ angles, X angles ∂butterflyInitialization (K+2)) = m :=
    halfJointMoment_highest i p a hhalf hdef
  have hXZM : (∫ angles, X angles*Z angles ∂butterflyInitialization (K+2)) = m*s :=
    halfWeightedCoeff_joint_integral i j p a hhalf hdef c
  have hJ := ButterflyWalsh.weighted_jensen (butterflyInitialization (K+2)) X Z
    (fun x => mul_nonneg (halfPathMass_nonnegative _ _ _) (halfPathMass_nonnegative _ _ _))
    (continuous_integrable_angleProduct hX) (continuous_integrable_angleProduct (hX.mul hZ))
    (continuous_integrable_angleProduct (hX.mul (hZ.pow 2))) (hXM ▸ hm)
  rw [hXM,hXZM] at hJ
  have he : (m*s)^2/m = m*s^2 := by field_simp
  rw [he] at hJ
  have hg (angles : ButterflyAngles (K+2)) :
      Complex.normSq (sharedCoeff p (wedgeTerm
        (frozenWedge (routedAngles angles i j p) i j) R) a) = X angles*(Z angles)^2 := by
    rw [routed_sharedCoeff_normSq angles i j p a hij hhalf]
    have hs : (∑ b, if topBit b≠topBit p then R (p,b) (a,b)*(halfPathMass angles j b:ℂ) else 0) =
      (Z angles:ℂ) := by
      unfold Z halfWeightedCoeff
      push_cast
      apply Finset.sum_congr rfl
      intro b _
      split
      · rename_i hb
        rw [hc b hb]
        simp
      · simp
    rw [hs,Complex.normSq_ofReal]
    simp only [X,pow_two]
  simp_rw [hg]
  exact hJ

end ButterflyVariance
