import ActualVarianceTerms

open MeasureTheory Matrix Finset
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

variable {d : ℕ} [LinearOrder (FullMode d)]

noncomputable def constCoefficient (B d : ℕ) : ℝ := 64*(B:ℝ)^2/((2:ℝ)^(2+(d+1)))^4
noncomputable def weightedCoefficient (B d : ℕ) : ℝ := 16*(B:ℝ)^2/((2:ℝ)^(2+(d+1)))^4

theorem connectedTerm_le (B : ℕ) (i j p : FullMode d) (hij : i≠j) (ω : FullAngles d) :
    varianceTerm i j p (relativeComponent spreadConnected B p) ω ≤
      3*constCoefficient B d*circuitMass i j ω p := by
  let f := relativeComponent spreadConnected B p
  let c := constCoefficient B d
  let Z := baseWedge i j ω
  let M := circuitMass i j ω
  have hc : 0≤c := by unfold c constCoefficient; positivity
  have hb : ∀ r a b, Complex.normSq (f r a b)≤c :=
    relativeComponent_connected_bound B p
  have hr := baseWedge_mass i j hij ω
  have hD := disjoint_const_le Z M p c (hr p) (baseWedge_total i j hij ω)
    hc (maskedDisjoint f p) (maskedDisjoint_const f p c hc hb)
  have hS := sharedSum_const_le Z M c p hr (circuitMass_total i j ω)
    (maskedShared f p) (maskedShared_const f p c hc hb) hc
  change varianceDisjoint (baseWedge i j) (maskedDisjoint f p) p ω ≤ c*M p at hD
  change varianceShared (baseWedge i j) (maskedShared f p) p ω ≤ 2*c*M p at hS
  change _ ≤ 3*c*M p
  unfold varianceTerm
  linarith only [hD,hS]

theorem forwardTerm_le (B : ℕ) (i j p : FullMode d) (hij : i≠j) (ω : FullAngles d) :
    varianceTerm i j p (relativeComponent spreadForward B p) ω ≤
      2*weightedCoefficient B d*circuitMass i j ω p *
        ∑ a, relativeWeight B p a*circuitMass i j ω a := by
  let f := relativeComponent spreadForward B p
  let c := weightedCoefficient B d
  let Z := baseWedge i j ω
  let M := circuitMass i j ω
  let w := relativeWeight B p
  have hc : 0≤c := by unfold c weightedCoefficient; positivity
  have hw : ∀ a, 0≤w a := relativeWeight_nonneg B p
  have hb : ∀ r a b, a≠p → Complex.normSq (f r a b)≤c*w a :=
    relativeComponent_forward_bound B p
  have hr := baseWedge_mass i j hij ω
  have hD := disjoint_weighted_first_le Z M w p c hr hc hw (maskedDisjoint f p)
    (maskedDisjoint_first f p w c hc hw hb)
  have hS := sharedSum_first_le Z M c p hr w hw (maskedShared f p)
    (maskedShared_first f p w c hc hw hb) hc
  change varianceDisjoint (baseWedge i j) (maskedDisjoint f p) p ω ≤ c*M p*∑ a,w a*M a at hD
  change varianceShared (baseWedge i j) (maskedShared f p) p ω ≤ c*M p*∑ a,w a*M a at hS
  change _ ≤ 2*c*M p*∑ a,w a*M a
  unfold varianceTerm
  linarith only [hD,hS]

theorem backwardTerm_le (B : ℕ) (i j p : FullMode d) (hij : i≠j) (ω : FullAngles d) :
    varianceTerm i j p (relativeComponent spreadBackward B p) ω ≤
      3*weightedCoefficient B d*circuitMass i j ω p *
        ∑ a, relativeWeight B p a*circuitMass i j ω a := by
  let f := relativeComponent spreadBackward B p
  let c := weightedCoefficient B d
  let Z := baseWedge i j ω
  let M := circuitMass i j ω
  let w := relativeWeight B p
  have hc : 0≤c := by unfold c weightedCoefficient; positivity
  have hw : ∀ a, 0≤w a := relativeWeight_nonneg B p
  have hb : ∀ r a b, b≠p → Complex.normSq (f r a b)≤c*w b :=
    relativeComponent_backward_bound B p
  have hr := baseWedge_mass i j hij ω
  have hD := disjoint_weighted_second_le Z M w p c hr (baseWedge_symm i j ω) hc hw
    (maskedDisjoint f p) (maskedDisjoint_second f p w c hc hw hb)
  have hS := sharedSum_second_le Z M c p hr (baseWedge_bound i j ω) (circuitMass_total i j ω)
    w hw (maskedShared f p) (maskedShared_second f p w c hc hw hb) hc
  change varianceDisjoint (baseWedge i j) (maskedDisjoint f p) p ω ≤ c*M p*∑ a,w a*M a at hD
  change varianceShared (baseWedge i j) (maskedShared f p) p ω ≤ 2*c*M p*∑ a,w a*M a at hS
  change _ ≤ 3*c*M p*∑ a,w a*M a
  unfold varianceTerm
  linarith only [hD,hS]

end ButterflyWalsh
