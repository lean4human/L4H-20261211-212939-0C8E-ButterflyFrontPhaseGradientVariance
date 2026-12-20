import ActualWedge
import FrozenVarianceIntegral

open MeasureTheory Matrix Finset
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

variable {K : ℕ}

theorem circuitMass_setFront (i j a : ButterflyMode (K+1)) (ω : ButterflyAngles (K+1))
    (θ : ButterflyMode (K+1) → ℝ) :
    circuitMass i j (setFrontPhase ω θ) a = circuitMass i j ω a := by
  have hc (r : ButterflyMode (K+1)) :
      Complex.normSq (butterflyCircuit (setFrontPhase ω θ) r a) =
        Complex.normSq (butterflyCircuit ω r a) := by
    rw [circuit_probability_product,circuit_probability_product]
    apply Finset.prod_congr rfl
    intro s hs
    unfold pathProbability pathGate
    have h : setFrontPhase ω θ (Sum.inl ⟨s,fun b => pathMode r a s.val b.val⟩) =
        ω (Sum.inl ⟨s,fun b => pathMode r a s.val b.val⟩) := by
      simp [setFrontPhase]
    rw [h]
  unfold circuitMass
  rw [hc,hc]

noncomputable def baseWedge (i j : ButterflyMode (K+1)) (ω : ButterflyAngles (K+1))
    (a b : ButterflyMode (K+1)) : ℂ :=
  circuitWedge i j (setFrontPhase ω 0) a b

theorem baseWedge_eq (i j a b : ButterflyMode (K+1)) (ω : ButterflyAngles (K+1)) :
    baseWedge i j ω a b = frozenWedge ω i j (a,b) := by
  unfold baseWedge frozenWedge circuitWedge twoMinor
  ring

theorem baseWedge_mass (i j : ButterflyMode (K+1)) (hij : i≠j) (ω : ButterflyAngles (K+1))
    (a : ButterflyMode (K+1)) : ∑ b, Complex.normSq (baseWedge i j ω a b) =
      circuitMass i j ω a := by
  unfold baseWedge
  rw [circuitWedge_mass i j hij, circuitMass_setFront]

theorem baseWedge_symm (i j : ButterflyMode (K+1)) (ω : ButterflyAngles (K+1))
    (a b : ButterflyMode (K+1)) :
    Complex.normSq (baseWedge i j ω a b) = Complex.normSq (baseWedge i j ω b a) :=
  circuitWedge_symm i j _ a b

theorem baseWedge_bound (i j : ButterflyMode (K+1)) (ω : ButterflyAngles (K+1))
    (a b : ButterflyMode (K+1)) :
    Complex.normSq (baseWedge i j ω a b) ≤ circuitMass i j ω a * circuitMass i j ω b := by
  unfold baseWedge
  have h := circuitWedge_bound i j (setFrontPhase ω 0) a b
  simpa only [circuitMass_setFront] using h

theorem baseWedge_total [LinearOrder (ButterflyMode (K+1))] (i j : ButterflyMode (K+1))
    (hij : i≠j) (ω : ButterflyAngles (K+1)) : wedgeMassTotal (baseWedge i j ω) = 1 :=
  circuitWedge_total i j hij _

theorem baseWedge_continuous (i j a b : ButterflyMode (K+1)) :
    Continuous (fun ω : ButterflyAngles (K+1) => baseWedge i j ω a b) :=
  (circuitWedge_continuous i j a b).comp (setFrontPhase_continuous 0)

end ButterflyWalsh
