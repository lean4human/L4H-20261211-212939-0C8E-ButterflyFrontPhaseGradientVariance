import ShiftedPhaseIntegral
open MeasureTheory Matrix Function Finset
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

variable {K blocks : ℕ}

def frozenWedge (angles : ButterflyAngles (K+1)) (i j : ButterflyMode (K+1)) :
    ButterflyMode (K+1) × ButterflyMode (K+1) → ℂ :=
  fun a => twoMinor (butterflyCircuit (setFrontPhase angles 0)) i j a.1 a.2

lemma frozenWedge_alternating (angles : ButterflyAngles (K+1)) (i j : ButterflyMode (K+1)) :
    alternatingPair (frozenWedge angles i j) := fun a b => twoMinor_swap_right _ _ _ a b

lemma frozen_phase_gradient_abbrev [LinearOrder (ButterflyMode (K+1))]
    (fit : 4*blocks ≤ 2^(K+1)) (angles : ButterflyAngles (K+1))
    (data θ : ButterflyMode (K+1) → ℝ) (i j p : ButterflyMode (K+1)) (hij : i≠j) :
    butterflyFrontGradient fit (setFrontPhase angles θ) data i j p =
      deriv (fun t => (pairContract (phaseWedge p (allPhaseWedge (frozenWedge angles i j) (θ+data)) t)
        (blockKernel fit (butterflyHadamard (K+1)))).re) 0 :=
  frozen_phase_gradient fit angles data θ i j p hij

def groupedSquare {ι : Type*} [Fintype ι] [LinearOrder ι] (p : ι)
    (z : ι × ι → ℂ) (r : ι × ι → ι × ι → ℂ) : ℝ :=
  2 * ∑ v, Complex.normSq (groupedCoeff p (wedgeTerm z r) v)

def frozenGroupedSquare [LinearOrder (ButterflyMode (K+1))]
    (fit : 4*blocks ≤ 2^(K+1)) (angles : ButterflyAngles (K+1))
    (i j p : ButterflyMode (K+1)) : ℝ :=
    groupedSquare p (frozenWedge angles i j) (blockKernel fit (butterflyHadamard (K+1)))

lemma conditional_square_aux {ι : Type*} [Fintype ι] [LinearOrder ι]
    (p : ι) (z : ι × ι → ℂ) (r : ι × ι → ι × ι → ℂ) (data : ι → ℝ)
    (hz : alternatingPair z) (hr : alternatingKernel r)
    (g : (ι → ℝ) → ℝ)
    (hg : ∀ θ, g θ =
      deriv (fun t => (pairContract (phaseWedge p (allPhaseWedge z (θ+data)) t) r).re) 0) :
    (∫ θ, (g θ)^2 ∂angleProduct ι) =
      groupedSquare p z r := by
  simp_rw [hg]
  exact shifted_phase_gradient_integral p hz hr data

theorem frozen_conditional_square [LinearOrder (ButterflyMode (K+1))]
    (fit : 4*blocks ≤ 2^(K+1)) (angles : ButterflyAngles (K+1))
    (data : ButterflyMode (K+1) → ℝ) (i j p : ButterflyMode (K+1)) (hij : i≠j) :
    (∫ θ, (butterflyFrontGradient fit (setFrontPhase angles θ) data i j p)^2
      ∂angleProduct (ButterflyMode (K+1))) = frozenGroupedSquare fit angles i j p := by
  unfold frozenGroupedSquare
  let z := frozenWedge angles i j
  let r := blockKernel fit (butterflyHadamard (K+1))
  let g := fun θ => butterflyFrontGradient fit (setFrontPhase angles θ) data i j p
  have hz : alternatingPair z := frozenWedge_alternating angles i j
  have hr : alternatingKernel r := blockKernel_alternating fit _
  have hg (θ : ButterflyMode (K+1) → ℝ) : g θ =
      deriv (fun t => (pairContract (phaseWedge p (allPhaseWedge z (θ+data)) t) r).re) 0 :=
    frozen_phase_gradient_abbrev fit angles data θ i j p hij
  change (∫ θ, (g θ)^2 ∂angleProduct (ButterflyMode (K+1))) =
    groupedSquare p z r
  refine @conditional_square_aux (ButterflyMode (K+1)) inferInstance inferInstance p z r data hz hr g ?_
  exact hg

end ButterflyVariance
