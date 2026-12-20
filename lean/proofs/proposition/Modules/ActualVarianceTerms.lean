import VarianceDecomposition

open MeasureTheory Matrix Finset
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

variable {d : ℕ}

abbrev FullMode (d : ℕ) := ButterflyMode (2+(d+1))
abbrev FullAngles (d : ℕ) := ButterflyAngles (2+(d+1))

variable [LinearOrder (FullMode d)]

noncomputable def varianceTerm (i j p : FullMode d) (f : FullMode d→FullMode d→FullMode d→ℂ)
    (ω : FullAngles d) : ℝ :=
  varianceDisjoint (baseWedge i j) (maskedDisjoint f p) p ω +
    varianceShared (baseWedge i j) (maskedShared f p) p ω

theorem varianceTerm_continuous (i j p : FullMode d)
    (f : FullMode d→FullMode d→FullMode d→ℂ) :
    Continuous (varianceTerm i j p f) := by
  unfold varianceTerm varianceDisjoint varianceShared
  apply Continuous.add
  · apply continuous_finsetSum
    intro r hr
    apply continuous_finsetSum
    intro a ha
    apply continuous_finsetSum
    intro b hb
    split
    · exact ((Complex.continuous_normSq.comp (baseWedge_continuous i j p r)).mul
        (Complex.continuous_normSq.comp (baseWedge_continuous i j a b))).mul continuous_const
    · exact continuous_const
  · apply continuous_finsetSum
    intro a ha
    apply Complex.continuous_normSq.comp
    apply continuous_finsetSum
    intro b hb
    exact (continuous_const.mul (baseWedge_continuous i j p b)).mul
      (baseWedge_continuous i j a b).star

omit [LinearOrder (FullMode d)] in
theorem fullKernel_eq {B : ℕ} (fit : 4*B≤2^(2+(d+1))) (p c a b : FullMode d) :
    blockKernel fit (butterflyHadamard (2+(d+1))) (p,c) (a,b) =
      relativeComponent spreadConnected B p c a b +
      relativeComponent spreadForward B p c a b +
      relativeComponent spreadBackward B p c a b := by
  have h := blockKernel_hadamard fit (splitMode p) (splitMode c) (splitMode a) (splitMode b)
  simp only [join_splitMode] at h
  exact h.trans (relativeComponents_sum B p c a b)

theorem groupedSquare_three_le {B : ℕ} (fit : 4*B≤2^(2+(d+1)))
    (i j p : FullMode d) (ω : FullAngles d) :
    frozenGroupedSquare fit ω i j p ≤ 6*
      (varianceTerm i j p (relativeComponent spreadConnected B p) ω +
       varianceTerm i j p (relativeComponent spreadForward B p) ω +
       varianceTerm i j p (relativeComponent spreadBackward B p) ω) := by
  let z := baseWedge i j ω
  let f := relativeComponent spreadConnected B p
  let g := relativeComponent spreadForward B p
  let h := relativeComponent spreadBackward B p
  let R := fun c a b => f c a b+g c a b+h c a b
  have hW : frozenWedge ω i j = fun q => z q.1 q.2 := by
    funext q
    exact (baseWedge_eq i j q.1 q.2 ω).symm
  have hF (c : FullMode d) (q : FullMode d × FullMode d) :
      wedgeTerm (frozenWedge ω i j) (blockKernel fit (butterflyHadamard (2+(d+1)))) (p,c) q =
        z p c * R c q.1 q.2 * star (z q.1 q.2) := by
    rcases q with ⟨a,b⟩
    simp only [wedgeTerm,hW]
    rw [fullKernel_eq fit p c a b]
  have hD : disjointSquare p (wedgeTerm (frozenWedge ω i j)
      (blockKernel fit (butterflyHadamard (2+(d+1))))) =
      varianceDisjoint (baseWedge i j) (maskedDisjoint R p) p ω := by
    have he := disjointSquare_masked p z R
    change _ = varianceDisjoint (baseWedge i j) (maskedDisjoint R p) p ω at he
    rw [← he]
    unfold disjointSquare
    simp_rw [hF]
  have hS : sharedSquare p (wedgeTerm (frozenWedge ω i j)
      (blockKernel fit (butterflyHadamard (2+(d+1))))) =
      varianceShared (baseWedge i j) (maskedShared R p) p ω := by
    have hz : z p p=0 := circuitWedge_diag i j _ p
    have he := sharedSquare_masked p z R hz
    change _ = varianceShared (baseWedge i j) (maskedShared R p) p ω at he
    rw [← he]
    unfold sharedSquare sharedCoeff
    simp_rw [hF]
  change groupedSquare p (frozenWedge ω i j) (blockKernel fit (butterflyHadamard (2+(d+1)))) ≤ _
  rw [groupedSquare_eq_mask,hD,hS]
  have hd := disjoint_three_le p z f g h
  have hs := shared_three_le p z f g h
  change varianceDisjoint (baseWedge i j) (maskedDisjoint R p) p ω ≤
    3*(varianceDisjoint (baseWedge i j) (maskedDisjoint f p) p ω+
      varianceDisjoint (baseWedge i j) (maskedDisjoint g p) p ω+
      varianceDisjoint (baseWedge i j) (maskedDisjoint h p) p ω) at hd
  change varianceShared (baseWedge i j) (maskedShared R p) p ω ≤
    3*(varianceShared (baseWedge i j) (maskedShared f p) p ω+
      varianceShared (baseWedge i j) (maskedShared g p) p ω+
      varianceShared (baseWedge i j) (maskedShared h p) p ω) at hs
  change _ ≤ 6*(varianceTerm i j p f ω+varianceTerm i j p g ω+varianceTerm i j p h ω)
  unfold varianceTerm
  linarith only [hd,hs]

end ButterflyWalsh
