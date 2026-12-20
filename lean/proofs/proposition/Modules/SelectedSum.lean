import OppositeSupport
import RouteVariance

open MeasureTheory Finset Matrix
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

variable {e r B : ℕ}
abbrev LowerAngles (e : ℕ) := ButterflyAngles (2+(e+2))

variable [LinearOrder (LowerMode e)]

noncomputable def sharedAt (fit : 4*B≤2^(2+(e+2))) (i j p a : LowerMode e)
    (ω : LowerAngles e) : ℝ :=
  Complex.normSq (sharedCoeff p (wedgeTerm (frozenWedge (routedAngles ω i j p) i j)
      (blockKernel fit (butterflyHadamard (2+(e+2))))) a)

omit [LinearOrder (LowerMode e)] in
theorem sharedAt_nonnegative (fit : 4*B≤2^(2+(e+2))) (i j p a : LowerMode e)
    (ω : LowerAngles e) : 0 ≤ sharedAt fit i j p a ω := Complex.normSq_nonneg _

omit [LinearOrder (LowerMode e)] in
theorem sharedAt_continuous (fit : 4*B≤2^(2+(e+2))) (i j p a : LowerMode e) :
    Continuous (sharedAt fit i j p a) := by
  unfold sharedAt sharedCoeff wedgeTerm
  apply Complex.continuous_normSq.comp
  apply continuous_finsetSum
  intro c hc
  have h (u v : LowerMode e) : Continuous (fun ω : LowerAngles e =>
      frozenWedge (routedAngles ω i j p) i j (u,v)) := by
    simp_rw [← baseWedge_eq]
    exact (baseWedge_continuous i j u v).comp (routedAngles_continuous i j p)
  exact ((h p c).mul continuous_const).mul (h a c).star

theorem selectedSum_le_grouped (hr : r≤e) (fit : 4*B≤2^(2+(e+2)))
    (i j p : LowerMode e) (ω : LowerAngles e) :
    2*(∑ u : Bits (e-r), sharedAt fit i j p (selectedMode hr p u) ω) ≤
      frozenGroupedSquare fit (routedAngles ω i j p) i j p := by
  let F := wedgeTerm (frozenWedge (routedAngles ω i j p) i j)
      (blockKernel fit (butterflyHadamard (2+(e+2))))
  have hD : 0 ≤ disjointSquare p F := by
    unfold disjointSquare
    apply Finset.sum_nonneg
    intro d hd
    apply Finset.sum_nonneg
    intro a ha
    apply Finset.sum_nonneg
    intro b hb
    split
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  have hs : (∑ u : Bits (e-r), sharedAt fit i j p (selectedMode hr p u) ω) ≤
      sharedSquare p F := by
    let G (a : LowerMode e) := if a≠p then Complex.normSq (sharedCoeff p F a) else 0
    have ht : (∑ a : LowerMode e, G a) = sharedSquare p F := by
      unfold sharedSquare
      apply Finset.sum_congr rfl
      intro a ha
      by_cases h : a=p <;> simp [G,h]
    refine le_trans ?_ (le_of_eq ht)
    calc
      _ = ∑ u : Bits (e-r), G (selectedMode hr p u) := by
        apply Finset.sum_congr rfl
        intro u hu
        unfold G
        rw [ite_eq_left (selectedMode_ne hr p u)]
        rfl
      _ = ∑ a ∈ univ.image (selectedMode hr p), G a := by
        rw [Finset.sum_image (fun _ _ _ _ h => selectedMode_injective hr p h)]
      _ ≤ ∑ a, G a := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro a ha ha'
        unfold G
        split
        · exact Complex.normSq_nonneg _
        · exact le_rfl
  change _ ≤ groupedSquare p (frozenWedge (routedAngles ω i j p) i j)
      (blockKernel fit (butterflyHadamard (2+(e+2))))
  rw [groupedSquare_eq_mask]
  change _ ≤ 2*(disjointSquare p F+sharedSquare p F)
  linarith only [hs,hD]

theorem selectedSum_integral_le (hr : r≤e) (fit : 4*B≤2^(2+(e+2)))
    (i j p : LowerMode e) :
    2*(∑ u : Bits (e-r), ∫ ω, sharedAt fit i j p (selectedMode hr p u) ω
      ∂butterflyInitialization (2+(e+2))) ≤
      ∫ ω, frozenGroupedSquare fit (routedAngles ω i j p) i j p
        ∂butterflyInitialization (2+(e+2)) := by
  have hI (u : Bits (e-r)) := continuous_integrable_angleProduct
    (sharedAt_continuous fit i j p (selectedMode hr p u))
  have hCont : Continuous (fun ω : LowerAngles e => ∑ u : Bits (e-r),
      sharedAt fit i j p (selectedMode hr p u) ω) := by
    exact continuous_finsetSum _ fun u _ => sharedAt_continuous fit i j p _
  have h := integral_mono
    ((continuous_integrable_angleProduct hCont).const_mul 2)
    (continuous_integrable_angleProduct ((frozenGroupedSquare_continuous fit i j p).comp
      (routedAngles_continuous i j p))) (selectedSum_le_grouped hr fit i j p)
  rw [integral_const_mul,integral_finsetSum _ (fun u _ => hI u)] at h
  exact h

end ButterflyWalsh
