import KernelSymmetry
import AllPhaseWedge

open Matrix Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace ButterflyVariance
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def wedgeTerm (z : ι × ι → ℂ) (R : ι × ι → ι × ι → ℂ) :
    ι × ι → ι × ι → ℂ := fun a b => z a * R a b * star (z b)

omit [Fintype ι] [LinearOrder ι] in
lemma allPhase_alternating {z : ι × ι → ℂ} (hz : alternatingPair z) (θ : ι → ℝ) :
    alternatingPair (allPhaseWedge z θ) := by
  intro a b
  unfold allPhaseWedge
  rw [hz a b]
  ring

omit [Fintype ι] [LinearOrder ι] in
lemma wedgeTerm_diag {z : ι × ι → ℂ} (hz : alternatingPair z)
    (R : ι × ι → ι × ι → ℂ) (a : ι) (q : ι × ι) :
    wedgeTerm z R (a,a) q = 0 := by
  simp [wedgeTerm,alternatingPair_diag hz]

omit [Fintype ι] [LinearOrder ι] in
lemma wedgeTerm_diag' {z : ι × ι → ℂ} (hz : alternatingPair z)
    (R : ι × ι → ι × ι → ℂ) (q : ι × ι) (a : ι) :
    wedgeTerm z R q (a,a) = 0 := by
  simp [wedgeTerm,alternatingPair_diag hz]

omit [Fintype ι] [LinearOrder ι] in
lemma wedgeTerm_swap {z : ι × ι → ℂ} {R : ι × ι → ι × ι → ℂ}
    (hz : alternatingPair z) (hR : alternatingKernel R) (a b : ι) (q : ι × ι) :
    wedgeTerm z R (a,b) q = wedgeTerm z R (b,a) q := by
  unfold wedgeTerm
  rw [hz a b,hR.1 a b]
  ring

omit [Fintype ι] [LinearOrder ι] in
lemma wedgeTerm_swap' {z : ι × ι → ℂ} {R : ι × ι → ι × ι → ℂ}
    (hz : alternatingPair z) (hR : alternatingKernel R) (a b : ι) (q : ι × ι) :
    wedgeTerm z R q (a,b) = wedgeTerm z R q (b,a) := by
  unfold wedgeTerm
  rw [hz a b,hR.2.1 a b,star_neg]
  ring

omit [Fintype ι] [LinearOrder ι] in
lemma wedgeTerm_hermitian (z : ι × ι → ℂ) {R : ι × ι → ι × ι → ℂ}
    (hR : alternatingKernel R) (a b : ι × ι) :
    wedgeTerm z R a b = star (wedgeTerm z R b a) := by
  unfold wedgeTerm
  rw [star_mul,star_mul,star_star,← hR.2.2 a b]
  ring

theorem phase_gradient (p : ι) {z : ι × ι → ℂ} {R : ι × ι → ι × ι → ℂ}
    (hz : alternatingPair z) (hR : alternatingKernel R) (θ : ι → ℝ) :
    HasDerivAt (fun t => (pairContract (phaseWedge p (allPhaseWedge z θ) t) R).re)
      (2*(crossSum p (fun q r => wedgeTerm z R q r *
        torusChar (phasePairFreq q.1 q.2 r.1 r.2) (-θ))).im) 0 := by
  let Z := allPhaseWedge z θ
  have hZ := allPhase_alternating hz θ
  have h := phaseContract_weighted_deriv p Z R
  have he := cross_weight_sum p (wedgeTerm Z R)
    (fun a q => wedgeTerm_diag hZ R a q) (fun q a => wedgeTerm_diag' hZ R q a)
    (wedgeTerm_swap hZ hR) (wedgeTerm_swap' hZ hR) (wedgeTerm_hermitian Z hR)
  change HasDerivAt _ ((∑ a, ∑ b, ((pairCharge p a-pairCharge p b : ℤ):ℝ)*
    (wedgeTerm Z R a b).im)/4) 0 at h
  rw [he] at h
  have hterm (q r : ι × ι) : wedgeTerm Z R q r = wedgeTerm z R q r *
    torusChar (phasePairFreq q.1 q.2 r.1 r.2) (-θ) :=
    allPhase_term z R θ q r
  have hfun : wedgeTerm Z R = fun q r => wedgeTerm z R q r *
      torusChar (phasePairFreq q.1 q.2 r.1 r.2) (-θ) := funext fun q => funext fun r => hterm q r
  rw [hfun] at h
  exact h

theorem phase_gradient_square_integral (p : ι) {z : ι × ι → ℂ} {R : ι × ι → ι × ι → ℂ}
    (hz : alternatingPair z) (hR : alternatingKernel R) :
    (∫ θ, (deriv (fun t => (pairContract (phaseWedge p (allPhaseWedge z θ) t) R).re) 0)^2
      ∂angleProduct ι) = 2*∑ v, Complex.normSq (groupedCoeff p (wedgeTerm z R) v) := by
  simp_rw [(phase_gradient p hz hR _).deriv]
  exact allPhase_cross_integral p _ (wedgeTerm_diag hz R p)
    (wedgeTerm_diag' hz R) (wedgeTerm_swap' hz hR)

end ButterflyVariance
