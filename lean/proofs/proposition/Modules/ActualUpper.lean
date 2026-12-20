import ActualPointBounds

open MeasureTheory Matrix Finset
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

variable {d : ℕ} [LinearOrder (FullMode d)]

theorem frozen_upper_bound {B : ℕ} (hB : 0<B) (fit : 4*B≤2^(2+(d+1)))
    (data : FullMode d→ℝ) (i j p : FullMode d) (hij : i≠j) :
    butterflyFrontVariance fit data i j p ≤ 408*(2*(B:ℝ))^3/((2:ℝ)^(2+(d+1)))^5 := by
  let μ := butterflyInitialization (2+(d+1))
  let M : FullAngles d→ℝ := fun ω => circuitMass i j ω p
  let W : FullAngles d→ℝ := fun ω => M ω * ∑ a, relativeWeight B p a*circuitMass i j ω a
  let A := varianceTerm i j p (relativeComponent spreadConnected B p)
  let D := varianceTerm i j p (relativeComponent spreadForward B p)
  let F := varianceTerm i j p (relativeComponent spreadBackward B p)
  let c := constCoefficient B d
  let w := weightedCoefficient B d
  let n := (2:ℝ)^(2+(d+1))
  have hAI : Integrable A μ := continuous_integrable_angleProduct (varianceTerm_continuous _ _ _ _)
  have hDI : Integrable D μ := continuous_integrable_angleProduct (varianceTerm_continuous _ _ _ _)
  have hFI : Integrable F μ := continuous_integrable_angleProduct (varianceTerm_continuous _ _ _ _)
  have hMI : Integrable M μ := continuous_integrable_angleProduct (circuitMass_continuous i j p)
  have hWI : Integrable W μ := by
    apply continuous_integrable_angleProduct
    apply (circuitMass_continuous i j p).mul
    apply continuous_finsetSum
    intro a ha
    exact continuous_const.mul (circuitMass_continuous i j a)
  have hVA := integral_mono hAI (hMI.const_mul (3*c)) fun ω => connectedTerm_le B i j p hij ω
  have hVD := integral_mono hDI (hWI.const_mul (2*w)) fun ω => by
    have h := forwardTerm_le B i j p hij ω
    convert h using 1
    unfold W M w
    ring
  have hVF := integral_mono hFI (hWI.const_mul (3*w)) fun ω => by
    have h := backwardTerm_le B i j p hij ω
    convert h using 1
    unfold W M w
    ring
  rw [integral_const_mul] at hVA hVD hVF
  have hVM := circuitMass_integral i j p
  have hMW : (∫ ω,M ω ∂μ)≤2/n := by
    change (∫ ω,circuitMass i j ω p ∂μ)≤_
    rw [hVM]
    unfold n
    rw [_root_.one_div_pow]
    ring_nf
    exact le_rfl
  have hWW : (∫ ω,W ω ∂μ)≤2*(B:ℝ)/n := relativeWeight_integrated_bound d B i j p hij
  have hG := integral_mono
    (continuous_integrable_angleProduct (frozenGroupedSquare_continuous fit i j p))
    (((hAI.add hDI).add hFI).const_mul 6)
    (fun ω => groupedSquare_three_le fit i j p ω)
  change (∫ ω,frozenGroupedSquare fit ω i j p ∂μ) ≤
    ∫ ω,6*(A ω+D ω+F ω) ∂μ at hG
  rw [integral_const_mul] at hG
  change _ ≤ 6 * ∫ a, (A+D) a + F a ∂μ at hG
  rw [integral_add (hAI.add hDI) hFI] at hG
  change _ ≤ 6*((∫ a,A a+D a ∂μ)+(∫ a,F a ∂μ)) at hG
  rw [integral_add hAI hDI] at hG
  have hvar := frozen_variance_integral fit data i j p hij
  change butterflyFrontVariance fit data i j p = (∫ ω,frozenGroupedSquare fit ω i j p ∂μ) at hvar
  rw [← hvar] at hG
  have hnum := numerical_upper_from_masses (B:ℝ) n (∫ ω,M ω ∂μ) (∫ ω,W ω ∂μ)
      (butterflyFrontVariance fit data i j p) (∫ ω,A ω ∂μ) (∫ ω,D ω ∂μ) (∫ ω,F ω ∂μ)
      (by exact_mod_cast hB) (by unfold n; positivity) hMW hWW hVA hVD hVF hG
  exact hnum


end ButterflyWalsh
