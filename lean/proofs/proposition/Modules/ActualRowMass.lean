import ShellSum
import ProductInterpolation
import SmoothCircuit

open MeasureTheory Matrix Finset
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

variable {K : ℕ}

noncomputable def circuitMass (i j : ButterflyMode K) (angles : ButterflyAngles K)
    (a : ButterflyMode K) : ℝ :=
  Complex.normSq (butterflyCircuit angles i a)+Complex.normSq (butterflyCircuit angles j a)

theorem circuitMass_integral (i j p : ButterflyMode K) :
    (∫ angles, circuitMass i j angles p ∂butterflyInitialization K) =
      2*(1/2:ℝ)^K := by
  have hcont (a b : ButterflyMode K) :
      Continuous (fun angles : ButterflyAngles K => Complex.normSq (butterflyCircuit angles a b)) := by
    apply Continuous.comp Complex.continuous_normSq
    exact (circuit_smooth contDiff_id a b).continuous
  unfold circuitMass
  change (∫ angles, Complex.normSq (butterflyCircuit angles i p) + Complex.normSq (butterflyCircuit angles j p) ∂angleProduct (ButterflyAngleIndex K)) = _
  rw [integral_add (continuous_integrable_angleProduct (hcont i p))
        (continuous_integrable_angleProduct (hcont j p)),
      show (∫ angles, Complex.normSq (butterflyCircuit angles i p) ∂angleProduct (ButterflyAngleIndex K)) = _ from path_single_moment i p,
      show (∫ angles, Complex.normSq (butterflyCircuit angles j p) ∂angleProduct (ButterflyAngleIndex K)) = _ from path_single_moment j p]
  ring

theorem circuitMass_total (i j : ButterflyMode K) (angles : ButterflyAngles K) :
    ∑ a, circuitMass i j angles a = 2 := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (circuit_unitary angles)
  change butterflyCircuit angles * (butterflyCircuit angles)ᴴ = 1 at hu
  have hr (r : ButterflyMode K) : ∑ a, Complex.normSq (butterflyCircuit angles r a) = 1 := by
    have h := congrFun (congrFun hu r) r
    change (∑ a, butterflyCircuit angles r a * star (butterflyCircuit angles r a)) = _ at h
    simp only [Matrix.one_apply_eq,Complex.star_def] at h
    simp_rw [Complex.mul_conj,← Complex.ofReal_sum] at h
    exact_mod_cast h
  simp_rw [circuitMass,Finset.sum_add_distrib,hr]
  norm_num

end ButterflyWalsh
