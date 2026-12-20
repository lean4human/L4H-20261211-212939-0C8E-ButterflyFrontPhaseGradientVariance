import FrontPhaseFactor
import CircuitUnitaryFull

open Matrix Function Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace ButterflyVariance
variable {K blocks : ℕ}

lemma diagonal_entry_phase (θ : ℝ) : (Circle.exp (-θ) : ℂ) = phaseChar (-1) θ := by
  simp [Circle.coe_exp,phaseChar]
  rw [Complex.exp_neg,mul_comm (θ:ℂ) Complex.I]

lemma twoMinor_diagonal (W : Matrix (ButterflyMode K) (ButterflyMode K) ℂ)
    (θ : ButterflyMode K → ℝ) (i j a b : ButterflyMode K) :
    twoMinor (W*butterflyDiagonal θ) i j a b =
      twoMinor W i j a b * phaseChar (-1) (θ a) * phaseChar (-1) (θ b) := by
  classical
  unfold twoMinor butterflyDiagonal
  simp only [Matrix.mul_diagonal,diagonal_entry_phase]
  ring

lemma phaseWedge_add {ι : Type*} [LinearOrder ι] (p : ι) (z : ι × ι → ℂ)
    (θ : ι → ℝ) (t : ℝ) :
    allPhaseWedge z (fun a => θ a + if a=p then t else 0) =
      phaseWedge p (allPhaseWedge z θ) t := by
  funext a
  rcases a with ⟨a,b⟩
  unfold allPhaseWedge phaseWedge
  rw [pairCharge_cases p a b]
  by_cases ha : a=p <;> by_cases hb : b=p <;>
    simp [ha,hb,phaseChar] <;> ring_nf
  all_goals
    simp only [sub_eq_add_neg,Complex.exp_add]
    try rw [show -(Complex.I*(t:ℂ)*2) = -(Complex.I*(t:ℂ)) + -(Complex.I*(t:ℂ)) by ring,Complex.exp_add]
    ring

lemma frozen_phase_wedge (angles : ButterflyAngles (K+1))
    (data θ : ButterflyMode (K+1) → ℝ) [LinearOrder (ButterflyMode (K+1))]
    (i j p : ButterflyMode (K+1)) (t : ℝ) :
    (fun a : ButterflyMode (K+1) × ButterflyMode (K+1) =>
      twoMinor (butterflyCircuit (setFrontPhase angles θ) *
        butterflyDiagonal (fun m => data m + if m=p then t else 0)) i j a.1 a.2) =
    phaseWedge p (allPhaseWedge (fun a => twoMinor
      (butterflyCircuit (setFrontPhase angles 0)) i j a.1 a.2) (θ+data)) t := by
  rw [← phaseWedge_add]
  rw [circuit_front_factor,mul_assoc,← diagonal_add]
  funext a
  rw [twoMinor_diagonal]
  simp only [allPhaseWedge,Pi.add_apply,add_assoc]
  by_cases h1 : a.1=p <;> by_cases h2 : a.2=p <;> simp [h1,h2]

theorem frozen_phase_gradient (fit : 4*blocks ≤ 2^(K+1)) (angles : ButterflyAngles (K+1))
    (data θ : ButterflyMode (K+1) → ℝ) [LinearOrder (ButterflyMode (K+1))]
    (i j p : ButterflyMode (K+1)) (hij : i≠j) :
    butterflyFrontGradient fit (setFrontPhase angles θ) data i j p =
      deriv (fun t => (pairContract (phaseWedge p (allPhaseWedge (fun a =>
        twoMinor (butterflyCircuit (setFrontPhase angles 0)) i j a.1 a.2) (θ+data)) t)
        (blockKernel fit (butterflyHadamard (K+1)))).re) 0 := by
  unfold butterflyFrontGradient
  congr 1
  funext t
  have hU := Matrix.mem_unitaryGroup_iff'.mp (ButterflyWalsh.evolved_unitary
    (setFrontPhase angles θ) (fun m => data m + if m=p then t else 0))
  have h := congrArg Complex.re (frozenLoss_contract_blocks fit _ _ hU hij)
  rw [Complex.ofReal_re] at h
  rw [h, frozen_phase_wedge]

end ButterflyVariance
