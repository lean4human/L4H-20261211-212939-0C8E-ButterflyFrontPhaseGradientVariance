import Target
import ProductInterpolation

open Matrix MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

variable {levels blocks : ℕ}

lemma rotation_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {angles : E → ButterflyAngles levels} (ha : ContDiff ℝ 1 angles)
    (level : Fin levels) (row col : ButterflyMode levels) :
    ContDiff ℝ 1 (fun z => butterflyRotation (angles z) level row col) := by
  classical
  unfold butterflyRotation
  split
  · dsimp only
    split
    · exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp ((contDiff_pi.mp ha) _))
    · split
      · exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp ((contDiff_pi.mp ha) _))).neg
      · exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp ((contDiff_pi.mp ha) _))
  · exact contDiff_const

lemma diagonal_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {phase : E → ButterflyMode levels → ℝ} (hp : ContDiff ℝ 1 phase)
    (row col : ButterflyMode levels) :
    ContDiff ℝ 1 (fun z => butterflyDiagonal (phase z) row col) := by
  classical
  unfold butterflyDiagonal
  simp only [Matrix.diagonal_apply]
  split
  · simp only [Circle.coe_exp]
    exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_pi.mp hp row).neg)).mul contDiff_const)
  · exact contDiff_const

lemma matrixMul_smooth {E ι κ υ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype κ] {A : E → Matrix ι κ ℂ} {B : E → Matrix κ υ ℂ}
    (hA : ∀ i j, ContDiff ℝ 1 (fun x => A x i j))
    (hB : ∀ i j, ContDiff ℝ 1 (fun x => B x i j)) (i : ι) (j : υ) :
    ContDiff ℝ 1 (fun x => (A x * B x) i j) := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum (fun k _ => (hA i k).mul (hB k j))

lemma circuitList_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {angles : E → ButterflyAngles levels} (ha : ContDiff ℝ 1 angles)
    (L : List (Fin levels)) (row col : ButterflyMode levels) :
    ContDiff ℝ 1 (fun z =>
      (L.map fun level => butterflyRotation (angles z) level *
        butterflyDiagonal (fun mode => angles z (Sum.inr (level,mode)))).prod row col) := by
  induction L generalizing row col with
  | nil => exact contDiff_const
  | cons l L ih =>
    simp only [List.map_cons, List.prod_cons]
    apply matrixMul_smooth _ ih
    intro i j
    apply matrixMul_smooth
    · exact rotation_smooth ha l
    · apply diagonal_smooth
      exact contDiff_pi.mpr (fun m => (contDiff_pi.mp ha) _)

lemma circuit_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {angles : E → ButterflyAngles levels} (ha : ContDiff ℝ 1 angles)
    (row col : ButterflyMode levels) :
    ContDiff ℝ 1 (fun z => butterflyCircuit (angles z) row col) :=
  circuitList_smooth ha _ _ _

lemma amplitude_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fit : 4*blocks ≤ 2^levels) (U : E → Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (hU : ∀ i j, ContDiff ℝ 1 (fun x => U x i j))
    (o : ButterflyOccupation levels blocks) :
    ContDiff ℝ 1 (fun x => butterflyAmplitude fit (U x) o) := by
  classical
  unfold butterflyAmplitude
  apply ContDiff.div_const
  apply ContDiff.sum
  intro choices _
  dsimp only
  have hd (x : E) := Matrix.det_apply' (fun (r c : Fin (2*blocks)) =>
    U x (finFunctionFinEquiv.symm (o.1 r)) (finFunctionFinEquiv.symm (butterflyBlockMode fit choices c)))
  simp_rw [hd]
  apply ContDiff.sum
  intro p _
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  intro i _
  apply hU

lemma loss_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fit : 4*blocks ≤ 2^levels) (U : E → Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (hU : ∀ i j, ContDiff ℝ 1 (fun x => U x i j))
    (i j : ButterflyMode levels) :
    ContDiff ℝ 1 (fun x => butterflyLoss fit (U x) i j) := by
  classical
  unfold butterflyLoss
  apply ContDiff.sum
  intro o _
  split
  · rw [show (fun x => Complex.normSq (butterflyAmplitude fit (U x) o)) =
        fun x => (butterflyAmplitude fit (U x) o).re^2 +
          (butterflyAmplitude fit (U x) o).im^2 by
        funext x; rw [Complex.normSq_apply]; ring]
    have ha := amplitude_smooth fit U hU o
    exact ((Complex.reCLM.contDiff.comp ha).pow 2).add ((Complex.imCLM.contDiff.comp ha).pow 2)
  · exact contDiff_const

def shiftedLoss (fit : 4*blocks ≤ 2^levels)
    (data : ButterflyMode levels → ℝ) (i j p : ButterflyMode levels)
    (z : ButterflyAngles levels × ℝ) : ℝ :=
  butterflyLoss fit (butterflyCircuit z.1 *
    butterflyDiagonal (fun mode => data mode + (if mode=p then z.2 else 0)) *
    butterflyHadamard levels) i j

lemma shiftedLoss_smooth (fit : 4*blocks ≤ 2^levels)
    (data : ButterflyMode levels → ℝ) (i j p : ButterflyMode levels) :
    ContDiff ℝ 1 (shiftedLoss fit data i j p) := by
  unfold shiftedLoss
  apply loss_smooth
  intro r s
  apply matrixMul_smooth
  · apply matrixMul_smooth
    · exact circuit_smooth contDiff_fst
    · apply diagonal_smooth
      apply contDiff_pi.mpr
      intro m
      split
      · exact contDiff_const.add contDiff_snd
      · exact contDiff_const
  · intro _ _
    exact contDiff_const

lemma frontGradient_eq_fderiv (fit : 4*blocks ≤ 2^levels)
    (data : ButterflyMode levels → ℝ) (i j p : ButterflyMode levels)
    (angles : ButterflyAngles levels) :
    butterflyFrontGradient fit angles data i j p =
      fderiv ℝ (shiftedLoss fit data i j p) (angles,0) (0,1) := by
  have hdiff := (shiftedLoss_smooth fit data i j p).differentiable one_ne_zero
  have h := hdiff.differentiableAt (x := (angles, (0:ℝ)))
  have hv : HasDerivAt (fun t : ℝ => (angles,t)) (0,1) 0 :=
    (hasDerivAt_const (x := (0:ℝ)) angles).prodMk (hasDerivAt_id 0)
  exact (h.hasFDerivAt.comp_hasDerivAt 0 hv).deriv

theorem frontGradient_continuous (fit : 4*blocks ≤ 2^levels)
    (data : ButterflyMode levels → ℝ) (i j p : ButterflyMode levels) :
    Continuous (fun angles => butterflyFrontGradient fit angles data i j p) := by
  simp_rw [frontGradient_eq_fderiv]
  have h := (shiftedLoss_smooth fit data i j p).continuous_fderiv one_ne_zero
  exact (h.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const

end ButterflyVariance
