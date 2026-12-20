import MarginalFront

open MeasureTheory Matrix Finset Function
open scoped BigOperators ENNReal
noncomputable section
namespace ButterflyVariance

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

lemma groupedSquare_nonnegative (p : ι) (z : ι × ι → ℂ) (r : ι × ι → ι × ι → ℂ) :
    0 ≤ groupedSquare p z r := by
  unfold groupedSquare
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

lemma groupedSquare_continuous {Ω : Type*} [TopologicalSpace Ω]
    (p : ι) (z : Ω → ι × ι → ℂ) (r : ι × ι → ι × ι → ℂ)
    (hz : ∀ q, Continuous (fun ω => z ω q)) :
    Continuous (fun ω => groupedSquare p (z ω) r) := by
  unfold groupedSquare
  apply continuous_const.mul
  apply continuous_finsetSum
  intro a _
  apply Complex.continuous_normSq.comp
  rcases a with a|a
  · unfold groupedCoeff wedgeTerm
    exact ((hz _).mul continuous_const).mul ((hz _).star)
  · unfold groupedCoeff sharedCoeff wedgeTerm
    apply continuous_finsetSum
    intro d _
    exact ((hz _).mul continuous_const).mul ((hz _).star)

variable {K blocks : ℕ}

lemma frozenGroupedSquare_continuous [LinearOrder (ButterflyMode (K+1))]
    (fit : 4*blocks ≤ 2^(K+1)) (i j p : ButterflyMode (K+1)) :
    Continuous (fun angles => frozenGroupedSquare fit angles i j p) := by
  unfold frozenGroupedSquare
  apply groupedSquare_continuous
  intro q
  unfold frozenWedge twoMinor
  have hc (a b : ButterflyMode (K+1)) : Continuous (fun angles =>
      butterflyCircuit (setFrontPhase angles 0) a b) :=
    (circuit_smooth contDiff_id a b).continuous.comp (setFrontPhase_continuous 0)
  exact ((hc _ _).mul (hc _ _)).sub ((hc _ _).mul (hc _ _))

lemma frozenGroupedSquare_setFront [LinearOrder (ButterflyMode (K+1))]
    (fit : 4*blocks ≤ 2^(K+1)) (angles : ButterflyAngles (K+1)) (i j p : ButterflyMode (K+1))
    (θ : ButterflyMode (K+1) → ℝ) :
    frozenGroupedSquare fit (setFrontPhase angles θ) i j p = frozenGroupedSquare fit angles i j p := by
  unfold frozenGroupedSquare frozenWedge
  rw [setFrontPhase_idem]

theorem frozen_variance_integral [LinearOrder (ButterflyMode (K+1))]
    (fit : 4*blocks ≤ 2^(K+1)) (data : ButterflyMode (K+1) → ℝ)
    (i j p : ButterflyMode (K+1)) (hij : i≠j) :
    butterflyFrontVariance fit data i j p =
      ∫ angles, frozenGroupedSquare fit angles i j p ∂butterflyInitialization (K+1) := by
  let F (angles : ButterflyAngles (K+1)) := (butterflyFrontGradient fit angles data i j p)^2
  let G (angles : ButterflyAngles (K+1)) := frozenGroupedSquare fit angles i j p
  rw [frontVariance_eq_square]
  change (∫ angles, F angles ∂angleProduct _) = ∫ angles, G angles ∂angleProduct _
  have hFc : Continuous F := (frontGradient_continuous fit data i j p).pow 2
  have hGc : Continuous G := frozenGroupedSquare_continuous fit i j p
  have hF (a : ButterflyAngles (K+1)) : 0 ≤ F a := sq_nonneg _
  have hG (a : ButterflyAngles (K+1)) : 0 ≤ G a := groupedSquare_nonnegative _ _ _
  have heq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ENNReal.ofReal x = ENNReal.ofReal y → x=y := by
    intro x y hx hy h
    exact le_antisymm ((ENNReal.ofReal_le_ofReal_iff hy).mp h.le)
      ((ENNReal.ofReal_le_ofReal_iff hx).mp h.ge)
  apply heq _ _ (integral_nonneg hF) (integral_nonneg hG)
  rw [ofReal_integral_eq_lintegral_ofReal (continuous_integrable_angleProduct hFc) (ae_of_all _ hF),
    ofReal_integral_eq_lintegral_ofReal (continuous_integrable_angleProduct hGc) (ae_of_all _ hG)]
  apply lintegral_eq_of_lmarginal_eq (μ := fun _ => uniformAngle) (frontSet K)
    (ENNReal.continuous_ofReal.comp hFc).measurable (ENNReal.continuous_ofReal.comp hGc).measurable
  funext angles
  rw [front_lmarginal,front_lmarginal]
  have hfint : Integrable (fun θ => F (setFrontPhase angles θ)) (angleProduct (ButterflyMode (K+1))) :=
    continuous_integrable_angleProduct (hFc.comp (setFrontPhase_continuous_phase angles))
  change (∫⁻ θ, ENNReal.ofReal (F (setFrontPhase angles θ)) ∂angleProduct (ButterflyMode (K+1))) =
    ∫⁻ θ, ENNReal.ofReal (G (setFrontPhase angles θ)) ∂angleProduct (ButterflyMode (K+1))
  rw [← ofReal_integral_eq_lintegral_ofReal hfint (ae_of_all _ fun θ => hF _)]
  change ENNReal.ofReal (∫ θ, (butterflyFrontGradient fit (setFrontPhase angles θ) data i j p)^2
    ∂angleProduct (ButterflyMode (K+1))) = _
  rw [frozen_conditional_square fit angles data i j p hij]
  have he (θ : ButterflyMode (K+1) → ℝ) : G (setFrontPhase angles θ) = G angles :=
    frozenGroupedSquare_setFront fit angles i j p θ
  simp_rw [he,lintegral_const,measure_univ,mul_one]
  rfl

end ButterflyVariance
