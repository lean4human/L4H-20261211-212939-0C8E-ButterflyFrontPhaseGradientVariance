import MeanZero

open MeasureTheory Set Function
open scoped ENNReal

noncomputable section
namespace ButterflyVariance

lemma ofReal_part_finite {f : ℝ → ℝ} (hf : Continuous f) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂uniformAngle) ≠ ∞ := by
  have hg : Integrable (fun x => max (f x) 0) uniformAngle :=
    (continuous_integrable_uniformAngle hf).pos_part
  have h := (lintegral_ofReal_ne_top_iff_integrable
    ((hf.max continuous_const).aestronglyMeasurable)
    (ae_of_all _ fun x => le_max_right (f x) 0)).mpr hg
  simpa only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (zero_le : 0 ≤ ENNReal.ofReal (f _))] using h

theorem integral_zero_of_coordinate_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (hf : Continuous f) (i : ι)
    (hz : ∀ a : ι → ℝ, (∫ s, f (update a i s) ∂uniformAngle) = 0) :
    (∫ a, f a ∂angleProduct ι) = 0 := by
  have hpos : Measurable (fun a => ENNReal.ofReal (f a)) :=
    (ENNReal.continuous_ofReal.comp hf).measurable
  have hneg : Measurable (fun a => ENNReal.ofReal (- f a)) :=
    (ENNReal.continuous_ofReal.comp hf.neg).measurable
  have heq : (∫⁻ a, ENNReal.ofReal (f a) ∂angleProduct ι) =
      ∫⁻ a, ENNReal.ofReal (- f a) ∂angleProduct ι := by
    apply lintegral_eq_of_lmarginal_eq (μ := fun _ : ι => uniformAngle) ({i} : Finset ι) hpos hneg
    funext a
    rw [lmarginal_singleton, lmarginal_singleton]
    have hcont : Continuous (fun x : ℝ => f (update a i x)) :=
      hf.comp (continuous_const.update i continuous_id)
    have hp := ofReal_part_finite hcont
    have hn := ofReal_part_finite hcont.neg
    apply (ENNReal.toReal_eq_toReal_iff' hp hn).mp
    have h := hz a
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part
        (continuous_integrable_uniformAngle hcont)] at h
    exact sub_eq_zero.mp h
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (continuous_integrable_angleProduct hf), heq, sub_self]

theorem frontGradient_mean_zero {K blocks : ℕ} (fit : 4*blocks ≤ 2^(K+1))
    (data : ButterflyMode (K+1) → ℝ) (i j p : ButterflyMode (K+1)) :
    (∫ a, butterflyFrontGradient fit a data i j p ∂butterflyInitialization (K+1)) = 0 := by
  change (∫ a, butterflyFrontGradient fit a data i j p
    ∂angleProduct (ButterflyAngleIndex (K+1))) = 0
  apply integral_zero_of_coordinate_zero _ (frontGradient_continuous fit data i j p)
    (Sum.inr (0,p))
  exact coordinate_gradient_zero fit data i j p

theorem frontVariance_eq_square {K blocks : ℕ} (fit : 4*blocks ≤ 2^(K+1))
    (data : ButterflyMode (K+1) → ℝ) (i j p : ButterflyMode (K+1)) :
    butterflyFrontVariance fit data i j p =
      ∫ a, (butterflyFrontGradient fit a data i j p)^2 ∂butterflyInitialization (K+1) := by
  unfold butterflyFrontVariance
  dsimp only
  rw [frontGradient_mean_zero]
  simp only [sub_zero]

end ButterflyVariance
