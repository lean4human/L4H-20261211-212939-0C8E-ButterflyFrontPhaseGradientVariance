import FinalInterpolation

open MeasureTheory Set Filter Function
open scoped ENNReal

noncomputable section
namespace ButterflyVariance

instance uniformAngle_probability : IsProbabilityMeasure uniformAngle := by
  unfold uniformAngle
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Ico, sub_zero]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  · rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top

def angleProduct (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => uniformAngle

instance angleProduct_probability (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (angleProduct ι) := by
  unfold angleProduct
  infer_instance

lemma continuous_integrable_angleProduct {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : Continuous f) : Integrable f (angleProduct ι) := by
  obtain ⟨C, hC⟩ := (isCompact_pi_infinite (fun _ : ι =>
    isCompact_Icc (a := (0:ℝ)) (b := 2*Real.pi))).exists_bound_of_continuousOn
      hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  apply (Filter.eventually_all.2 (fun i : ι =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => uniformAngle) (i := i)).eventually
      (ProbabilityTheory.ae_cond_mem (μ := volume) (s := Ico (0:ℝ) (2*Real.pi))
        measurableSet_Ico))).mono
  intro x hx
  exact hC x (fun i => Ico_subset_Icc_self (hx i))

lemma continuous_integrable_uniformAngle {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f uniformAngle := by
  obtain ⟨C, hC⟩ := isCompact_Icc (a := (0:ℝ)) (b := 2*Real.pi)
    |>.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  exact (ProbabilityTheory.ae_cond_mem (μ := volume) (s := Ico (0:ℝ) (2*Real.pi))
    measurableSet_Ico).mono fun x hx => hC x (Ico_subset_Icc_self hx)

/-- Fixing any single coordinate costs a factor of at most three in the
square integral, provided the function is quadratic in its rotation. -/
theorem fix_rotation_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → ℝ) (hcont : Continuous g) (i : ι) (θ : ℝ)
    (hquad : ∀ a : ι → ℝ, ∃ A B C : ℝ, ∀ x,
      g (update a i x) = harmonic A B C x) :
    (∫ a, (g (update a i θ))^2 ∂angleProduct ι) ≤
      3 * ∫ a, (g a)^2 ∂angleProduct ι := by
  have hlc : Continuous (fun a : ι → ℝ => (g (update a i θ))^2) :=
    (hcont.comp (continuous_id.update i continuous_const)).pow 2
  have hrc : Continuous (fun a : ι → ℝ => (g a)^2) := hcont.pow 2
  have hl := continuous_integrable_angleProduct hlc
  have hr := continuous_integrable_angleProduct hrc
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity :
    0 ≤ 3 * ∫ a, (g a)^2 ∂angleProduct ι)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hl (ae_of_all _ fun a => sq_nonneg _),
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (3:ℝ)),
    ofReal_integral_eq_lintegral_ofReal hr (ae_of_all _ fun a => sq_nonneg _),
    ← lintegral_const_mul _ (show Measurable (fun a => ENNReal.ofReal ((g a)^2)) by fun_prop)]
  apply lintegral_le_of_lmarginal_le (μ := fun _ : ι => uniformAngle) ({i} : Finset ι)
  · exact (ENNReal.continuous_ofReal.comp hlc).measurable
  · exact measurable_const.mul (ENNReal.continuous_ofReal.comp hrc).measurable
  intro a
  rw [lmarginal_singleton, lmarginal_singleton]
  simp only [update_idem, lintegral_const, measure_univ, mul_one]
  rw [lintegral_const_mul _ (show Measurable (fun x : ℝ => ENNReal.ofReal ((g (update a i x))^2)) by
    exact (ENNReal.continuous_ofReal.comp ((hcont.comp (continuous_const.update i continuous_id)).pow 2)).measurable)]
  obtain ⟨A,B,C,hABC⟩ := hquad a
  simp_rw [hABC]
  have hh : Integrable (fun x : ℝ => harmonic A B C x ^ 2) uniformAngle :=
    continuous_integrable_uniformAngle ((harmonic_continuous A B C).pow 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hh
    (ae_of_all _ fun x => sq_nonneg (harmonic A B C x)), ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (3:ℝ))]
  exact ENNReal.ofReal_le_ofReal (harmonic_eval_le A B C θ)

theorem fix_two_rotation_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → ℝ) (hcont : Continuous g) {i j : ι} (hij : i ≠ j) (θ η : ℝ)
    (hi : ∀ a : ι → ℝ, ∃ A B C : ℝ, ∀ x, g (update a i x) = harmonic A B C x)
    (hj : ∀ a : ι → ℝ, ∃ A B C : ℝ, ∀ x, g (update a j x) = harmonic A B C x) :
    (∫ a, (g (update (update a i θ) j η))^2 ∂angleProduct ι) ≤
      9 * ∫ a, (g a)^2 ∂angleProduct ι := by
  let f := fun a : ι → ℝ => g (update a j η)
  have hf : Continuous f := hcont.comp (continuous_id.update j continuous_const)
  have hfi : ∀ a : ι → ℝ, ∃ A B C : ℝ, ∀ x, f (update a i x) = harmonic A B C x := by
    intro a
    obtain ⟨A,B,C,h⟩ := hi (update a j η)
    refine ⟨A,B,C,fun x => ?_⟩
    simpa only [f, update_comm hij] using h x
  have h1 := fix_rotation_coordinate f hf i θ hfi
  have h2 := fix_rotation_coordinate g hcont j η hj
  change (∫ a, (g (update (update a i θ) j η))^2 ∂angleProduct ι) ≤
    3 * ∫ a, (g (update a j η))^2 ∂angleProduct ι at h1
  linarith

end ButterflyVariance
