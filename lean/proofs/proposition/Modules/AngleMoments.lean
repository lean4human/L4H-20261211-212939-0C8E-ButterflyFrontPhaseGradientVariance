import PathProbabilities
import ProductInterpolation

open scoped BigOperators
open MeasureTheory Finset

namespace ButterflyWalsh

open ButterflyVariance

theorem angle_cos_sq :
    (∫ θ, (Real.cos θ)^2 ∂uniformAngle) = 1/2 := by
  rw [uniformAngle_integral]
  have hp : (fun θ : ℝ => Real.cos θ ^ 2) =
      fun θ => (1:ℝ)/2 + (1/2)*Real.cos (2*θ) := by
    funext θ
    rw [Real.cos_two_mul]
    ring
  rw [hp, intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (cos_integrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    show (∫ x in (0:ℝ)..2*Real.pi, Real.cos (2*x)) = 0 from integral_cos_even 2 (by decide)]
  simp only [mul_zero, add_zero, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

theorem angle_sin_sq :
    (∫ θ, (Real.sin θ)^2 ∂uniformAngle) = 1/2 := by
  have h : (fun θ : ℝ => Real.sin θ^2) = fun θ => 1-Real.cos θ^2 := by
    funext θ
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [h, integral_sub (integrable_const _) (continuous_integrable_uniformAngle (by fun_prop)),
    integral_const, probReal_univ, one_smul, angle_cos_sq]
  norm_num

theorem angle_cos_fourth :
    (∫ θ, (Real.cos θ)^2 * (Real.cos θ)^2 ∂uniformAngle) = 3/8 := by
  have h : (fun θ : ℝ => Real.cos θ^2) = ButterflyVariance.harmonic (1/2) (1/2) 0 := by
    funext θ
    unfold ButterflyVariance.harmonic
    rw [Real.cos_two_mul]
    ring
  simp only [← pow_two]
  change (∫ θ, ((fun θ : ℝ => Real.cos θ^2) θ)^2 ∂uniformAngle) = _
  rw [h]
  rw [harmonic_square_integral]
  norm_num

theorem angle_sin_fourth :
    (∫ θ, (Real.sin θ)^2 * (Real.sin θ)^2 ∂uniformAngle) = 3/8 := by
  have h : (fun θ : ℝ => Real.sin θ^2) = ButterflyVariance.harmonic (1/2) (-1/2) 0 := by
    funext θ
    unfold ButterflyVariance.harmonic
    rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq θ]
  simp only [← pow_two]
  change (∫ θ, ((fun θ : ℝ => Real.sin θ^2) θ)^2 ∂uniformAngle) = _
  rw [h]
  rw [harmonic_square_integral]
  norm_num

theorem angle_cross :
    (∫ θ, (Real.cos θ)^2 * (Real.sin θ)^2 ∂uniformAngle) = 1/8 := by
  have h : (fun θ : ℝ => Real.cos θ^2 * Real.sin θ^2) =
      (fun θ => Real.cos θ^2 - Real.cos θ^2 * Real.cos θ^2) := by
    funext θ
    linear_combination (Real.cos θ)^2 * Real.sin_sq_add_cos_sq θ
  rw [h, integral_sub (continuous_integrable_uniformAngle (by fun_prop))
    (continuous_integrable_uniformAngle (by fun_prop)), angle_cos_sq, angle_cos_fourth]
  norm_num

end ButterflyWalsh
