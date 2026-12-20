import RowMomentBounds

open scoped BigOperators
open Finset

namespace ButterflyWalsh

theorem normSq_sum_le_mul_sum {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (u v : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i, Complex.normSq (z i) ≤ u i * v i) :
    Complex.normSq (∑ i, z i) ≤ (∑ i, u i) * (∑ i, v i) := by
  rw [← Complex.sq_norm]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => hu i) (fun i _ => hv i) (fun i _ => by rw [Complex.sq_norm]; exact h i)

theorem normSq_add_three_le (x y z : ℂ) :
    Complex.normSq (x+y+z) ≤ 3 * (Complex.normSq x + Complex.normSq y + Complex.normSq z) := by
  have h := normSq_sum_le_mul_sum (![x,y,z] : Fin 3 → ℂ)
    (fun _ => 1) (fun i => Complex.normSq (![x,y,z] i))
    (fun _ => by norm_num) (fun _ => Complex.normSq_nonneg _) (fun _ => by simp)
  simpa [Fin.sum_univ_three] using h

theorem integral_sq_ge_sq_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : MeasureTheory.Integrable f μ)
    (hf2 : MeasureTheory.Integrable (fun x => (f x)^2) μ) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, (f x)^2 ∂μ := by
  have h : 0 ≤ ∫ x, (f x - (∫ y, f y ∂μ))^2 ∂μ :=
    MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  have he : (fun x => (f x - (∫ y, f y ∂μ))^2) =
      fun x => ((f x)^2 - (2 * ∫ y, f y ∂μ) * f x) + (∫ y, f y ∂μ)^2 := by
    funext x
    ring
  rw [he, MeasureTheory.integral_add (show MeasureTheory.Integrable (fun x => (f x)^2 - (2 * ∫ y, f y ∂μ) * f x) μ from hf2.sub (hf.const_mul _)) (MeasureTheory.integrable_const _),
      MeasureTheory.integral_sub hf2 (hf.const_mul _), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at h
  nlinarith

end ButterflyWalsh
