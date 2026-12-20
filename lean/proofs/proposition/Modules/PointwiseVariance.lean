import VarianceMass

open scoped BigOperators
open Finset

namespace ButterflyWalsh

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem wedge_normSq_le (x y : ι → ℂ) (a b : ι) :
    Complex.normSq (x a * y b - x b * y a) ≤
      (Complex.normSq (x a) + Complex.normSq (y a)) *
      (Complex.normSq (x b) + Complex.normSq (y b)) := by
  have h := normSq_sum_le_mul_sum
    (![x a * y b, -(y a * x b)] : Fin 2 → ℂ)
    (![Complex.normSq (x a), Complex.normSq (y a)] : Fin 2 → ℝ)
    (![Complex.normSq (y b), Complex.normSq (x b)] : Fin 2 → ℝ)
    (by intro i; fin_cases i <;> exact Complex.normSq_nonneg _)
    (by intro i; fin_cases i <;> exact Complex.normSq_nonneg _)
    (by intro i; fin_cases i <;> simp [Complex.normSq_mul])
  simpa [Fin.sum_univ_two, sub_eq_add_neg, mul_comm (y a) (x b),
    add_comm (Complex.normSq (y b)) (Complex.normSq (x b))] using h

theorem sharedSum_const_le (Z : ι → ι → ℂ) (M : ι → ℝ) (c : ℝ) (p : ι)
    (hr : ∀ i, ∑ j, Complex.normSq (Z i j) = M i)
    (hM : ∑ i, M i = 2)
    (R : ι → ι → ℂ) (hR : ∀ a b, Complex.normSq (R a b) ≤ c) (hc : 0 ≤ c) :
    (∑ a, Complex.normSq (∑ b, R a b * Z p b * star (Z a b))) ≤ 2*c*M p := by
  calc
    _ ≤ ∑ a, c*M p*M a := by
      apply Finset.sum_le_sum
      intro a ha
      have hp := shared_mass_bound (R a) (Z p) (Z a) (fun _ => 1) c
        (fun _ => zero_le_one) hc (fun b => by simpa only [mul_one] using hR a b)
      simpa only [one_mul, hr] using hp
    _ = _ := by rw [← Finset.mul_sum, hM]; ring

theorem sharedSum_first_le (Z : ι → ι → ℂ) (M : ι → ℝ) (c : ℝ) (p : ι)
    (hr : ∀ i, ∑ j, Complex.normSq (Z i j) = M i)
    (w : ι → ℝ) (hw : ∀ a, 0 ≤ w a) (R : ι → ι → ℂ)
    (hR : ∀ a b, Complex.normSq (R a b) ≤ c*w a) (hc : 0 ≤ c) :
    (∑ a, Complex.normSq (∑ b, R a b * Z p b * star (Z a b))) ≤
      c*M p * ∑ a, w a * M a := by
  calc
    _ ≤ ∑ a, (c*w a)*M p*M a := by
      apply Finset.sum_le_sum
      intro a ha
      have hp := shared_mass_bound (R a) (Z p) (Z a) (fun _ => 1) (c*w a)
        (fun _ => zero_le_one) (mul_nonneg hc (hw a))
        (fun b => by simpa only [mul_one] using hR a b)
      simpa only [one_mul, hr] using hp
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      ring

theorem sharedSum_second_le (Z : ι → ι → ℂ) (M : ι → ℝ) (c : ℝ) (p : ι)
    (hr : ∀ i, ∑ j, Complex.normSq (Z i j) = M i)
    (hp : ∀ a b, Complex.normSq (Z a b) ≤ M a * M b)
    (hM : ∑ i, M i = 2)
    (w : ι → ℝ) (hw : ∀ a, 0 ≤ w a) (R : ι → ι → ℂ)
    (hR : ∀ a b, Complex.normSq (R a b) ≤ c*w b) (hc : 0 ≤ c) :
    (∑ a, Complex.normSq (∑ b, R a b * Z p b * star (Z a b))) ≤
      2*c*M p * ∑ a, w a * M a := by
  calc
    _ ≤ ∑ a, c * (∑ b, w b * Complex.normSq (Z p b)) * M a := by
      apply Finset.sum_le_sum
      intro a ha
      simpa only [hr] using shared_mass_bound (R a) (Z p) (Z a) w c hw hc (hR a)
    _ = 2*c*∑ b, w b * Complex.normSq (Z p b) := by
      rw [← Finset.mul_sum,hM]
      ring
    _ ≤ _ := by
      rw [mul_assoc (2*c)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a ha
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hp p a) (hw a)

end ButterflyWalsh
