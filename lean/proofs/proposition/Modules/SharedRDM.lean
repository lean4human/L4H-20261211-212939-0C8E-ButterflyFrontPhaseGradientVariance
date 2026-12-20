import LocalRDM

open scoped BigOperators
open Finset

namespace ButterflyWalsh

theorem abs_character {d : ℕ} (x y : Bits d) : |character x y| = 1 := by
  unfold character
  rw [Finset.abs_prod]
  simp

theorem abs_prefixTransform {d : ℕ} (B : ℕ) (h : Bits d) :
    |prefixTransform B h| ≤ B := by
  unfold prefixTransform
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [abs_character, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, le_refl]

/-- Shared coefficients for a high-shell excitation after the additive Walsh reduction.
The scalar n² is kept outside this expression. -/
noncomputable def sharedCoefficient (B : ℕ) (c : Fin 4) (s : ℝ) : ℝ :=
  correction 0 c 0 c * B + 4*(B : ℝ)^2 - if c=0 then 4*s^2 else 0

theorem sharedCoefficient_nonnegative (B : ℕ) (hB : 0 < B) (c : Fin 4)
    {s : ℝ} (hs : |s| ≤ B) : 0 ≤ sharedCoefficient B c s := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hsq : s^2 ≤ (B:ℝ)^2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  unfold sharedCoefficient
  rw [correction_diag]
  fin_cases c <;> norm_num <;> nlinarith

theorem sharedCoefficient_low_one (B : ℕ) (s : ℝ) :
    4*(B : ℝ)^2 ≤ sharedCoefficient B 1 s := by
  unfold sharedCoefficient
  rw [correction_diag]
  norm_num

end ButterflyWalsh
