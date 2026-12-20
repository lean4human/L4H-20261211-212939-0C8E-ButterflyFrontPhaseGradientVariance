import Mathlib

open scoped BigOperators
open Finset

namespace ButterflyWalsh

abbrev Bits (j : ℕ) := Fin j → Fin 2

noncomputable def character {j : ℕ} (r h : Bits j) : ℝ :=
  ∏ i : Fin j, (-1 : ℝ) ^ ((r i).val * (h i).val)

theorem single_orthogonal (r s : Fin 2) :
    (∑ h : Fin 2, (-1 : ℝ) ^ (r.val*h.val) * (-1 : ℝ) ^ (s.val*h.val)) =
      if r = s then 2 else 0 := by
  fin_cases r <;> fin_cases s <;> norm_num [Fin.sum_univ_two]

theorem character_orthogonal {j : ℕ} (r s : Bits j) :
    (∑ h : Bits j, character r h * character s h) =
      if r = s then (2 : ℝ)^j else 0 := by
  classical
  simp only [character, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin j) (h : Fin 2) => (-1 : ℝ) ^ ((r i).val*h.val) * (-1 : ℝ) ^ ((s i).val*h.val))]
  simp_rw [single_orthogonal]
  by_cases h : r = s
  · subst s
    simp
  · rw [ite_eq_right h]
    have hex : ∃ i, r i ≠ s i := by
      by_contra! hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

noncomputable def transform {j : ℕ} (d : Bits j → ℝ) (h : Bits j) :=
  ∑ r : Bits j, d r * character r h

theorem parseval {j : ℕ} (d : Bits j → ℝ) :
    ∑ h : Bits j, (transform d h)^2 = (2 : ℝ)^j * ∑ r : Bits j, (d r)^2 := by
  classical
  simp only [transform, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.sum_comm]
  calc
    _ = ∑ s : Bits j, (d r * d s) * ∑ h : Bits j, character r h * character s h := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      ring
    _ = _ := by
      simp_rw [character_orthogonal]
      rw [Finset.sum_eq_single r]
      · simp
        ring
      · intro s hs hsr
        simp [hsr.symm]
      · simp

theorem shell_energy {j : ℕ} (d : Bits j → ℝ) (B : ℝ)
    (h : ∑ r : Bits j, (d r)^2 ≤ B) :
    ∑ a : Bits j, (transform d a)^2 ≤ 2^j * B := by
  rw [parseval]
  gcongr

end ButterflyWalsh
