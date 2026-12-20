import PrefixExtend

open scoped BigOperators
open Finset

namespace ButterflyWalsh

/-- One high-bit shell within an arbitrary larger Walsh space. -/
def embeddedShell {d : ℕ} (j : Fin d) (h : Bits j.val) : Bits d :=
  zeroExtend (shellMode h) (by omega)

theorem embeddedShell_energy {d : ℕ} (B : ℕ) (j : Fin d) :
    ∑ h : Bits j.val, (prefixTransform B (embeddedShell j h))^2 ≤
      (2 : ℝ)^j.val * B := by
  simp only [embeddedShell, prefixTransform_extend, prefix_shell_eq]
  exact prefix_shell_energy B

theorem weighted_embeddedShell {d : ℕ} (B : ℕ) :
    (∑ j : Fin (d+1), (3/2 : ℝ)^(d-j.val) *
        (∑ h : Bits j.val, (prefixTransform B (embeddedShell j h))^2)) ≤ 4 * 2^d * B := by
  simp only [embeddedShell, prefixTransform_extend, prefix_shell_eq]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (3/2 : ℝ)^(d-j) * ∑ h : Bits j, (shellTransform B h)^2)]
  exact weighted_prefix_shell_le d B

theorem character_eq_one_of_disjoint {j : ℕ} (r h : Bits j)
    (hd : ∀ i : Fin j, r i = 0 ∨ h i = 0) :
    character r h = 1 := by
  unfold character
  apply Finset.prod_eq_one
  intro i hi
  rcases hd i with hd|hd <;> simp [hd]

theorem prefixTransform_flat {j r B : ℕ} (h : Bits j) (hB : B ≤ 2^r)
    (hd : ∀ i : Fin j, i.val < r → h i = 0) :
    prefixTransform B h = B := by
  unfold prefixTransform
  calc
    _ = ∑ b ∈ Finset.range B, (1:ℝ) := by
      apply Finset.sum_congr rfl
      intro b hb
      apply character_eq_one_of_disjoint
      intro i
      by_cases hi : i.val < r
      · exact Or.inr (hd i hi)
      · left
        apply Fin.ext
        rw [finDigits_val]
        change (b % 2^j) / 2^i.val % 2 = 0
        have hi' : b < 2^i.val := (Finset.mem_range.mp hb).trans_le
          (hB.trans (pow_le_pow_right₀ (by decide) (by omega)))
        rw [Nat.div_eq_of_lt ((Nat.mod_le b (2^j)).trans_lt hi')]
    _ = B := by simp

end ButterflyWalsh
