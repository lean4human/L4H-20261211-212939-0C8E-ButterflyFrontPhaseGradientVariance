import PrefixAlternation

open scoped BigOperators
open Finset

namespace ButterflyWalsh

def shellMode {j : ℕ} (h : Bits j) : Bits (j+1) :=
  Fin.snoc h 1

noncomputable def prefixTransform {j : ℕ} (B : ℕ) (h : Bits j) :=
  ∑ b ∈ Finset.range B,
    character ((finFunctionFinEquiv : Bits j ≃ Fin (2^j)).symm
      ⟨b % 2^j, Nat.mod_lt _ (by positivity)⟩) h

noncomputable def shellTransform {j : ℕ} (B : ℕ) (h : Bits j) :=
  ∑ b ∈ Finset.range B,
    (-1 : ℝ)^(b / 2^j % 2) *
      character ((finFunctionFinEquiv : Bits j ≃ Fin (2^j)).symm
        ⟨b % 2^j, Nat.mod_lt _ (by positivity)⟩) h

theorem shellTransform_eq {j : ℕ} (B : ℕ) (h : Bits j) :
    shellTransform B h = transform (fun r : Bits j =>
      parityPrefix B (2^j) (finFunctionFinEquiv r).val) h := by
  classical
  unfold transform
  simp_rw [parityPrefix_eq_sum B (2^j) _ (by positivity) (Fin.isLt _)]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold shellTransform
  apply Finset.sum_congr rfl
  intro b hb
  let r : Bits j := finFunctionFinEquiv.symm ⟨b % 2^j, Nat.mod_lt _ (by positivity)⟩
  rw [Finset.sum_eq_single r]
  · simp [r]
  · intro s hs hsr
    have hne : b % 2^j ≠ (finFunctionFinEquiv s).val := by
      intro he
      apply hsr
      apply finFunctionFinEquiv.injective
      apply Fin.ext
      simpa [r] using he.symm
    rw [ite_eq_right hne, zero_mul]
  · simp

theorem prefix_shell_energy {j : ℕ} (B : ℕ) :
    ∑ h : Bits j, (shellTransform B h)^2 ≤ (2 : ℝ)^j * B := by
  simp_rw [shellTransform_eq]
  exact shell_energy _ B (parityPrefix_squared_sum j B)

end ButterflyWalsh
