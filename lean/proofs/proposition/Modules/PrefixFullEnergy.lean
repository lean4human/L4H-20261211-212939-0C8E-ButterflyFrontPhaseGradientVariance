import WalshDigits

open scoped BigOperators
open Finset

namespace ButterflyWalsh

theorem prefixTransform_eq {j : ℕ} (B : ℕ) (h : Bits j) (hB : B ≤ 2^j) :
    prefixTransform B h =
      transform (fun r : Bits j => if (finFunctionFinEquiv r).val < B then 1 else 0) h := by
  classical
  unfold prefixTransform transform
  let e : Bits j ≃ Fin (2^j) := finFunctionFinEquiv
  rw [← e.symm.sum_comp (fun r : Bits j =>
      (if (finFunctionFinEquiv r).val < B then (1:ℝ) else 0) * character r h)]
  simp only [e, Equiv.apply_symm_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  let f : Fin (2^j) → ℝ := fun b => character (finFunctionFinEquiv.symm b) h
  change _ = ∑ r ∈ Finset.univ.filter (fun r : Fin (2^j) => r.val < B), f r
  symm
  refine Finset.sum_bij' (fun r _ => r.val)
      (fun b hb => (⟨b, (Finset.mem_range.mp hb).trans_le hB⟩ : Fin (2^j))) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simpa using hr
  · intro r hr
    simpa using hr
  · intro r hr
    rfl
  · intro r hr
    rfl
  · intro r hr
    have he := Nat.mod_eq_of_lt r.isLt
    simp [f, he]

theorem full_prefix_energy {j : ℕ} (B : ℕ) (hB : B ≤ 2^j) :
    ∑ h : Bits j, (prefixTransform B h)^2 = (2 : ℝ)^j * B := by
  classical
  simp_rw [prefixTransform_eq B _ hB]
  rw [parseval]
  congr 1
  have he : ∑ r : Bits j, (if (finFunctionFinEquiv r).val < B then (1:ℝ) else 0)^2 =
      ∑ b : Fin (2^j), if b.val < B then (1:ℝ) else 0 := by
    simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0)]
    exact (finFunctionFinEquiv : Bits j ≃ Fin (2^j)).sum_comp
      (fun b : Fin (2^j) => if b.val < B then (1:ℝ) else 0)
  rw [he, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : (Finset.univ.filter (fun b : Fin (2^j) => b.val < B)).card = B := by
    rw [← Finset.card_range B]
    exact Finset.card_bij' (fun r _ => r.val)
        (fun b hb => (⟨b, (Finset.mem_range.mp hb).trans_le hB⟩ : Fin (2^j)))
        (by intro r hr; simpa using hr)
        (by intro r hr; simpa using hr)
        (by intro r hr; rfl)
        (by intro r hr; rfl)
  exact_mod_cast hc

end ButterflyWalsh
