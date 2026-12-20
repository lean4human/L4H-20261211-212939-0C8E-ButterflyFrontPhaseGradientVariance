import SharedRDM

open scoped BigOperators
open Finset

namespace ButterflyWalsh

variable {j : ℕ}

noncomputable def spreadConnected (B : ℕ) (c u v : Fin 4)
    (ch uh vh : Bits j) : ℝ :=
  correction 0 c u v * prefixTransform B (fun i => ch i + uh i + vh i)

noncomputable def spreadForward (B : ℕ) (c u v : Fin 4)
    (ch uh vh : Bits j) : ℝ :=
  if u=0 ∧ c=v then
    4 * prefixTransform B uh * prefixTransform B (fun i => ch i + vh i)
  else 0

noncomputable def spreadBackward (B : ℕ) (c u v : Fin 4)
    (ch uh vh : Bits j) : ℝ :=
  if v=0 ∧ c=u then
    -(4 * prefixTransform B vh * prefixTransform B (fun i => ch i + uh i))
  else 0

noncomputable def spreadNumerator (B : ℕ) (c u v : Fin 4)
    (ch uh vh : Bits j) : ℝ :=
  spreadConnected B c u v ch uh vh + spreadForward B c u v ch uh vh +
    spreadBackward B c u v ch uh vh

theorem spreadConnected_bound (B : ℕ) (c u v : Fin 4) (ch uh vh : Bits j) :
    |spreadConnected B c u v ch uh vh| ≤ 8 * B := by
  unfold spreadConnected
  rw [abs_mul]
  exact mul_le_mul (correction_bound c u v) (abs_prefixTransform B _) (abs_nonneg _) (by norm_num)

theorem spreadForward_bound (B : ℕ) (c u v : Fin 4) (ch uh vh : Bits j) :
    |spreadForward B c u v ch uh vh| ≤
      if u=0 then 4*B*|prefixTransform B uh| else 0 := by
  unfold spreadForward
  split
  · rename_i h
    rw [ite_eq_left h.1, abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (4:ℝ))]
    have hb := abs_prefixTransform B (fun i => ch i + vh i)
    have h := mul_le_mul_of_nonneg_left hb
      (show 0 ≤ 4 * |prefixTransform B uh| by positivity)
    linarith
  · rw [abs_zero]
    split <;> positivity

theorem spreadBackward_bound (B : ℕ) (c u v : Fin 4) (ch uh vh : Bits j) :
    |spreadBackward B c u v ch uh vh| ≤
      if v=0 then 4*B*|prefixTransform B vh| else 0 := by
  have h := spreadForward_bound B c v u ch vh uh
  unfold spreadBackward spreadForward at *
  split <;> simp_all

private theorem bit_add_self (x : Fin 2) : x+x=0 := by
  fin_cases x <;> decide

theorem spreadNumerator_shared {B r : ℕ} (hB : B ≤ 2^r) (c : Fin 4)
    (ch uh : Bits j) (hu : ∀ i : Fin j, i.val < r → uh i = 0) :
    spreadNumerator B c 0 c ch uh ch = sharedCoefficient B c (prefixTransform B ch) := by
  have hflat := prefixTransform_flat uh hB hu
  have hc1 : (fun i => ch i + uh i + ch i) = uh := by
    funext i
    rw [add_right_comm, bit_add_self, zero_add]
  have hc2 : (fun i => ch i + ch i) = (fun _ : Fin j => 0) := funext fun i => bit_add_self (ch i)
  have hzero : prefixTransform B (fun _ : Fin j => 0) = B :=
    prefixTransform_flat _ hB (fun _ _ => rfl)
  have hadd := prefixTransform_add_flat ch uh hB hu
  unfold spreadNumerator spreadConnected spreadForward spreadBackward sharedCoefficient
  rw [hc1, hc2, hflat, hzero, hadd]
  simp only [and_self, ite_true]
  split <;> ring

end ButterflyWalsh
