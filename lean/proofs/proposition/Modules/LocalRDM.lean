import SparseSupport

open scoped BigOperators
open Finset

namespace ButterflyWalsh

def lowCharacter (a s : Fin 4) : ℤ :=
  (-1 : ℤ) ^ ((a.val % 2)*(s.val % 2) + (a.val / 2)*(s.val / 2))

def lowDet (a b s t : Fin 4) : ℤ :=
  lowCharacter a s * lowCharacter b t - lowCharacter a t * lowCharacter b s

/-- Four times the local RDM correction, before the Walsh scale. -/
def fourCorrection (a b u v : Fin 4) : ℤ :=
  2*(lowDet a b 0 1 + lowDet a b 2 3)*
    (lowDet u v 0 1 + lowDet u v 2 3) -
  (∑ s : Fin 4, ∑ t : Fin 4,
    if s < t then lowDet a b s t * lowDet u v s t else 0)

theorem fourCorrection_bound (c u v : Fin 4) :
    |fourCorrection 0 c u v| ≤ 32 := by
  fin_cases c <;> fin_cases u <;> fin_cases v <;> decide

theorem fourCorrection_diag (c : Fin 4) :
    fourCorrection 0 c 0 c = if c=0 then 0 else if c=1 then 16 else -16 := by
  fin_cases c <;> decide

noncomputable def correction (a b u v : Fin 4) : ℝ :=
  (fourCorrection a b u v : ℝ)/4

theorem correction_bound (c u v : Fin 4) : |correction 0 c u v| ≤ 8 := by
  unfold correction
  rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (4:ℝ))]
  apply (div_le_iff₀ (by norm_num : 0 < (4:ℝ))).mpr
  have h := fourCorrection_bound c u v
  exact_mod_cast h

theorem correction_diag (c : Fin 4) :
    correction 0 c 0 c = if c=0 then 0 else if c=1 then 4 else -4 := by
  unfold correction
  rw [fourCorrection_diag]
  fin_cases c <;> norm_num

end ButterflyWalsh
