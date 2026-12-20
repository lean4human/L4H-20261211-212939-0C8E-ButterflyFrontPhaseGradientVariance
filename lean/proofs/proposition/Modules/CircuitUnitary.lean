import RotationOrthonormal
import WalshParseval

open Matrix Finset
open scoped BigOperators

namespace ButterflyWalsh

variable {K : ℕ}

theorem rotation_unitary (angles : ButterflyAngles K) (s : Fin K) :
    butterflyRotation angles s ∈ Matrix.unitaryGroup (ButterflyMode K) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change butterflyRotation angles s * (butterflyRotation angles s)ᴴ = 1
  classical
  apply Matrix.ext
  intro r u
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply]
  by_cases he : r=u
  · subst u
    rw [ite_eq_left (show r = r from rfl)]
    have hs := rotation_row_sum angles s r
    simp only [Complex.star_def]
    simp_rw [Complex.mul_conj]
    rw [← Complex.ofReal_sum, hs,Complex.ofReal_one]
  · rw [ite_eq_right he]
    exact rotation_row_orthogonal angles s r u he

theorem diagonal_unitary (f : ButterflyMode K → ℝ) :
    butterflyDiagonal f ∈ Matrix.unitaryGroup (ButterflyMode K) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change butterflyDiagonal f * (butterflyDiagonal f)ᴴ = 1
  rw [butterflyDiagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i=j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    change (Circle.exp (-f i) : ℂ) * star (Circle.exp (-f i) : ℂ) = 1
    rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, hij]

end ButterflyWalsh
