import MeanZeroProduct

open Matrix Function
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]

def rotateRows (U : Matrix ι ι ℂ) (u v : ι) (θ : ℝ) : Matrix ι ι ℂ :=
  (U.updateRow u ((Real.cos θ : ℂ) • U u - (Real.sin θ : ℂ) • U v)).updateRow v
    ((Real.sin θ : ℂ) • U u + (Real.cos θ : ℂ) • U v)

lemma det_two_rows (M : Matrix κ κ ℂ) {u v : κ} (huv : u ≠ v)
    (a b c d : ℂ) :
    ((M.updateRow u (a • M u + b • M v)).updateRow v (c • M u + d • M v)).det =
      (a*d-b*c)*M.det := by
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
  let N := M.updateRow u (a • M u + b • M v)
  have h₁ : (N.updateRow v (M u)).det = -b * M.det := by
    have hh : N.updateRow v (M u) =
        (M.updateRow v (M u)).updateRow u (a • M u + b • M v) :=
      Matrix.updateRow_comm _ huv _ _
    rw [hh, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
    have hz : ((M.updateRow v (M u)).updateRow u (M u)).det = 0 := by
      apply Matrix.det_zero_of_row_eq huv
      simp [huv.symm]
    have hswap : ((M.updateRow v (M u)).updateRow u (M v)) =
        M.submatrix (Equiv.swap u v) id := by
      apply Matrix.ext
      intro i j
      by_cases hi : i=u
      · subst i; simp
      · by_cases hj : i=v
        · subst i; simp [huv.symm]
        · simp [hi, hj, Equiv.swap_apply_of_ne_of_ne]
    rw [hz, hswap, Matrix.det_permute, Equiv.Perm.sign_swap huv]
    simp
  have h₂ : (N.updateRow v (M v)).det = a * M.det := by
    have hh : N.updateRow v (M v) = N := by
      apply Matrix.ext
      intro i j
      by_cases hi : i=v
      · subst i; simp [N, huv.symm]
      · simp [hi]
    rw [hh]
    unfold N
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
      Matrix.updateRow_eq_self, Matrix.det_updateRow_eq_zero huv.symm, mul_zero, add_zero]
  change c * (N.updateRow v (M u)).det + d * (N.updateRow v (M v)).det = _
  rw [h₁, h₂]
  ring

lemma rotateMinor_both (U : Matrix ι ι ℂ) {u v : ι} (huv : u ≠ v)
    (row col : κ → ι) (i j : κ) (hi : row i = u) (hj : row j = v)
    (hr : Function.Injective row) (θ : ℝ) :
    ((rotateRows U u v θ).submatrix row col).det = (U.submatrix row col).det := by
  have hij : i ≠ j := fun h => huv (hi.symm.trans (h ▸ hj))
  let M := U.submatrix row col
  have hh : (rotateRows U u v θ).submatrix row col =
      (M.updateRow i ((Real.cos θ : ℂ) • M i + (-(Real.sin θ : ℂ)) • M j)).updateRow j
        ((Real.sin θ : ℂ) • M i + (Real.cos θ : ℂ) • M j) := by
    apply Matrix.ext
    intro r c
    by_cases hri : r=i
    · subst r
      simp [rotateRows, hi, hj, hij, huv, M, sub_eq_add_neg, Pi.smul_apply]
    · by_cases hrj : r=j
      · subst r
        simp [rotateRows, hi, hj, M, Pi.smul_apply]
      · have hu : row r ≠ u := fun h => hri (hr (h.trans hi.symm))
        have hv : row r ≠ v := fun h => hrj (hr (h.trans hj.symm))
        simp [rotateRows, hri, hrj, hu, hv, M]
  rw [hh, det_two_rows M hij]
  have hθ : (Real.cos θ : ℂ)^2 + (Real.sin θ : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  rw [show (Real.cos θ : ℂ) * Real.cos θ - (-(Real.sin θ : ℂ)) * Real.sin θ =
    (Real.cos θ : ℂ)^2 + (Real.sin θ : ℂ)^2 by ring, hθ, one_mul]

lemma rotateMinor_left (U : Matrix ι ι ℂ) {u v : ι} (huv : u ≠ v)
    (row col : κ → ι) (i : κ) (hi : row i = u) (hv : v ∉ Set.range row)
    (hr : Function.Injective row) (θ : ℝ) :
    ((rotateRows U u v θ).submatrix row col).det =
      (Real.cos θ : ℂ) * (U.submatrix row col).det -
      (Real.sin θ : ℂ) * ((U.submatrix row col).updateRow i (fun c => U v (col c))).det := by
  let M := U.submatrix row col
  have hh : (rotateRows U u v θ).submatrix row col =
      M.updateRow i ((Real.cos θ : ℂ) • M i + (-(Real.sin θ : ℂ)) • (fun c => U v (col c))) := by
    apply Matrix.ext
    intro r c
    by_cases hh : r=i
    · subst r; simp [rotateRows, hi, huv, M, sub_eq_add_neg, Pi.smul_apply]
    · have hu : row r ≠ u := fun h => hh (hr (h.trans hi.symm))
      have hv' : row r ≠ v := fun h => hv ⟨r,h⟩
      simp [rotateRows, hh, hu, hv', M]
  rw [hh, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  ring

lemma rotateMinor_right (U : Matrix ι ι ℂ) {u v : ι} (_huv : u ≠ v)
    (row col : κ → ι) (j : κ) (hj : row j = v) (hu : u ∉ Set.range row)
    (hr : Function.Injective row) (θ : ℝ) :
    ((rotateRows U u v θ).submatrix row col).det =
      (Real.cos θ : ℂ) * (U.submatrix row col).det +
      (Real.sin θ : ℂ) * ((U.submatrix row col).updateRow j (fun c => U u (col c))).det := by
  let M := U.submatrix row col
  have hh : (rotateRows U u v θ).submatrix row col =
      M.updateRow j ((Real.cos θ : ℂ) • M j + (Real.sin θ : ℂ) • (fun c => U u (col c))) := by
    apply Matrix.ext
    intro r c
    by_cases h : r=j
    · subst r
      simp [rotateRows, hj, M, Pi.smul_apply, add_comm]
    · have hv : row r ≠ v := fun h' => h (hr (h'.trans hj.symm))
      have hu' : row r ≠ u := fun h' => hu ⟨r,h'⟩
      simp [rotateRows, h, hu', hv, M]
  rw [hh, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

omit [Fintype κ] [DecidableEq κ] in
lemma rotateMinor_neither (U : Matrix ι ι ℂ) {u v : ι}
    (row col : κ → ι) (hu : u ∉ Set.range row) (hv : v ∉ Set.range row) (θ : ℝ) :
    (rotateRows U u v θ).submatrix row col = U.submatrix row col := by
  apply Matrix.ext
  intro r c
  have hu' : row r ≠ u := fun h => hu ⟨r,h⟩
  have hv' : row r ≠ v := fun h => hv ⟨r,h⟩
  simp [rotateRows, hu', hv']

end ButterflyVariance
