import Mathlib

open Matrix Finset
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inclusion-exclusion extracts the mixed contribution of two rank-one updates. -/
def mixedDet (d x y z w : ι → ℂ) : ℂ :=
  (diagonal d + vecMulVec x y + vecMulVec z w).det -
    (diagonal d + vecMulVec x y).det -
    (diagonal d + vecMulVec z w).det + (diagonal d).det

def mixedPairSum (d x y z w : ι → ℂ) : ℂ :=
  ∑ r, ∑ s, if r = s then 0 else
      (∏ t ∈ (univ.erase r).erase s, d t) * y r * w s * (x r*z s-z r*x s)

lemma det_diag_add_two {d : ι → ℂ} (hd : ∀ i, d i ≠ 0)
    (x y z w : ι → ℂ) :
    (diagonal d + vecMulVec x y + vecMulVec z w).det =
      (∏ i, d i) * ((1 + ∑ i, y i * x i / d i) *
        (1 + ∑ i, w i * z i / d i) -
          (∑ i, y i * z i / d i) * (∑ i, w i * x i / d i)) := by
  let U : Matrix ι (Fin 2) ℂ := fun i j => if j = 0 then x i / d i else z i / d i
  let V : Matrix (Fin 2) ι ℂ := fun j i => if j = 0 then y i else w i
  have he : diagonal d + vecMulVec x y + vecMulVec z w =
      diagonal d * (1 + U * V) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_mul]
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [
      U, V, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    by_cases hij : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      field_simp [hd i]
      ring
    · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij, zero_add]
      field_simp [hd i]
  rw [he, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_one_add_mul_comm,
    Matrix.det_fin_two]
  congr 1
  have h (r s : Fin 2) : (V * U) r s = ∑ i,
      (if r = 0 then y i else w i) * (if s = 0 then x i else z i) / d i := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [U,V]
    by_cases hr : r=0 <;> by_cases hs : s=0 <;> simp [hr,hs] <;> ring
  simp only [Matrix.add_apply, h, Matrix.one_apply, ite_true,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ite_false,
    zero_add]

lemma mixedDet_of_nonzero {d : ι → ℂ} (hd : ∀ i, d i ≠ 0)
    (x y z w : ι → ℂ) :
    mixedDet d x y z w = mixedPairSum d x y z w := by
  unfold mixedDet
  have h1 : (diagonal d + vecMulVec x y).det =
      (∏ i,d i)*(1+∑ i,y i*x i/d i) := by
    have h := det_diag_add_two hd x y (0 : ι → ℂ) 0
    have hz : (vecMulVec (0 : ι → ℂ) 0 : Matrix ι ι ℂ) = 0 := by ext; simp
    simpa [hz] using h
  have h2 : (diagonal d + vecMulVec z w).det =
      (∏ i,d i)*(1+∑ i,w i*z i/d i) := by
    have h := det_diag_add_two hd (0 : ι → ℂ) 0 z w
    have hz : (vecMulVec (0 : ι → ℂ) 0 : Matrix ι ι ℂ) = 0 := by ext; simp
    simpa [hz] using h
  rw [det_diag_add_two hd, h1, h2, Matrix.det_diagonal]
  have hh : (∏ i,d i) * ((1 + ∑ i,y i*x i/d i)*(1+∑ i,w i*z i/d i) -
      (∑ i,y i*z i/d i)*(∑ i,w i*x i/d i)) -
      (∏ i,d i)*(1+∑ i,y i*x i/d i) -
      (∏ i,d i)*(1+∑ i,w i*z i/d i) + (∏ i,d i) =
      (∏ i,d i) * ((∑ i,y i*x i/d i)*(∑ i,w i*z i/d i) -
        (∑ i,y i*z i/d i)*(∑ i,w i*x i/d i)) := by ring
  rw [hh]
  unfold mixedPairSum
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  by_cases hrs : r = s
  · subst s
    rw [ite_eq_left rfl]
    ring
  · rw [ite_eq_right hrs]
    have hp : (∏ t,d t) = (∏ t ∈ (univ.erase r).erase s, d t)*d s*d r := by
      rw [Finset.prod_erase_mul _ _ (mem_erase.mpr ⟨Ne.symm hrs,mem_univ s⟩),
        Finset.prod_erase_mul _ _ (mem_univ r)]
    rw [hp]
    field_simp [hd r, hd s]


theorem mixedDet_eq_pairs (d x y z w : ι → ℂ) :
    mixedDet d x y z w = mixedPairSum d x y z w := by
  let S : Set (ι → ℂ) := {u | ∀ i, u i ≠ 0}
  have hd : Dense S := by
    have hs : S = Set.pi Set.univ (fun _ : ι => ({0}ᶜ : Set ℂ)) := by
      ext u
      simp [S]
    rw [hs]
    apply dense_pi
    intro i _
    exact dense_compl_singleton 0
  have hf : Continuous (fun d : ι → ℂ => mixedDet d x y z w) := by
    unfold mixedDet
    fun_prop
  have hg : Continuous (fun d : ι → ℂ => mixedPairSum d x y z w) := by
    unfold mixedPairSum
    apply continuous_finsetSum
    intro r _
    apply continuous_finsetSum
    intro s _
    split
    · exact continuous_const
    · fun_prop
  let T : Set (ι → ℂ) := {d | mixedDet d x y z w = mixedPairSum d x y z w}
  have ht : IsClosed T := isClosed_eq hf hg
  have hs : S ⊆ T := fun u hu => mixedDet_of_nonzero hu x y z w
  have hcl : closure S ⊆ T := closure_minimal hs ht
  rw [hd.closure_eq] at hcl
  exact hcl (Set.mem_univ d)

end ButterflyVariance
