import Mathlib

open Matrix Set
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

abbrev OrderedSubset (ι : Type*) (m : ℕ) := Set.powersetCard ι m

def orderedList {ι : Type*} [LinearOrder ι] {m : ℕ} (s : OrderedSubset ι m) : Fin m → ι :=
  Set.powersetCard.ofFinEmbEquiv.symm s

def compound {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] (m : ℕ)
    (A : Matrix ι κ ℂ) : Matrix (OrderedSubset ι m) (OrderedSubset κ m) ℂ :=
  fun s t => (A.submatrix (orderedList s) (orderedList t)).det

lemma compound_repr {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder ι] [LinearOrder κ]
    (m : ℕ) (A : Matrix ι κ ℂ) (s : OrderedSubset ι m) (t : OrderedSubset κ m) :
    ((Pi.basisFun ℂ ι).exteriorPower m).repr
      (exteriorPower.map m A.mulVecLin ((Pi.basisFun ℂ κ).exteriorPower m t)) s =
      compound m A s t := by
  classical
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
    exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
  unfold compound
  congr 1
  apply Matrix.ext
  intro i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, Function.comp_apply,
    Module.Basis.coord_apply, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one, Matrix.col_apply, Matrix.submatrix_apply, orderedList]

lemma compound_mul {ι κ υ : Type*} [Fintype ι] [Fintype κ] [Fintype υ]
    [LinearOrder ι] [LinearOrder κ] [LinearOrder υ] (m : ℕ)
    (A : Matrix ι κ ℂ) (B : Matrix κ υ ℂ) :
    compound m (A*B) = compound m A * compound m B := by
  classical
  apply Matrix.ext
  intro s t
  rw [Matrix.mul_apply, ← compound_repr]
  have hAB : (A*B).mulVecLin = A.mulVecLin.comp B.mulVecLin := by
    apply LinearMap.ext
    intro v
    exact (Matrix.mulVec_mulVec v A B).symm
  rw [hAB, exteriorPower.map_comp]
  let bκ := (Pi.basisFun ℂ κ).exteriorPower m
  let bυ := (Pi.basisFun ℂ υ).exteriorPower m
  let v := exteriorPower.map m B.mulVecLin (bυ t)
  have hv : (∑ j, bκ.repr v j • bκ j) = v := bκ.sum_repr v
  change ((Pi.basisFun ℂ ι).exteriorPower m).repr (exteriorPower.map m A.mulVecLin v) s = _
  conv_lhs =>
    rw [← hv, map_sum]
    simp only [map_smul]
  erw [map_sum]
  simp only [Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [show bκ.repr v j = compound m B j t from compound_repr m B j t]
  rw [show ((Pi.basisFun ℂ ι).exteriorPower m).repr
      (exteriorPower.map m A.mulVecLin (bκ j)) s = compound m A s j from compound_repr m A s j]
  exact mul_comm _ _

lemma compound_conjTranspose {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    (m : ℕ) (A : Matrix ι κ ℂ) :
    compound m Aᴴ = (compound m A)ᴴ := by
  apply Matrix.ext
  intro s t
  change ((A.submatrix (orderedList t) (orderedList s))ᴴ).det =
    star ((A.submatrix (orderedList t) (orderedList s)).det)
  exact Matrix.det_conjTranspose _

lemma compound_diagonal {ι : Type*} [LinearOrder ι] (m : ℕ) (d : ι → ℂ) :
    compound m (Matrix.diagonal d) = Matrix.diagonal
      (fun s : OrderedSubset ι m => ∏ r, d (orderedList s r)) := by
  classical
  apply Matrix.ext
  intro s t
  by_cases h : s=t
  · subst t
    rw [Matrix.diagonal_apply_eq]
    have hs : ((Matrix.diagonal d).submatrix (orderedList s) (orderedList s)) =
        Matrix.diagonal (fun r => d (orderedList s r)) := by
      apply Matrix.ext
      intro i j
      have hi : Function.Injective (orderedList s) :=
        (Set.powersetCard.ofFinEmbEquiv.symm s).injective
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
      simp only [hi.eq_iff]
    unfold compound
    rw [hs, Matrix.det_diagonal]
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨x,hxs,hxt⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne s t).mp h
    rcases (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x).mpr hxs with ⟨r,hr⟩
    unfold compound
    apply Matrix.det_eq_zero_of_row_eq_zero r
    intro c
    apply Matrix.diagonal_apply_ne
    intro he
    apply hxt
    apply (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t x).mp
    exact ⟨c,he.symm.trans hr⟩

end ButterflyVariance
