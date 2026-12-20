import FrozenGram
import MixedDeterminant

open Matrix Finset Function
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

variable {levels blocks : ℕ}

def slotBlock (s : Fin (2*blocks)) : Fin blocks :=
  ⟨s.val/2, by have h := s.isLt; omega⟩

lemma blockMode_eq_iff (fit : 4*blocks ≤ 2^levels)
    (a b : Fin blocks → Fin 2) (r s : Fin (2*blocks)) :
    butterflyBlockMode fit a r = butterflyBlockMode fit b s ↔
      r = s ∧ a (slotBlock r) = b (slotBlock s) := by
  have hr := r.isLt
  have hs := s.isLt
  have ha := (a (slotBlock r)).isLt
  have hb := (b (slotBlock s)).isLt
  constructor
  · intro h
    have he := congrArg Fin.val h
    change 4*(r.val/2) + 2*(a (slotBlock r)).val + r.val%2 =
      4*(s.val/2) + 2*(b (slotBlock s)).val + s.val%2 at he
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨rfl,h⟩
    apply Fin.ext
    change 4*(r.val/2) + 2*(a (slotBlock r)).val + r.val%2 =
      4*(r.val/2) + 2*(b (slotBlock r)).val + r.val%2
    rw [h]

def matchingDiagonal (a b : Fin blocks → Fin 2) (r : Fin (2*blocks)) : ℂ :=
  if a (slotBlock r) = b (slotBlock r) then 1 else 0

lemma selected_gram (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (hU : Uᴴ * U = 1) (a b : Fin blocks → Fin 2) :
    (selectedColumns fit U a)ᴴ * selectedColumns fit U b =
      diagonal (matchingDiagonal a b) := by
  classical
  apply Matrix.ext
  intro r s
  let x := finFunctionFinEquiv.symm (butterflyBlockMode fit a r)
  let y := finFunctionFinEquiv.symm (butterflyBlockMode fit b s)
  have h := congrArg (fun A : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ => A x y) hU
  have hs : ((selectedColumns fit U a)ᴴ * selectedColumns fit U b) r s = (Uᴴ * U) x y := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, selectedColumns]
    exact finFunctionFinEquiv.symm.sum_comp (fun z => star (U z x) * U z y)
  rw [hs, h, Matrix.one_apply, Matrix.diagonal_apply]
  have hxy : x=y ↔ r=s ∧ a (slotBlock r)=b (slotBlock s) :=
    finFunctionFinEquiv.symm.injective.eq_iff.trans (blockMode_eq_iff fit a b r s)
  by_cases hrs : r=s
  · subst s
    simp [matchingDiagonal, hxy]
  · simp [hrs, hxy]

def rowCoordinates (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (a : Fin blocks → Fin 2) (i : ButterflyMode levels) :
    Fin (2*blocks) → ℂ := fun s => U i (finFunctionFinEquiv.symm (butterflyBlockMode fit a s))

lemma selected_weighted_gram (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (hU : Uᴴ*U=1) {i j : ButterflyMode levels} (hij : i ≠ j)
    (a b : Fin blocks → Fin 2) (e f : Bool) :
    ((selectedColumns fit U a)ᴴ * diagonal
      (doubleWeight (finFunctionFinEquiv i) (finFunctionFinEquiv j) e f)) *
        selectedColumns fit U b =
      diagonal (matchingDiagonal a b) +
      (if e then 1 else 0 : ℂ) • vecMulVec (fun r => star (rowCoordinates fit U a i r))
        (rowCoordinates fit U b i) +
      (if f then 1 else 0 : ℂ) • vecMulVec (fun r => star (rowCoordinates fit U a j r))
        (rowCoordinates fit U b j) := by
  classical
  let A := selectedColumns fit U a
  let B := selectedColumns fit U b
  let p := finFunctionFinEquiv i
  let q := finFunctionFinEquiv j
  have hpq : p ≠ q := finFunctionFinEquiv.injective.ne hij
  have hw (x : Fin (2^levels)) :
      doubleWeight p q e f x = 1 +
        (if x = p then (if e then 1 else 0 : ℂ) else 0) +
        (if x = q then (if f then 1 else 0 : ℂ) else 0) := by
    by_cases hx : x=p
    · subst x; cases e <;> cases f <;> norm_num [doubleWeight, weight, hpq]
    · by_cases hy : x=q
      · subst x; cases e <;> cases f <;> norm_num [doubleWeight, weight, hx]
      · cases e <;> cases f <;> simp [doubleWeight, weight, hx, hy]
  have hweight : diagonal (doubleWeight p q e f) =
      1 + diagonal (fun x => if x=p then (if e then 1 else 0 : ℂ) else 0) +
      diagonal (fun x => if x=q then (if f then 1 else 0 : ℂ) else 0) := by
    apply Matrix.ext
    intro r s
    by_cases h : r=s
    · subst s
      simpa only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.one_apply_eq] using hw r
    · simp [Matrix.diagonal_apply_ne, h, Matrix.one_apply_ne]
  have hone (k : ButterflyMode levels) (z : ℂ) :
      (Aᴴ * diagonal (fun x => if x=finFunctionFinEquiv k then z else 0))*B =
        z • vecMulVec (fun r => star (rowCoordinates fit U a k r))
          (rowCoordinates fit U b k) := by
    apply Matrix.ext
    intro r s
    rw [Matrix.mul_apply]
    have hsum (x : Fin (2^levels)) : (Aᴴ * diagonal
        (fun y => if y=finFunctionFinEquiv k then z else 0)) r x * B x s =
        if x=finFunctionFinEquiv k then
          z * (star (rowCoordinates fit U a k r) * rowCoordinates fit U b k s)
          else 0 := by
      rw [Matrix.mul_diagonal]
      by_cases hx : x = finFunctionFinEquiv k
      · subst x
        simp only [ite_true, Matrix.conjTranspose_apply, A,B,selectedColumns,
          finFunctionFinEquiv.symm_apply_apply, rowCoordinates]
        ring
      · simp [hx]
    simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  change (Aᴴ * diagonal (doubleWeight p q e f)) * B = _
  rw [hweight]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  rw [selected_gram fit U hU a b]
  rw [hone i _, hone j _]

lemma readoutGram_mixed (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (hU : Uᴴ*U=1) {i j : ButterflyMode levels} (hij : i ≠ j)
    (a b : Fin blocks → Fin 2) :
    readoutGram fit U i j a b true true - readoutGram fit U i j a b true false -
      readoutGram fit U i j a b false true + readoutGram fit U i j a b false false =
      mixedPairSum (matchingDiagonal a b)
        (fun r => star (rowCoordinates fit U a i r)) (rowCoordinates fit U b i)
        (fun r => star (rowCoordinates fit U a j r)) (rowCoordinates fit U b j) := by
  unfold readoutGram
  simp_rw [selected_weighted_gram fit U hU hij]
  simpa only [mixedDet, Bool.false_eq_true, ite_false, ite_true, zero_smul, one_smul, add_zero] using
    mixedDet_eq_pairs (matchingDiagonal a b)
      (fun r => star (rowCoordinates fit U a i r)) (rowCoordinates fit U b i)
      (fun r => star (rowCoordinates fit U a j r)) (rowCoordinates fit U b j)

end ButterflyVariance
