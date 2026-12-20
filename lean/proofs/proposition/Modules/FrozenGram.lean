import OccupationGram

open Matrix Function
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

variable {levels blocks : ℕ}

def selectedColumns (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (choices : Fin blocks → Fin 2) : Matrix (Fin (2^levels)) (Fin (2*blocks)) ℂ :=
  fun r c => U (finFunctionFinEquiv.symm r)
    (finFunctionFinEquiv.symm (butterflyBlockMode fit choices c))

def readoutGram (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (i j : ButterflyMode levels) (a b : Fin blocks → Fin 2) (e f : Bool) : ℂ :=
  (((selectedColumns fit U a)ᴴ *
    Matrix.diagonal (doubleWeight (finFunctionFinEquiv i) (finFunctionFinEquiv j) e f)) *
    selectedColumns fit U b).det

lemma amplitude_eq_colMinor_sum (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (o : ButterflyOccupation levels blocks) :
    butterflyAmplitude fit U o =
      (∑ a : Fin blocks → Fin 2,
        colMinor (selectedColumns fit U a) (occupationEquiv (2^levels) (2*blocks) o)) /
        (Real.sqrt ((2:ℝ)^blocks) : ℂ) := by
  unfold butterflyAmplitude
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  unfold colMinor
  rw [orderedList_occupation]
  rfl

lemma lossComplex_eq_occupation_sum (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (i j : ButterflyMode levels) :
    (butterflyLoss fit U i j : ℂ) =
      (∑ s : OrderedSubset (Fin (2^levels)) (2*blocks),
        if finFunctionFinEquiv i ∈ s.val ∧ finFunctionFinEquiv j ∈ s.val then
          star (∑ a : Fin blocks → Fin 2, colMinor (selectedColumns fit U a) s) *
            (∑ b : Fin blocks → Fin 2, colMinor (selectedColumns fit U b) s)
        else 0) / (2:ℂ)^blocks := by
  classical
  unfold butterflyLoss
  simp only [Complex.ofReal_sum]
  rw [Finset.sum_div]
  refine Fintype.sum_equiv (occupationEquiv (2^levels) (2*blocks)) _ _ ?_
  intro o
  have hi := occupationEquiv_mem o (finFunctionFinEquiv i)
  have hj := occupationEquiv_mem o (finFunctionFinEquiv j)
  change (_ ∈ (occupationEquiv _ _ o).val ↔ _) at hi hj
  by_cases hm : finFunctionFinEquiv i ∈ Set.range o.1 ∧ finFunctionFinEquiv j ∈ Set.range o.1
  · have hm' : finFunctionFinEquiv i ∈ (occupationEquiv _ _ o).val ∧
        finFunctionFinEquiv j ∈ (occupationEquiv _ _ o).val := ⟨hi.mpr hm.1,hj.mpr hm.2⟩
    rw [ite_eq_left hm, ite_eq_left hm']
    rw [amplitude_eq_colMinor_sum, Complex.normSq_div, Complex.normSq_ofReal,
      ← pow_two, Real.sq_sqrt (by positivity), Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    have eq (z : ℂ) : (Complex.normSq z : ℂ) = star z * z := by
      rw [mul_comm]
      exact (Complex.mul_conj z).symm
    rw [eq]
  · have hm' : ¬ (finFunctionFinEquiv i ∈ (occupationEquiv _ _ o).val ∧
        finFunctionFinEquiv j ∈ (occupationEquiv _ _ o).val) :=
      fun hh => hm ⟨hi.mp hh.1,hj.mp hh.2⟩
    rw [ite_eq_right hm, ite_eq_right hm']
    simp

theorem frozenLoss_gram (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (i j : ButterflyMode levels) :
    (butterflyLoss fit U i j : ℂ) =
      (∑ a : Fin blocks → Fin 2, ∑ b : Fin blocks → Fin 2, (
        readoutGram fit U i j a b true true - readoutGram fit U i j a b true false -
          readoutGram fit U i j a b false true + readoutGram fit U i j a b false false)) /
        (2:ℂ)^blocks := by
  classical
  rw [lossComplex_eq_occupation_sum]
  congr 1
  have he (a b : Fin blocks → Fin 2) :
      readoutGram fit U i j a b true true - readoutGram fit U i j a b true false -
        readoutGram fit U i j a b false true + readoutGram fit U i j a b false false =
       ∑ s : OrderedSubset (Fin (2^levels)) (2*blocks),
        if finFunctionFinEquiv i ∈ s.val ∧ finFunctionFinEquiv j ∈ s.val then
          star (colMinor (selectedColumns fit U a) s) * colMinor (selectedColumns fit U b) s
        else 0 :=
    doubleWeight_inclusion_exclusion (selectedColumns fit U a) (selectedColumns fit U b)
      (finFunctionFinEquiv i) (finFunctionFinEquiv j)
  simp_rw [he]
  have hswap : (∑ a : Fin blocks → Fin 2, ∑ b : Fin blocks → Fin 2,
      ∑ s : OrderedSubset (Fin (2^levels)) (2*blocks),
        if finFunctionFinEquiv i ∈ s.val ∧ finFunctionFinEquiv j ∈ s.val then
          star (colMinor (selectedColumns fit U a) s) * colMinor (selectedColumns fit U b) s
        else 0) = ∑ s : OrderedSubset (Fin (2^levels)) (2*blocks),
      ∑ a : Fin blocks → Fin 2, ∑ b : Fin blocks → Fin 2,
        if finFunctionFinEquiv i ∈ s.val ∧ finFunctionFinEquiv j ∈ s.val then
          star (colMinor (selectedColumns fit U a) s) * colMinor (selectedColumns fit U b) s
        else 0 := by
    calc
      _ = ∑ a : Fin blocks → Fin 2, ∑ s : OrderedSubset (Fin (2^levels)) (2*blocks),
          ∑ b : Fin blocks → Fin 2,
          if finFunctionFinEquiv i ∈ s.val ∧ finFunctionFinEquiv j ∈ s.val then
            star (colMinor (selectedColumns fit U a) s) * colMinor (selectedColumns fit U b) s
          else 0 := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [hswap]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : finFunctionFinEquiv i ∈ s.val ∧ finFunctionFinEquiv j ∈ s.val
  · simp only [ite_eq_left h, star_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  · simp only [ite_eq_right h, Finset.sum_const_zero]

end ButterflyVariance
