import SelectedGram

open Matrix Finset Function
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def pairMinor (u v : ι → ℂ) (r s : ι) : ℂ :=
  u r * v s - v r * u s

lemma symmetrize_mixedPairSum (d x y z w : ι → ℂ) :
    mixedPairSum d x y z w =
      ∑ r, ∑ s, if r < s then
        (∏ t ∈ (univ.erase r).erase s, d t) * pairMinor x z r s * pairMinor y w r s
      else 0 := by
  classical
  let f (r s : ι) : ℂ := (∏ t ∈ (univ.erase r).erase s, d t) * y r * w s * (x r*z s-z r*x s)
  have hsplit (r s : ι) : (if r=s then 0 else f r s) =
      (if r<s then f r s else 0) + (if s<r then f r s else 0) := by
    rcases lt_trichotomy r s with h|h|h
    · simp [h,h.ne,h.not_gt]
    · subst s; simp
    · simp [h,h.ne.symm,h.not_gt]
  unfold mixedPairSum
  change ∑ r, ∑ s, (if r=s then 0 else f r s) = _
  simp only [hsplit, Finset.sum_add_distrib]
  rw [show (∑ r, ∑ s, if s<r then f r s else 0) =
      ∑ r, ∑ s, if r<s then f s r else 0 from Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : r<s
  · simp only [ite_eq_left h]
    unfold f pairMinor
    have hs : ((univ : Finset ι).erase s).erase r = (univ.erase r).erase s := by
      ext t
      simp only [mem_erase, mem_univ, and_true]
      tauto
    rw [hs]
    ring
  · simp [h]

variable {levels blocks : ℕ}

def selectedMinor (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (a : Fin blocks → Fin 2) (i j : ButterflyMode levels)
    (r s : Fin (2*blocks)) : ℂ :=
  pairMinor (rowCoordinates fit U a i) (rowCoordinates fit U a j) r s

theorem frozenLoss_pairs (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (hU : Uᴴ*U=1) {i j : ButterflyMode levels} (hij : i ≠ j) :
    (butterflyLoss fit U i j : ℂ) =
      (∑ a : Fin blocks → Fin 2, ∑ b : Fin blocks → Fin 2,
        ∑ r : Fin (2*blocks), ∑ s : Fin (2*blocks), if r < s then
          (∏ t ∈ (univ.erase r).erase s, matchingDiagonal a b t) *
          star (selectedMinor fit U a i j r s) * selectedMinor fit U b i j r s
        else 0) / (2:ℂ)^blocks := by
  rw [frozenLoss_gram]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [readoutGram_mixed fit U hU hij, symmetrize_mixedPairSum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : r<s
  · simp only [ite_eq_left h, selectedMinor, pairMinor, star_sub, star_mul]
    ring
  · simp [h]

end ButterflyVariance
