import PairKernel
import NormalizedSpread

open Matrix Finset
open scoped BigOperators
noncomputable section
namespace ButterflyVariance
open ButterflyWalsh

variable {j blocks : ℕ}

def localMinorVector (fit : 4*blocks ≤ 2^levels)
    (H : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (b c : Fin blocks) (e f : Fin 4) : ButterflyMode levels × ButterflyMode levels → ℂ :=
  minorVector H (localMode fit b e) (localMode fit c f)

def blockKernel (fit : 4*blocks ≤ 2^levels)
    (H : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ) :
    (ButterflyMode levels × ButterflyMode levels) →
      (ButterflyMode levels × ButterflyMode levels) → ℂ :=
  (∑ b : Fin blocks, (1/2 : ℂ) • outerKernel
    (localMinorVector fit H b b 0 1 + localMinorVector fit H b b 2 3)) +
  ∑ b : Fin blocks, ∑ c : Fin blocks, if b<c then
    (1/4 : ℂ) • ∑ e : Fin 4, ∑ f : Fin 4, outerKernel (localMinorVector fit H b c e f)
    else 0

lemma pairContract_zero (z : ι × ι → ℂ) [Fintype ι] :
    pairContract z 0 = 0 := by simp [pairContract]

theorem frozenLoss_contract_blocks {levels : ℕ} (fit : 4*blocks ≤ 2^levels)
    (W H : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (hU : (W*H)ᴴ*(W*H)=1) {i j : ButterflyMode levels} (hij : i ≠ j) :
    (butterflyLoss fit (W*H) i j : ℂ) =
      pairContract (fun p => twoMinor W i j p.1 p.2) (blockKernel fit H) := by
  rw [frozenLoss_blocks fit _ hU hij]
  unfold blockKernel
  rw [pairContract_add]
  simp only [pairContract_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro b _
    rw [pairContract_scale, pairContract_outer, pairApply_add]
    simp_rw [localMinorVector, pairApply_minor]
    unfold coherentBlockLoss localPair twoMinor
    ring
  · apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    split
    · rw [pairContract_scale]
      simp only [pairContract_sum, pairContract_outer, localMinorVector, pairApply_minor]
      unfold distinctBlockLoss
      have hs (e f : Fin 4) : star (localPair fit (W*H) i j b c e f) *
          localPair fit (W*H) i j b c e f = twoMinor (W*H) i j (localMode fit b e) (localMode fit c f) *
            star (twoMinor (W*H) i j (localMode fit b e) (localMode fit c f)) := by
        unfold localPair twoMinor
        ring
      simp_rw [hs]
      ring
    · rw [pairContract_zero]

lemma localMode_join (fit : 4*blocks ≤ 2^(2+j)) (b : Fin blocks) (s : Fin 4) :
    localMode fit b s = joinMode (s,blockDigits b.val j) := by
  apply finFunctionFinEquiv.injective
  apply Fin.ext
  rw [joinMode_value]
  have hb : b.val < 2^j := by
    have hb := b.isLt
    rw [pow_add] at fit
    norm_num at fit
    omega
  have hv : (finFunctionFinEquiv (blockDigits b.val j)).val = b.val := by
    unfold blockDigits
    rw [Equiv.apply_symm_apply]
    simp [Nat.mod_eq_of_lt hb]
  rw [hv]
  unfold localMode
  rw [Equiv.apply_symm_apply]
  simp
  omega

lemma localMinor_join (fit : 4*blocks ≤ 2^(2+j)) (x y : Mode j)
    (b c : Fin blocks) (e f : Fin 4) :
    localMinorVector fit (butterflyHadamard (2+j)) b c e f (joinMode x, joinMode y) =
      hadamardMinor x y (e,blockDigits b.val j) (f,blockDigits c.val j) := by
  unfold localMinorVector minorVector twoMinor hadamardMinor
  rw [localMode_join,localMode_join]
  ring

end ButterflyVariance
