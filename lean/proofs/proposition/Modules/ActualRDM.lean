import KernelDecomposition

open Matrix Finset
open scoped BigOperators
noncomputable section
namespace ButterflyVariance
open ButterflyWalsh

variable {j blocks : ℕ}

lemma activeGram_hadamard (fit : 4*blocks ≤ 2^(2+j)) (x y : ButterflyWalsh.Mode j) :
    activeGram fit (butterflyHadamard (2+j)) (joinMode x) (joinMode y) =
      activeHadamardGram blocks x y := by
  unfold activeGram activeHadamardGram
  simp_rw [localMode_join]
  let F (b : ℕ) := ∑ s : Fin 4,
    butterflyHadamard (2+j) (joinMode x) (joinMode (s,blockDigits b j)) *
      star (butterflyHadamard (2+j) (joinMode y) (joinMode (s,blockDigits b j)))
  exact Fin.sum_univ_eq_sum_range F blocks

lemma blockCorrection_hadamard (fit : 4*blocks ≤ 2^(2+j))
    (x y u v : ButterflyWalsh.Mode j) (b : Fin blocks) :
    coherenceKernel fit (butterflyHadamard (2+j)) b (joinMode x,joinMode y) (joinMode u,joinMode v) -
      strictBlockKernel fit (butterflyHadamard (2+j)) b (joinMode x,joinMode y) (joinMode u,joinMode v)/4 =
      hadamardCorrection x y u v (blockDigits b.val j) := by
  have he (s t : Fin 4) :
      outerKernel (localMinorVector fit (butterflyHadamard (2+j)) b b s t)
        (joinMode x,joinMode y) (joinMode u,joinMode v) =
        hadamardMinor x y (s,blockDigits b.val j) (t,blockDigits b.val j) *
          star (hadamardMinor u v (s,blockDigits b.val j) (t,blockDigits b.val j)) := by
    unfold outerKernel
    rw [localMinor_join, localMinor_join]
  unfold coherenceKernel strictBlockKernel hadamardCorrection
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have hcoh : outerKernel
      (localMinorVector fit (butterflyHadamard (2+j)) b b 0 1 +
        localMinorVector fit (butterflyHadamard (2+j)) b b 2 3)
      (joinMode x,joinMode y) (joinMode u,joinMode v) =
      (hadamardMinor x y (0,blockDigits b.val j) (1,blockDigits b.val j) +
        hadamardMinor x y (2,blockDigits b.val j) (3,blockDigits b.val j)) *
      star (hadamardMinor u v (0,blockDigits b.val j) (1,blockDigits b.val j) +
        hadamardMinor u v (2,blockDigits b.val j) (3,blockDigits b.val j)) := by
    unfold outerKernel
    simp only [Pi.add_apply, localMinor_join]
  rw [hcoh]
  have hs (s t : Fin 4) :
      (if s<t then
        outerKernel (localMinorVector fit (butterflyHadamard (2+j)) b b s t) else 0)
        (joinMode x,joinMode y) (joinMode u,joinMode v) =
        if s<t then
          hadamardMinor x y (s,blockDigits b.val j) (t,blockDigits b.val j) *
            star (hadamardMinor u v (s,blockDigits b.val j) (t,blockDigits b.val j))
        else 0 := by
    by_cases h : s<t
    · simp only [ite_eq_left h]
      exact he s t
    · simp [h]
  simp_rw [hs]
  ring

theorem blockKernel_hadamard (fit : 4*blocks ≤ 2^(2+j))
    (x y u v : ButterflyWalsh.Mode j) :
    blockKernel fit (butterflyHadamard (2+j)) (joinMode x,joinMode y) (joinMode u,joinMode v) =
      normalizedSpread blocks x y u v := by
  rw [blockKernel_decomp]
  simp only [activeGram_hadamard]
  simp_rw [blockCorrection_hadamard]
  unfold normalizedSpread
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun b => hadamardCorrection x y u v (blockDigits b j)) blocks

end ButterflyVariance
