import HadamardMinors

open scoped BigOperators
open Finset

namespace ButterflyWalsh

variable {j : ℕ}

noncomputable def activeHadamardGram (B : ℕ) (x y : Mode j) : ℂ :=
  ∑ b ∈ Finset.range B, ∑ s : Fin 4,
    butterflyHadamard (2+j) (joinMode x) (joinMode (s,blockDigits b j)) *
    (star (butterflyHadamard (2+j) (joinMode y) (joinMode (s,blockDigits b j))))

theorem activeHadamardGram_eq (B : ℕ) (x y : Mode j) :
    activeHadamardGram B x y = (walshBlockGram B x y : ℂ)/(2:ℂ)^(2+j) := by
  unfold activeHadamardGram walshBlockGram
  push_cast
  simp only [butterflyHadamard_join, star_div₀, Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s hs
  rw [div_mul_div_comm, ← pow_two, ← Complex.ofReal_pow,
      Real.sq_sqrt (by positivity), Complex.ofReal_pow, Complex.ofReal_ofNat]

noncomputable def hadamardCorrection (x y u v : Mode j) (b : Bits j) : ℂ :=
  (hadamardMinor x y (0,b) (1,b) + hadamardMinor x y (2,b) (3,b)) *
    star (hadamardMinor u v (0,b) (1,b) + hadamardMinor u v (2,b) (3,b)) / 2 -
  (∑ s : Fin 4, ∑ t : Fin 4, if s < t then
      hadamardMinor x y (s,b) (t,b) * star (hadamardMinor u v (s,b) (t,b)) else 0) / 4

theorem hadamardCorrection_eq (x y u v : Mode j) (b : Bits j) :
    hadamardCorrection x y u v b = (blockCorrection x y u v b : ℂ)/((2:ℂ)^(2+j))^2 := by
  unfold hadamardCorrection blockCorrection
  push_cast
  simp only [hadamardMinor_eq, Complex.star_def, map_div₀, map_add, Complex.conj_ofReal,
    map_pow, map_ofNat]
  simp_rw [← add_div, div_mul_div_comm, ← pow_two]
  have hsum :
      (∑ s : Fin 4, ∑ t : Fin 4, if s < t then
       (entryDet x y (s,b) (t,b) : ℂ) * (entryDet u v (s,b) (t,b) : ℂ) /
         ((2:ℂ)^(2+j))^2 else 0) =
      (∑ s : Fin 4, ∑ t : Fin 4, if s < t then
        (entryDet x y (s,b) (t,b) : ℂ) * (entryDet u v (s,b) (t,b) : ℂ) else 0) /
          ((2:ℂ)^(2+j))^2 := by
    simp_rw [Finset.sum_div, ite_div, zero_div]
  rw [hsum]
  push_cast [apply_ite]
  ring

noncomputable def normalizedSpread (B : ℕ) (x y u v : Mode j) : ℂ :=
  (activeHadamardGram B x u * activeHadamardGram B y v -
    activeHadamardGram B x v * activeHadamardGram B y u) / 4 +
  ∑ b ∈ Finset.range B, hadamardCorrection x y u v (blockDigits b j)

theorem normalizedSpread_eq (B : ℕ) (x y u v : Mode j) :
    normalizedSpread B x y u v =
      (spreadFromBlocks B x y u v : ℂ)/((2:ℂ)^(2+j))^2 := by
  unfold normalizedSpread spreadFromBlocks
  push_cast
  simp_rw [activeHadamardGram_eq, hadamardCorrection_eq, div_mul_div_comm, ← pow_two,
    ← Finset.sum_div]
  ring

theorem normalizedSpread_first_zero (B : ℕ) (c u v : Fin 4) (ch uh vh : Bits j) :
    normalizedSpread B (0, fun _ => 0) (c,ch) (u,uh) (v,vh) =
      (spreadNumerator B c u v ch uh vh : ℂ)/((2:ℂ)^(2+j))^2 := by
  rw [normalizedSpread_eq, spreadFromBlocks_first_zero]

end ButterflyWalsh
