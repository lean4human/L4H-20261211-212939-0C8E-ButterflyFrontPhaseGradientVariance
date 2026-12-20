import RDMCharacters

open scoped BigOperators
open Finset

namespace ButterflyWalsh

variable {j : ℕ}

noncomputable def entryDet (x y s t : Mode j) : ℝ :=
  walshEntry x s * walshEntry y t - walshEntry x t * walshEntry y s

theorem entryDet_same_block (x y : Mode j) (s t : Fin 4) (b : Bits j) :
    entryDet x y (s,b) (t,b) =
      (lowDet x.1 y.1 s t : ℝ) * character b (fun i => x.2 i + y.2 i) := by
  unfold entryDet walshEntry lowDet
  push_cast
  rw [character_add]
  ring

noncomputable def blockCorrection (x y u v : Mode j) (b : Bits j) : ℝ :=
  (entryDet x y (0,b) (1,b) + entryDet x y (2,b) (3,b)) *
    (entryDet u v (0,b) (1,b) + entryDet u v (2,b) (3,b)) / 2 -
  (∑ s : Fin 4, ∑ t : Fin 4, if s < t then
     entryDet x y (s,b) (t,b) * entryDet u v (s,b) (t,b) else 0) / 4

theorem blockCorrection_eq (x y u v : Mode j) (b : Bits j) :
    blockCorrection x y u v b =
      correction x.1 y.1 u.1 v.1 *
        character b (fun i => x.2 i + y.2 i + u.2 i + v.2 i) := by
  unfold blockCorrection correction fourCorrection
  simp_rw [entryDet_same_block]
  push_cast
  have hc : character b (fun i => x.2 i + y.2 i + u.2 i + v.2 i) =
      character b (fun i => x.2 i + y.2 i) *
        character b (fun i => u.2 i + v.2 i) := by
    rw [show (fun i => x.2 i + y.2 i + u.2 i + v.2 i) =
      (fun i => (x.2 i + y.2 i) + (u.2 i + v.2 i)) by funext i; ac_rfl]
    rw [character_add]
  rw [hc]
  have hs :
      (∑ s : Fin 4, ∑ t : Fin 4, if s < t then
        ((lowDet x.1 y.1 s t : ℝ) * character b (fun i => x.2 i + y.2 i)) *
        ((lowDet u.1 v.1 s t : ℝ) * character b (fun i => u.2 i + v.2 i))
        else 0) =
      (∑ s : Fin 4, ∑ t : Fin 4, if s < t then
        (lowDet x.1 y.1 s t : ℝ) * (lowDet u.1 v.1 s t : ℝ) else 0) *
        (character b (fun i => x.2 i + y.2 i) * character b (fun i => u.2 i + v.2 i)) := by
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s hs
    apply Finset.sum_congr rfl
    intro t ht
    split <;> ring
  rw [hs]
  ring

noncomputable def spreadFromBlocks (B : ℕ) (x y u v : Mode j) : ℝ :=
  (walshBlockGram B x u * walshBlockGram B y v -
    walshBlockGram B x v * walshBlockGram B y u) / 4 +
  ∑ b ∈ Finset.range B, blockCorrection x y u v (blockDigits b j)

theorem spreadFromBlocks_first_zero (B : ℕ) (c u v : Fin 4) (ch uh vh : Bits j) :
    spreadFromBlocks B (0, fun _ => 0) (c,ch) (u,uh) (v,vh) =
      spreadNumerator B c u v ch uh vh := by
  unfold spreadFromBlocks spreadNumerator spreadConnected spreadForward spreadBackward
  simp_rw [walshBlockGram_eq, blockCorrection_eq]
  simp only [zero_add, eq_comm (a := (0 : Fin 4))]
  rw [← Finset.mul_sum]
  change (_ - _) / 4 + correction 0 c u v * prefixTransform B (fun i => ch i + uh i + vh i) = _
  by_cases hu : u=0 <;> by_cases hv : v=0 <;> by_cases hcu : c=u <;> by_cases hcv : c=v <;>
    simp_all [eq_comm] <;> ring

end ButterflyWalsh
