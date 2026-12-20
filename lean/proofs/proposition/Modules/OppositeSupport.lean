import SelectedCoefficient

open Finset
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

variable {e : ℕ}

noncomputable def oppositeLowOne (p : LowerMode e) (u : Bits (e+1)) : LowerMode e :=
  bitTranslate p (joinMode (1,Fin.snoc u 1))

theorem oppositeLowOne_injective (p : LowerMode e) : Function.Injective (oppositeLowOne p) := by
  intro u v h
  have hh := congrArg Prod.snd (joinMode_injective ((bitTranslate p).injective h))
  funext s
  have he := congrFun hh s.castSucc
  simpa only [Fin.snoc_castSucc] using he

theorem oppositeLowOne_relative (p : LowerMode e) (u : Bits (e+1)) :
    relativeMode p (oppositeLowOne p u) = (1,Fin.snoc u 1) := by
  unfold oppositeLowOne relativeMode
  have h := (bitTranslate p).left_inv (joinMode (1,Fin.snoc u 1))
  change bitTranslate p (bitTranslate p (joinMode (1,Fin.snoc u 1))) = _ at h
  rw [h,split_joinMode]

theorem oppositeLowOne_top (p : LowerMode e) (u : Bits (e+1)) :
    topBit (oppositeLowOne p u) ≠ topBit p := by
  unfold topBit oppositeLowOne
  change joinMode (1,Fin.snoc u 1) (Fin.last (2+e+1)) + p (Fin.last (2+e+1)) ≠
    p (Fin.last (2+e+1))
  have he : (Fin.last (2+e+1) : Fin (2+(e+2))) = Fin.natAdd 2 (Fin.last (e+1)) := by
    apply Fin.ext
    simp; omega
  rw [he]
  change Fin.append (lowDigits 1) (Fin.snoc u 1) _ + _ ≠ _
  rw [Fin.append_right,Fin.snoc_last]
  generalize p (Fin.natAdd 2 (Fin.last (e+1))) = a
  fin_cases a <;> decide

theorem opposite_shared_sum (B : ℕ) (hB : 0<B) (p : LowerMode e) :
    (2:ℝ)^(e+1) * (4*(B:ℝ)^2/((2:ℝ)^(2+(e+2)))^2) ≤
    ∑ c : LowerMode e, if topBit c≠topBit p then sharedReal B p c else 0 := by
  let f (c : LowerMode e) := if topBit c≠topBit p then sharedReal B p c else 0
  let R := 4*(B:ℝ)^2/((2:ℝ)^(2+(e+2)))^2
  have hnon (c : LowerMode e) : 0≤f c := by
    unfold f
    split
    · exact sharedReal_nonnegative hB p c
    · exact le_rfl
  calc
    _ = ∑ _ : Bits (e+1), R := by simp [R,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ u : Bits (e+1), f (oppositeLowOne p u) := by
      apply Finset.sum_le_sum
      intro u hu
      unfold f
      rw [ite_eq_left (oppositeLowOne_top p u)]
      apply sharedReal_low_one
      rw [oppositeLowOne_relative]
    _ = ∑ c ∈ univ.image (oppositeLowOne p), f c := by
      rw [Finset.sum_image (fun _ _ _ _ h => oppositeLowOne_injective p h)]
    _ ≤ ∑ c : LowerMode e, f c := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => hnon c)

end ButterflyWalsh
