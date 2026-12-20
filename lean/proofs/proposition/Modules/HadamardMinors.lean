import HadamardBridge

open scoped BigOperators
open Finset

namespace ButterflyWalsh

theorem joinMode_value {j : ℕ} (x : Mode j) :
    (finFunctionFinEquiv (joinMode x)).val =
      x.1.val + 4 * (finFunctionFinEquiv x.2).val := by
  rw [finFunctionFinEquiv_apply, joinMode, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, pow_add]
  have hlo : (∑ i : Fin 2, (lowDigits x.1 i).val * 2^i.val) = x.1.val := by
    rw [← finFunctionFinEquiv_apply, lowDigits, Equiv.apply_symm_apply]
  rw [hlo, finFunctionFinEquiv_apply, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem joinMode_injective {j : ℕ} : Function.Injective (@joinMode j) := by
  intro x y h
  apply Prod.ext
  · apply (finFunctionFinEquiv : LowBits ≃ Fin 4).symm.injective
    apply funext
    intro i
    simpa only [joinMode, Fin.append_left, lowDigits] using congrFun h (Fin.castAdd j i)
  · apply funext
    intro i
    simpa only [joinMode, Fin.append_right] using congrFun h (Fin.natAdd 2 i)

theorem joinMode_surjective {j : ℕ} : Function.Surjective (@joinMode j) := by
  intro x
  refine ⟨(finFunctionFinEquiv (fun i : Fin 2 => x (Fin.castAdd j i)),
    fun i : Fin j => x (Fin.natAdd 2 i)), ?_⟩
  unfold joinMode lowDigits
  change Fin.append (finFunctionFinEquiv.symm (finFunctionFinEquiv _)) _ = x
  rw [Equiv.symm_apply_apply]
  funext i
  refine Fin.addCases (fun l => ?_) (fun r => ?_) i
  · rw [Fin.append_left]
  · rw [Fin.append_right]

noncomputable def hadamardMinor {j : ℕ} (x y s t : Mode j) : ℂ :=
  butterflyHadamard (2+j) (joinMode x) (joinMode s) *
    butterflyHadamard (2+j) (joinMode y) (joinMode t) -
  butterflyHadamard (2+j) (joinMode x) (joinMode t) *
    butterflyHadamard (2+j) (joinMode y) (joinMode s)

theorem hadamardMinor_eq {j : ℕ} (x y s t : Mode j) :
    hadamardMinor x y s t = (entryDet x y s t : ℂ) / (2 : ℂ)^(2+j) := by
  have hn : 0 ≤ (2 : ℝ)^(2+j) := by positivity
  have hs : (↑(Real.sqrt ((2 : ℝ)^(2+j))) : ℂ)^2 = (2 : ℂ)^(2+j) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hn]
    norm_cast
  unfold hadamardMinor entryDet
  simp only [butterflyHadamard_join, Complex.ofReal_sub, Complex.ofReal_mul]
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, ← pow_two, hs]

end ButterflyWalsh
