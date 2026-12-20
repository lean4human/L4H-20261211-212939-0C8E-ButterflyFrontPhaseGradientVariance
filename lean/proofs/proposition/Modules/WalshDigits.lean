import WeightedShell

open scoped BigOperators
open Finset

namespace ButterflyWalsh

theorem finDigits_val {j : ℕ} (x : Fin (2^j)) (i : Fin j) :
    ((finFunctionFinEquiv : Bits j ≃ Fin (2^j)).symm x i).val =
      x.val / 2^i.val % 2 := by
  rfl

theorem prefix_shell_eq {j : ℕ} (B : ℕ) (h : Bits j) :
    prefixTransform B (shellMode h) = shellTransform B h := by
  unfold prefixTransform shellTransform
  apply Finset.sum_congr rfl
  intro b hb
  unfold character
  rw [Fin.prod_univ_castSucc]
  have hlow (i : Fin j) :
      ((finFunctionFinEquiv : Bits (j+1) ≃ Fin (2^(j+1))).symm
        ⟨b % 2^(j+1), Nat.mod_lt _ (by positivity)⟩ i.castSucc).val =
      ((finFunctionFinEquiv : Bits j ≃ Fin (2^j)).symm
        ⟨b % 2^j, Nat.mod_lt _ (by positivity)⟩ i).val := by
    rw [finDigits_val, finDigits_val, Fin.val_castSucc]
    change (b % 2^(j+1)) / 2^i.val % 2 = (b % 2^j) / 2^i.val % 2
    have hi : 2^(i.val+1) ∣ 2^j := pow_dvd_pow _ (by omega)
    have hi' : 2^(i.val+1) ∣ 2^(j+1) := pow_dvd_pow _ (by omega)
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
       ← pow_succ, Nat.mod_mod_of_dvd _ hi, Nat.mod_mod_of_dvd _ hi']
  have htop :
      ((finFunctionFinEquiv : Bits (j+1) ≃ Fin (2^(j+1))).symm
        ⟨b % 2^(j+1), Nat.mod_lt _ (by positivity)⟩ (Fin.last j)).val =
      b / 2^j % 2 := by
    rw [finDigits_val, Fin.val_last]
    change (b % 2^(j+1)) / 2^j % 2 = b / 2^j % 2
    rw [pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]
  rw [shellMode, Fin.snoc_last, Fin.val_one, mul_one, htop, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [hlow, Fin.snoc_castSucc]

end ButterflyWalsh
