import PrefixFullEnergy

open scoped BigOperators
open Finset

namespace ButterflyWalsh

def zeroExtend {j d : ℕ} (h : Bits j) (_hj : j ≤ d) : Bits d :=
  fun i => if hi : i.val < j then h ⟨i.val, hi⟩ else 0

theorem prefixTransform_extend {j d : ℕ} (B : ℕ) (h : Bits j) (hj : j ≤ d) :
    prefixTransform B (zeroExtend h hj) = prefixTransform B h := by
  unfold prefixTransform
  apply Finset.sum_congr rfl
  intro b hb
  unfold character
  let f : Fin d → ℝ := fun i => (-1 : ℝ) ^ ((finFunctionFinEquiv.symm
    (⟨b % 2^d, Nat.mod_lt _ (by positivity)⟩ : Fin (2^d)) i).val *
    (zeroExtend h hj i).val)
  let e : Fin j ↪ Fin d := ⟨Fin.castLE hj, Fin.castLE_injective hj⟩
  change (∏ i : Fin d, f i) = _
  rw [← Finset.prod_subset (s₁ := Finset.univ.map e) (s₂ := Finset.univ)
      (Finset.subset_univ _) (fun i _ hi => ?_)]
  · rw [Finset.prod_map]
    apply Finset.prod_congr rfl
    intro i hi
    have hid : 2^(i.val+1) ∣ 2^d := pow_dvd_pow _ (by omega)
    have hij : 2^(i.val+1) ∣ 2^j := pow_dvd_pow _ (by omega)
    have hbval : (b % 2^d) / 2^i.val % 2 = (b % 2^j) / 2^i.val % 2 := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
          ← pow_succ, Nat.mod_mod_of_dvd _ hid, Nat.mod_mod_of_dvd _ hij]
    simp only [f, e, Function.Embedding.coeFn_mk, Fin.val_castLE, zeroExtend, finDigits_val]
    rw [dite_eq_left i.isLt, hbval]
  · have hnot : ¬ i.val < j := by
      intro hlt
      apply hi
      exact Finset.mem_map.mpr ⟨⟨i.val,hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp [f, zeroExtend, hnot]

end ButterflyWalsh
