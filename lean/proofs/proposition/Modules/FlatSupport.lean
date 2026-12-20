import PrefixWeighted

open scoped BigOperators
open Finset

namespace ButterflyWalsh

theorem prefixTransform_congr_low {j r B : ℕ} (x y : Bits j) (hB : B ≤ 2^r)
    (hd : ∀ i : Fin j, i.val < r → x i = y i) :
    prefixTransform B x = prefixTransform B y := by
  unfold prefixTransform
  apply Finset.sum_congr rfl
  intro b hb
  unfold character
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hit : i.val < r
  · rw [hd i hit]
  · have hi' : b < 2^i.val := (Finset.mem_range.mp hb).trans_le
      (hB.trans (pow_le_pow_right₀ (by decide) (by omega)))
    have hz : ((finFunctionFinEquiv : Bits j ≃ Fin (2^j)).symm
        ⟨b % 2^j, Nat.mod_lt _ (by positivity)⟩ i).val = 0 := by
      rw [finDigits_val]
      change (b % 2^j) / 2^i.val % 2 = 0
      rw [Nat.div_eq_of_lt ((Nat.mod_le b (2^j)).trans_lt hi')]
    rw [hz, zero_mul, zero_mul]

/-- Flipping only high Walsh bits does not alter a prefix Fourier coefficient. -/
theorem prefixTransform_add_flat {j r B : ℕ} (x y : Bits j) (hB : B ≤ 2^r)
    (hd : ∀ i : Fin j, i.val < r → y i = 0) :
    prefixTransform B (fun i => x i + y i) = prefixTransform B x := by
  apply prefixTransform_congr_low _ _ hB
  intro i hi
  rw [hd i hi, add_zero]

/-- Address in the maximal shell with the first r digits zero and free higher digits. -/
def lowerSupport {d r : ℕ} (hr : r ≤ d) (u : Bits (d-r)) : Bits (d+1) :=
  fun i => if ilast : i.val = d then 1
      else if hi : r ≤ i.val then u ⟨i.val-r, by omega⟩ else 0

theorem lowerSupport_last {d r : ℕ} (hr : r ≤ d) (u : Bits (d-r)) :
    lowerSupport hr u (Fin.last d) = 1 := by
  simp [lowerSupport]

theorem lowerSupport_low {d r : ℕ} (hr : r ≤ d) (u : Bits (d-r)) (i : Fin (d+1))
    (hi : i.val < r) : lowerSupport hr u i = 0 := by
  unfold lowerSupport
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

theorem lowerSupport_injective {d r : ℕ} (hr : r ≤ d) :
    Function.Injective (lowerSupport hr) := by
  intro x y h
  funext i
  let a : Fin (d+1) := ⟨r+i.val, by omega⟩
  have ha := congrFun h a
  have hne : a.val ≠ d := by dsimp [a]; omega
  have hle : r ≤ a.val := by dsimp [a]; omega
  simp only [lowerSupport, dite_eq_right hne, dite_eq_left hle] at ha
  change x ⟨r+i.val-r, _⟩ = y ⟨r+i.val-r, _⟩ at ha
  simpa only [Nat.add_sub_cancel_left] using ha

theorem lowerSupport_card {d r : ℕ} (hr : r ≤ d) :
    (Finset.univ.image (lowerSupport hr)).card = 2^(d-r) := by
  rw [Finset.card_image_of_injective _ (lowerSupport_injective hr)]
  simp

theorem lowerSupport_flat {d r B : ℕ} (hr : r ≤ d) (hB : B ≤ 2^r)
    (u : Bits (d-r)) : prefixTransform B (lowerSupport hr u) = B := by
  apply prefixTransform_flat _ hB
  exact lowerSupport_low hr u

end ButterflyWalsh
