import SelectedSupport
import ActualVarianceTerms

open Finset
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

variable {e r B : ℕ}

abbrev LowerMode (e : ℕ) := ButterflyMode (2+(e+2))

noncomputable def sharedReal (B : ℕ) (p c : LowerMode e) : ℝ :=
  sharedCoefficient B (relativeMode p c).1 (prefixTransform B (relativeMode p c).2) /
    ((2:ℝ)^(2+(e+2)))^2

theorem selected_coefficient (hr : r≤e) (hB : B≤2^r)
    (fit : 4*B≤2^(2+(e+2))) (p c : LowerMode e) (u : Bits (e-r)) :
    blockKernel fit (butterflyHadamard (2+(e+2))) (p,c) (selectedMode hr p u,c) =
      (sharedReal B p c : ℂ) := by
  have h1 := blockKernel_hadamard fit (splitMode p) (splitMode c)
    (splitMode (selectedMode hr p u)) (splitMode c)
  simp only [join_splitMode] at h1
  rw [h1, ← normalizedSpread_xor B _ _ _ _ (splitMode p),modeXor_self,
    ← relativeMode_eq,← relativeMode_eq,selectedMode_relative]
  rcases h : relativeMode p c with ⟨cl,ch⟩
  change normalizedSpread B (0,fun _ => 0) (cl,ch) (0,selectedHigh hr u) (cl,ch) = _
  rw [normalizedSpread_first_zero,
    spreadNumerator_shared hB cl ch (selectedHigh hr u) (selectedHigh_low hr u)]
  unfold sharedReal
  rw [h]
  push_cast
  rfl

theorem sharedReal_nonnegative (hB : 0<B) (p c : LowerMode e) : 0 ≤ sharedReal B p c := by
  unfold sharedReal
  exact div_nonneg (sharedCoefficient_nonnegative B hB _ (abs_prefixTransform B _)) (by positivity)

theorem sharedReal_low_one (p c : LowerMode e) (h : (relativeMode p c).1=1) :
    4*(B:ℝ)^2/((2:ℝ)^(2+(e+2)))^2 ≤ sharedReal B p c := by
  unfold sharedReal
  rw [h]
  exact div_le_div_of_nonneg_right (sharedCoefficient_low_one B _) (by positivity)

end ButterflyWalsh
