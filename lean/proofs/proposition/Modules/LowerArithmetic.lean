import SelectedSupport
import VarianceScale

open Finset
open scoped BigOperators

namespace ButterflyWalsh

theorem selected_mean_lower (e B : ℕ) (s : ℝ)
    (hs : (2:ℝ)^(e+1) * (4*(B:ℝ)^2/((2:ℝ)^(2+(e+2)))^2) ≤ s) :
    (B:ℝ)^2/((2:ℝ)^(2+(e+2)))^2 ≤ (1/2:ℝ)^(2+e+1)*s := by
  let n := (2:ℝ)^(2+(e+2))
  have ht := mul_le_mul_of_nonneg_left hs (show 0≤(1/2:ℝ)^(2+e+1) by positivity)
  have h : (1/2:ℝ)^(2+e+1) * (2:ℝ)^(e+1) = 1/4 := by
    rw [show 2+e+1=(e+1)+2 by omega,pow_add,_root_.one_div_pow]
    norm_num
    field_simp
  change (B:ℝ)^2/n^2 ≤ _
  change (1/2:ℝ)^(2+e+1)*((2:ℝ)^(e+1)*(4*(B:ℝ)^2/n^2))≤_ at ht
  rw [← mul_assoc,h] at ht
  convert ht using 1; ring

theorem selected_joint_scale (e : ℕ) :
    (1/4:ℝ)^(2+e)/8 = 2/((2:ℝ)^(2+(e+2)))^2 := by
  have hn : (2:ℝ)^(2+(e+2)) = 4*(2:ℝ)^(2+e) := by
    rw [show 2+(e+2)=2+(2+e) by omega,pow_add]
    norm_num
  rw [hn, _root_.one_div_pow]
  have h : (4:ℝ)^(2+e) = ((2:ℝ)^(2+e))^2 := by
    rw [←pow_mul,show (4:ℝ)=2^2 by norm_num,←pow_mul,Nat.mul_comm 2]
  rw [h]
  ring

theorem selected_count_scale {B e r : ℕ} (hB : 0<B) (hr : r≤e)
    (hsmall : 2^r<2*B) :
    ((2:ℝ)^(2+(e+2)))/(32*(B:ℝ)) ≤ (2:ℝ)^(e-r) := by
  have hcard := sparseSupport_card_lower hr hB hsmall
  rw [lowerSupport_card,Nat.cast_pow,Nat.cast_ofNat] at hcard
  rw [show 2+(e+2)=4+e by omega,pow_add]
  norm_num
  convert hcard using 1
  ring

end ButterflyWalsh
