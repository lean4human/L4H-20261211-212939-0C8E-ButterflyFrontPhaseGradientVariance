import SelectedSum
import LowerArithmetic
import RoutedSharedLower

open MeasureTheory Matrix Finset
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

variable {e r B : ℕ} [LinearOrder (LowerMode e)]

omit [LinearOrder (LowerMode e)] in
theorem selected_integral_bound (hr : r≤e) (hB : 0<B) (hcap : B≤2^r)
    (fit : 4*B≤2^(2+(e+2))) (i j p : LowerMode e) (hij : i≠j) (u : Bits (e-r)) :
    (2/((2:ℝ)^(2+(e+2)))^2) * ((B:ℝ)^4/((2:ℝ)^(2+(e+2)))^4) ≤
      ∫ ω, sharedAt fit i j p (selectedMode hr p u) ω ∂butterflyInitialization (2+(e+2)) := by
  let a := selectedMode hr p u
  let n := (2:ℝ)^(2+(e+2))
  let C := ∑ c : LowerMode e, if topBit c≠topBit p then sharedReal B p c else 0
  have hsum := opposite_shared_sum B hB p
  have hm := selected_mean_lower e B C hsum
  have hpos : 0≤(B:ℝ)^2/n^2 := by positivity
  have hsq := pow_le_pow_left₀ hpos hm 2
  have h := routed_shared_integral_lower i j p a hij (selectedMode_top hr p u)
    (selectedMode_secondLast hr p u).symm (blockKernel fit (butterflyHadamard (2+(e+2))))
    (sharedReal B p) (fun c _ => selected_coefficient hr hcap fit p c u)
  change ((1/4:ℝ)^(2+e)/8)*((1/2:ℝ)^(2+e+1)*C)^2 ≤
    ∫ ω,sharedAt fit i j p a ω ∂butterflyInitialization (2+(e+2)) at h
  rw [selected_joint_scale] at h
  apply le_trans _ h
  have he : ((B:ℝ)^2 / n^2)^2 = (B:ℝ)^4/n^4 := by ring
  rw [he] at hsq
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

theorem frozen_lower_bound (hB : 0<B) (hcap : B≤2^e)
    (fit : 4*B≤2^(2+(e+2))) (data : LowerMode e→ℝ)
    (i j p : LowerMode e) (hij : i≠j) :
    (2*(B:ℝ))^3/(576*((2:ℝ)^(2+(e+2)))^5) ≤ butterflyFrontVariance fit data i j p := by
  obtain ⟨r,hr,hbr,hsmall⟩ := exists_sparse_exponent B e hB hcap
  let n := (2:ℝ)^(2+(e+2))
  let N := (2:ℝ)^(e-r)
  let T (u : Bits (e-r)) := ∫ ω,sharedAt fit i j p (selectedMode hr p u) ω
      ∂butterflyInitialization (2+(e+2))
  have hsum : N*(2/n^2*((B:ℝ)^4/n^4)) ≤ ∑ u,T u := by
    calc
      _ = ∑ _ : Bits (e-r), 2/n^2*((B:ℝ)^4/n^4) := by
        simp [N,Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun u _ => selected_integral_bound hr hB hbr fit i j p hij u
  have hg := selectedSum_integral_le hr fit i j p
  change 2*(∑ u,T u) ≤ _ at hg
  have hroute := routed_square_le fit data i j p
  rw [routed_grouped_integral fit data i j p hij] at hroute
  change (∫ ω,frozenGroupedSquare fit (routedAngles ω i j p) i j p ∂butterflyInitialization (2+(e+2))) ≤ _ at hroute
  have htotal : 2*N*(2/n^2)*((B:ℝ)^4/n^4) ≤ 9*butterflyFrontVariance fit data i j p := by
    nlinarith only [hsum,hg,hroute]
  have hcard : n/(32*(B:ℝ)) ≤ N := selected_count_scale hB hr hsmall
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcard (by norm_num : (0:ℝ)≤2))
    (by positivity : 0≤2/n^2)) (by positivity : 0≤(B:ℝ)^4/n^4)
  have hn : 0<n := by unfold n; positivity
  have hb : 0<(B:ℝ) := by exact_mod_cast hB
  have he : 2*(n/(32*(B:ℝ)))*(2/n^2)*((B:ℝ)^4/n^4) =
      9*((2*(B:ℝ))^3/(576*n^5)) := by field_simp; ring
  rw [he] at hmul
  change (2*(B:ℝ))^3/(576*n^5) ≤ _
  linarith only [hmul,htotal]


end ButterflyWalsh
