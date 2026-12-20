import Target
import ActualUpper
import ActualLower

open MeasureTheory
open ButterflyWalsh ButterflyVariance

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨1/8, 1/576, 408, 16, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro levels hlevels
  have hl : 4 ≤ levels := by
    by_contra! h
    have hu : 2^levels ≤ (2:ℕ)^3 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hu
    omega
  obtain ⟨e,rfl⟩ : ∃ e : ℕ, levels = 2+(e+2) := ⟨levels-4,by omega⟩
  intro B fit hB hSparse data i j p hij
  let : LinearOrder (ButterflyMode (2+(e+2))) := LinearOrder.lift'
    (finFunctionFinEquiv : ButterflyMode (2+(e+2)) ≃ Fin (2^(2+(e+2)))) finFunctionFinEquiv.injective
  have hcap : B ≤ 2^e := by
    have hn : (2:ℝ)^(2+(e+2)) = 16*(2:ℝ)^e := by
      rw [show 2+(e+2)=4+e by omega,pow_add]
      norm_num
    rw [hn] at hSparse
    exact_mod_cast (show (B:ℝ)≤(2:ℝ)^e by linarith)
  have hlo := frozen_lower_bound hB hcap fit data i j p hij
  have hup := frozen_upper_bound (d:=e+1) hB fit data i j p hij
  have hpow : (2:ℝ)^(5*(2+(e+2))) = ((2:ℝ)^(2+(e+2)))^5 := by
    rw [← pow_mul,Nat.mul_comm]
  constructor
  · rw [hpow]
    convert hlo using 1; ring
  · rw [hpow]
    convert hup using 1; ring
