import ActualCoefficients

open Finset
open scoped BigOperators

namespace ButterflyWalsh

variable {d : ℕ}

private theorem high_nonzero {x : Mode d} (h : x≠(0,0)) (hl : x.1=0) :
    x.2≠0 := by
  intro hh
  apply h
  exact Prod.ext hl hh

theorem relativeComponent_forward_bound (B : ℕ) (p c a b : ButterflyMode (2+d)) (ha : a≠p) :
    Complex.normSq (relativeComponent spreadForward B p c a b) ≤
      (16*(B:ℝ)^2 / ((2:ℝ)^(2+d))^4) * relativeWeight B p a := by
  unfold relativeComponent
  rw [normSq_component, relativeWeight_eq]
  have h := spreadForward_bound B (relativeMode p c).1 (relativeMode p a).1 (relativeMode p b).1
    (relativeMode p c).2 (relativeMode p a).2 (relativeMode p b).2
  by_cases hl : (relativeMode p a).1=0
  · have hh := high_nonzero (relativeMode_ne ha) hl
    simp only [hl,hh,ne_eq,not_false_eq_true,and_self,ite_true] at h ⊢
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hs
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_pow,mul_pow,sq_abs] at hs
    norm_num at hs
    exact hs
  · simp only [hl,false_and,ite_false] at h ⊢
    have hz := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    rw [hz,zero_pow (by decide),zero_div,mul_zero]

theorem relativeComponent_backward_bound (B : ℕ) (p c a b : ButterflyMode (2+d)) (hb : b≠p) :
    Complex.normSq (relativeComponent spreadBackward B p c a b) ≤
      (16*(B:ℝ)^2 / ((2:ℝ)^(2+d))^4) * relativeWeight B p b := by
  unfold relativeComponent
  rw [normSq_component, relativeWeight_eq]
  have h := spreadBackward_bound B (relativeMode p c).1 (relativeMode p a).1 (relativeMode p b).1
    (relativeMode p c).2 (relativeMode p a).2 (relativeMode p b).2
  by_cases hl : (relativeMode p b).1=0
  · have hh := high_nonzero (relativeMode_ne hb) hl
    simp only [hl,hh,ne_eq,not_false_eq_true,and_self,ite_true] at h ⊢
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hs
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_pow,mul_pow,sq_abs] at hs
    norm_num at hs
    exact hs
  · simp only [hl,false_and,ite_false] at h ⊢
    have hz := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    rw [hz,zero_pow (by decide),zero_div,mul_zero]

end ButterflyWalsh
