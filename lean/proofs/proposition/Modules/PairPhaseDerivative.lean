import FrequencyLabels
import PairKernel

open Matrix Finset
open scoped BigOperators
noncomputable section
namespace ButterflyVariance
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def pairCharge (p : ι) (a : ι × ι) : ℤ := charge a.1 p + charge a.2 p

def phaseWedge (p : ι) (z : ι × ι → ℂ) (t : ℝ) : ι × ι → ℂ :=
  fun a => z a * phaseChar (-pairCharge p a) t

lemma phaseChar_deriv_zero (m : ℤ) (c : ℂ) :
    HasDerivAt (fun t => (c * phaseChar m t).re) (-c.im*(m:ℝ)) 0 := by
  have h (t : ℝ) : (c*phaseChar m t).re =
      c.re * Real.cos ((m:ℝ)*t) - c.im * Real.sin ((m:ℝ)*t) := by
    simp [phaseChar,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]
  simp_rw [h]
  have d := (hasDerivAt_id (0:ℝ)).const_mul (m:ℝ)
  have e := (d.cos.const_mul c.re).sub (d.sin.const_mul c.im)
  have he : (fun t => c.re * Real.cos ((m:ℝ)*t) - c.im * Real.sin ((m:ℝ)*t)) =
    (fun y => c.re * Real.cos ((m:ℝ)*y)) - (fun y => c.im * Real.sin ((m:ℝ)*y)) := rfl
  rw [he]
  simpa only [id_eq, mul_zero, Real.sin_zero, Real.cos_zero,
    neg_zero, zero_mul, mul_zero, one_mul, mul_one, zero_sub, neg_mul] using e

lemma phaseContract_expand (p : ι) (z : ι × ι → ℂ) (R : ι × ι → ι × ι → ℂ) (t : ℝ) :
    pairContract (phaseWedge p z t) R =
      (∑ a, ∑ b, (z a * R a b * star (z b)) *
        phaseChar (pairCharge p b - pairCharge p a) t) / 4 := by
  unfold pairContract
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  unfold phaseWedge
  rw [star_mul, phaseChar_star, neg_neg, sub_eq_add_neg, phaseChar_add]
  ring

lemma phaseContract_weighted_deriv (p : ι) (z : ι × ι → ℂ) (R : ι × ι → ι × ι → ℂ) :
    HasDerivAt (fun t => (pairContract (phaseWedge p z t) R).re)
      ((∑ a, ∑ b, ((pairCharge p a - pairCharge p b : ℤ):ℝ) *
        (z a * R a b * star (z b)).im)/4) 0 := by
  let F (a b : ι × ι) := z a * R a b * star (z b)
  have hderiv (a b : ι × ι) : HasDerivAt (fun t => (F a b *
      phaseChar (pairCharge p b - pairCharge p a) t).re)
      (((pairCharge p a - pairCharge p b : ℤ):ℝ)*(F a b).im) 0 := by
    convert phaseChar_deriv_zero (pairCharge p b - pairCharge p a) (F a b) using 1
    push_cast
    ring
  have hsum := (HasDerivAt.fun_sum (u := (univ : Finset (ι × ι))) (fun a _ =>
    HasDerivAt.fun_sum (u := (univ : Finset (ι × ι))) (fun b _ => hderiv a b))).div_const (4:ℝ)
  have hf : (fun t => (pairContract (phaseWedge p z t) R).re) =
      fun t => (∑ a, ∑ b, (F a b * phaseChar (pairCharge p b - pairCharge p a) t).re)/4 := by
    funext t
    rw [phaseContract_expand, ← Complex.ofReal_ofNat, Complex.div_ofReal_re]
    simp only [Complex.re_sum,F]
  rw [hf]
  exact hsum

end ButterflyVariance
