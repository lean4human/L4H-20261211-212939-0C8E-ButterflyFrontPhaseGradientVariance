import FrozenPhaseGradient

open Matrix Function Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace ButterflyVariance
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

lemma phaseChar_add_angle (m : ℤ) (x y : ℝ) :
    phaseChar m (x+y) = phaseChar m x * phaseChar m y := by
  unfold phaseChar
  push_cast
  rw [mul_add,Complex.exp_add]

omit [LinearOrder ι] in
lemma torusChar_add_angle (m : ι → ℤ) (x y : ι → ℝ) :
    torusChar m (x+y) = torusChar m x * torusChar m y := by
  unfold torusChar
  simp only [Pi.add_apply,phaseChar_add_angle,Finset.prod_mul_distrib]

lemma phaseChar_normSq (m : ℤ) (x : ℝ) : Complex.normSq (phaseChar m x) = 1 := by
  rw [← Complex.sq_norm]
  simp [phaseChar,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

omit [LinearOrder ι] in
lemma torusChar_normSq (m : ι → ℤ) (x : ι → ℝ) : Complex.normSq (torusChar m x) = 1 := by
  unfold torusChar
  rw [map_prod]
  simp [phaseChar_normSq]

theorem shifted_phase_gradient_integral (p : ι) {z : ι × ι → ℂ} {R : ι × ι → ι × ι → ℂ}
    (hz : alternatingPair z) (hR : alternatingKernel R) (data : ι → ℝ) :
    (∫ θ, (deriv (fun t => (pairContract (phaseWedge p (allPhaseWedge z (θ+data)) t) R).re) 0)^2
      ∂angleProduct ι) = 2*∑ v, Complex.normSq (groupedCoeff p (wedgeTerm z R) v) := by
  let F := wedgeTerm z R
  let c := groupedCoeff p F
  let f := fun v => -pairFrequency p v
  let c' := fun v => c v * torusChar (f v) data
  have h (θ : ι → ℝ) : (deriv (fun t => (pairContract (phaseWedge p (allPhaseWedge z (θ+data)) t) R).re) 0)^2 =
      4*(phasePolynomial c' f θ).im^2 := by
    rw [(phase_gradient p hz hR _).deriv]
    rw [← grouped_polynomial_eq_cross p F _ (wedgeTerm_diag hz R p)
      (wedgeTerm_diag' hz R) (wedgeTerm_swap' hz hR)]
    have hf : phasePolynomial c (pairFrequency p) (-(θ+data)) = phasePolynomial c' f θ := by
      unfold phasePolynomial c' f
      simp_rw [torusChar_neg_angle,torusChar_add_angle]
      apply Finset.sum_congr rfl
      intro _ _
      ring
    change (2*(phasePolynomial c (pairFrequency p) (-(θ+data))).im)^2 = _
    rw [hf]
    ring
  simp_rw [h,integral_const_mul]
  have hi : Injective f := by
    intro a b hab
    exact pairFrequency_injective p (neg_injective hab)
  have hs : ∀ a b, f a + f b ≠ 0 := by
    intro a b hab
    apply frequency_no_opposite p a b
    change -pairFrequency p a + -pairFrequency p b = 0 at hab
    rwa [← neg_add,neg_eq_zero] at hab
  rw [complex_square_variance _ _ hi hs]
  have he (v : DisjointTriple p ⊕ SharedIndex p) : Complex.normSq (c' v) = Complex.normSq (c v) := by
    simp [c',Complex.normSq_mul,torusChar_normSq]
  simp_rw [he]
  ring


end ButterflyVariance
