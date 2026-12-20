import AggregateLoss

open Matrix Finset
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

def twoMinor {ι κ : Type*} (U : Matrix ι κ ℂ) (i j : ι) (a b : κ) : ℂ :=
  U i a * U j b - U j a * U i b

lemma twoMinor_self_left {ι κ : Type*} (U : Matrix ι κ ℂ) (i : ι) (a b : κ) :
    twoMinor U i i a b = 0 := by simp [twoMinor]

lemma twoMinor_self_right {ι κ : Type*} (U : Matrix ι κ ℂ) (i j : ι) (a : κ) :
    twoMinor U i j a a = 0 := by unfold twoMinor; ring

lemma twoMinor_swap_right {ι κ : Type*} (U : Matrix ι κ ℂ) (i j : ι) (a b : κ) :
    twoMinor U i j a b = -twoMinor U i j b a := by unfold twoMinor; ring

lemma twoMinor_swap_left {ι κ : Type*} (U : Matrix ι κ ℂ) (i j : ι) (a b : κ) :
    twoMinor U i j a b = -twoMinor U j i a b := by unfold twoMinor; ring

lemma sum_product_expand {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → ℂ) (g : κ → ℂ) :
    (∑ i, f i)*(∑ j, g j) = ∑ i, ∑ j, f i*g j := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

lemma twoMinor_mul {ι κ υ : Type*} [Fintype κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ υ ℂ) (i j : ι) (a b : υ) :
    twoMinor (A*B) i j a b =
      (∑ x, ∑ y, twoMinor A i j x y * twoMinor B x y a b)/2 := by
  let F (x y : κ) := A i x*B x a*(A j y*B y b)-A j x*B x a*(A i y*B y b)
  let G (x y : κ) := A i x*B x b*(A j y*B y a)-A j x*B x b*(A i y*B y a)
  have hF : twoMinor (A*B) i j a b = ∑ x, ∑ y, F x y := by
    unfold twoMinor F
    simp only [Matrix.mul_apply, sum_product_expand, Finset.sum_sub_distrib]
  have hG : twoMinor (A*B) i j b a = ∑ x, ∑ y, G x y := by
    unfold twoMinor G
    simp only [Matrix.mul_apply, sum_product_expand, Finset.sum_sub_distrib]
  have he (x y : κ) : twoMinor A i j x y * twoMinor B x y a b = F x y-G x y := by
    unfold twoMinor F G
    ring
  simp_rw [he, Finset.sum_sub_distrib]
  rw [← hF, ← hG, twoMinor_swap_right (A*B) i j b a]
  ring

end ButterflyVariance
