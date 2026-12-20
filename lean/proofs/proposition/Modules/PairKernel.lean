import TwoCopyComposition

open Matrix Finset Function
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

variable {ι : Type*} [Fintype ι]

def pairContract (z : ι × ι → ℂ) (R : ι × ι → ι × ι → ℂ) : ℂ :=
  (∑ p, ∑ q, z p * R p q * star (z q))/4

def outerKernel (v : ι × ι → ℂ) : ι × ι → ι × ι → ℂ :=
  fun p q => v p * star (v q)

def pairApply (z v : ι × ι → ℂ) : ℂ := (∑ p, z p*v p)/2

lemma pairContract_add (z : ι × ι → ℂ) (R S : ι × ι → ι × ι → ℂ) :
    pairContract z (R+S) = pairContract z R + pairContract z S := by
  unfold pairContract
  simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  ring

lemma pairContract_sub (z : ι × ι → ℂ) (R S : ι × ι → ι × ι → ℂ) :
    pairContract z (R-S) = pairContract z R - pairContract z S := by
  unfold pairContract
  simp only [Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

lemma pairContract_scale (z : ι × ι → ℂ) (c : ℂ) (R : ι × ι → ι × ι → ℂ) :
    pairContract z (c • R) = c * pairContract z R := by
  unfold pairContract
  simp only [Pi.smul_apply, smul_eq_mul]
  have h (p q : ι × ι) : z p * (c * R p q) * star (z q) =
      c * (z p * R p q * star (z q)) := by ring
  simp_rw [h, ← Finset.mul_sum]
  ring

lemma pairContract_sum {κ : Type*} (s : Finset κ) (z : ι × ι → ℂ)
    (R : κ → ι × ι → ι × ι → ℂ) :
    pairContract z (∑ k ∈ s, R k) = ∑ k ∈ s, pairContract z (R k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairContract]
  | insert k s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, pairContract_add, ih]

lemma pairContract_outer (z v : ι × ι → ℂ) :
    pairContract z (outerKernel v) = pairApply z v * star (pairApply z v) := by
  unfold pairContract pairApply outerKernel
  simp only [star_div₀, star_sum, star_mul, show star (2:ℂ) = 2 by norm_num]
  rw [div_mul_div_comm]
  have hfour : (2:ℂ)*2 = 4 := by norm_num
  rw [hfour]
  congr 1
  rw [sum_product_expand]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

def minorVector {κ : Type*} (H : Matrix ι κ ℂ) (a b : κ) : ι × ι → ℂ :=
  fun p => twoMinor H p.1 p.2 a b

lemma pairApply_minor {ν κ : Type*} (U : Matrix ν ι ℂ) (H : Matrix ι κ ℂ)
    (i j : ν) (a b : κ) :
    pairApply (fun p => twoMinor U i j p.1 p.2) (minorVector H a b) =
      twoMinor (U*H) i j a b := by
  unfold pairApply minorVector
  rw [Fintype.sum_prod_type]
  exact (twoMinor_mul U H i j a b).symm

lemma pairApply_add (z v w : ι × ι → ℂ) :
    pairApply z (v+w) = pairApply z v + pairApply z w := by
  unfold pairApply
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

end ButterflyVariance
