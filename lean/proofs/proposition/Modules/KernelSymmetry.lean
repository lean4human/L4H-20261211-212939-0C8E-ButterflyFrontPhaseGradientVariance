import SpreadContract
import CrossPhase

open Matrix Finset
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

variable {ι : Type*}

def alternatingPair (v : ι × ι → ℂ) : Prop :=
  ∀ a b, v (a,b) = -v (b,a)

def alternatingKernel (R : ι × ι → ι × ι → ℂ) : Prop :=
  (∀ a b q, R (a,b) q = -R (b,a) q) ∧
  (∀ a b q, R q (a,b) = -R q (b,a)) ∧
  (∀ a b, R a b = star (R b a))

lemma alternatingPair_diag {v : ι × ι → ℂ} (h : alternatingPair v) (a : ι) : v (a,a)=0 := by
  linear_combination h a a / 2

lemma alternatingPair_add {v w : ι × ι → ℂ} (hv : alternatingPair v) (hw : alternatingPair w) :
    alternatingPair (v+w) := by
  intro a b
  simp only [Pi.add_apply]
  rw [hv a b,hw a b]
  ring

lemma alternatingKernel_outer {v : ι × ι → ℂ} (hv : alternatingPair v) :
    alternatingKernel (outerKernel v) := by
  refine ⟨?_,?_,?_⟩
  · intro a b q
    unfold outerKernel
    rw [hv a b,neg_mul]
  · intro a b q
    unfold outerKernel
    rw [hv a b,star_neg,mul_neg]
  · intro a b
    unfold outerKernel
    rw [star_mul,star_star,mul_comm]

lemma alternatingKernel_add {R S : ι × ι → ι × ι → ℂ} (hR : alternatingKernel R)
    (hS : alternatingKernel S) : alternatingKernel (R+S) := by
  refine ⟨?_,?_,?_⟩
  · intro a b q
    simp only [Pi.add_apply]
    rw [hR.1 a b,hS.1 a b]
    ring
  · intro a b q
    simp only [Pi.add_apply]
    rw [hR.2.1 a b,hS.2.1 a b]
    ring
  · intro a b
    simp only [Pi.add_apply, star_add]
    rw [← hR.2.2 a b,← hS.2.2 a b]

lemma alternatingKernel_zero : alternatingKernel (0 : ι × ι → ι × ι → ℂ) := by
  simp [alternatingKernel]

lemma alternatingKernel_scale {R : ι × ι → ι × ι → ℂ} (hR : alternatingKernel R) (r : ℝ) :
    alternatingKernel ((r:ℂ) • R) := by
  refine ⟨?_,?_,?_⟩
  · intro a b q
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [hR.1 a b,mul_neg]
  · intro a b q
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [hR.2.1 a b,mul_neg]
  · intro a b
    simp only [Pi.smul_apply,smul_eq_mul,star_mul,Complex.star_def,Complex.conj_ofReal]
    rw [mul_comm]
    change R a b * (r:ℂ) = star (R b a) * (r:ℂ)
    rw [hR.2.2 a b]

lemma alternatingKernel_sum {κ : Type*} (s : Finset κ) (R : κ → ι × ι → ι × ι → ℂ)
    (hR : ∀ k ∈ s, alternatingKernel (R k)) : alternatingKernel (∑ k ∈ s, R k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (alternatingKernel_zero (ι := ι))
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact alternatingKernel_add (hR k (mem_insert_self _ _)) (ih fun j hj => hR j (mem_insert_of_mem hj))

theorem blockKernel_alternating {levels blocks : ℕ} (fit : 4*blocks ≤ 2^levels)
    (H : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ) :
    alternatingKernel (blockKernel fit H) := by
  have h (b c : Fin blocks) (e f : Fin 4) :
      alternatingPair (localMinorVector fit H b c e f) := by
    intro a d
    exact twoMinor_swap_left _ _ _ _ _
  unfold blockKernel
  apply alternatingKernel_add
  · apply alternatingKernel_sum
    intro b _
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num]
    change alternatingKernel (((1/2:ℝ):ℂ) • outerKernel
      (localMinorVector fit H b b 0 1 + localMinorVector fit H b b 2 3))
    exact alternatingKernel_scale (alternatingKernel_outer (alternatingPair_add (h b b 0 1) (h b b 2 3))) _
  · apply alternatingKernel_sum
    intro b _
    apply alternatingKernel_sum
    intro c _
    split
    · rw [show (1/4:ℂ) = ((1/4:ℝ):ℂ) by norm_num]
      apply alternatingKernel_scale
      apply alternatingKernel_sum
      intro e _
      apply alternatingKernel_sum
      intro f _
      exact alternatingKernel_outer (h b c e f)
    · exact alternatingKernel_zero

end ButterflyVariance
