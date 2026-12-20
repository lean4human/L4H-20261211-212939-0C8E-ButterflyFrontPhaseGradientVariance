import PairPhaseDerivative
import KernelDecomposition

open Matrix Finset
open scoped BigOperators
noncomputable section
namespace ButterflyVariance
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def crossSum (p : ι) (F : (ι × ι) → (ι × ι) → ℂ) : ℂ :=
  ∑ d, ∑ a, ∑ b, if a≠p ∧ b≠p ∧ a<b then F (p,d) (a,b) else 0

omit [Fintype ι] in
lemma pairCharge_swap (p a b : ι) : pairCharge p (a,b) = pairCharge p (b,a) := by
  unfold pairCharge
  exact add_comm _ _

omit [Fintype ι] in
lemma pairCharge_cases (p a b : ι) :
    pairCharge p (a,b) = if a=p then if b=p then 2 else 1 else if b=p then 1 else 0 := by
  unfold pairCharge charge
  by_cases h1 : a=p <;> by_cases h2 : b=p <;> simp [h1,h2,Ne.symm]

lemma cross_weight_sum (p : ι) (F : (ι × ι) → (ι × ι) → ℂ)
    (hdiag : ∀ a b, F (a,a) b = 0)
    (hdiag' : ∀ a b, F a (b,b) = 0)
    (hs : ∀ a b q, F (a,b) q = F (b,a) q)
    (hs' : ∀ a b q, F q (a,b) = F q (b,a))
    (hh : ∀ a b, F a b = star (F b a)) :
    ((∑ a, ∑ b, ((pairCharge p a-pairCharge p b : ℤ):ℝ)*(F a b).im)/4) =
      2*(crossSum p F).im := by
  classical
  let C (a b : ι × ι) : ℝ := if pairCharge p a=1 ∧ pairCharge p b=0 then (F a b).im else 0
  have he (a b : ι × ι) :
    ((pairCharge p a-pairCharge p b : ℤ):ℝ)*(F a b).im = C a b+C b a := by
    rcases a with ⟨a,c⟩
    rcases b with ⟨b,d⟩
    have hz : (F (b,d) (a,c)).im = -(F (a,c) (b,d)).im := by
      rw [hh (b,d)]
      exact Complex.conj_im _
    by_cases ha : a=c
    · subst c; simp [C,hdiag,hdiag']
    · by_cases hb : b=d
      · subst d; simp [C,hdiag,hdiag']
      · rw [pairCharge_cases p a c,pairCharge_cases p b d]
        unfold C
        rw [pairCharge_cases p a c,pairCharge_cases p b d]
        by_cases h1 : a=p <;> by_cases h2 : c=p <;> by_cases h3 : b=p <;> by_cases h4 : d=p <;>
          simp [h1,h2,h3,h4,hdiag,hdiag']
        all_goals
          subst_vars
          exact hz.symm
  simp_rw [he,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => C b a)]
  have hc (a b : ι × ι) : C a b =
    if pairCharge p b=0 then
      if a.1=p then if a.2≠p then (F (p,a.2) b).im else 0
      else if a.2=p then (F (p,a.1) b).im else 0
    else 0 := by
    rcases a with ⟨a,c⟩
    unfold C
    rw [pairCharge_cases p a c]
    by_cases h1 : a=p <;> by_cases h2 : c=p <;>
      by_cases h3 : pairCharge p b=0 <;>
        simp [h1,h2,h3]; exact congrArg Complex.im (hs _ _ _)
  have hs1 (b : ι × ι) :
    (∑ a, C a b) = 2*∑ d, if pairCharge p b=0 then (F (p,d) b).im else 0 := by
    simp_rw [hc]
    rw [Fintype.sum_prod_type]
    by_cases h : pairCharge p b=0
    · simp only [h,ite_true]
      have hp (a d : ι) :
        (if a=p then if d≠p then (F (p,d) b).im else 0
         else if d=p then (F (p,a) b).im else 0) =
        (if a=p then (F (p,d) b).im else 0)+(if d=p then (F (p,a) b).im else 0) := by
        by_cases h1 : a=p <;> by_cases h2 : d=p <;> simp [h1,h2,hdiag]
      simp_rw [hp,Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun a d => if a=p then (F (p,d) b).im else 0)]
      simp
      ring
    · simp [h]
  rw [Finset.sum_comm (f := C), Finset.sum_congr rfl (fun b _ => hs1 b)]
  rw [← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun b d => if pairCharge p b=0 then (F (p,d) b).im else 0)]
  have hs2 (d : ι) : (∑ b : ι × ι, if pairCharge p b=0 then (F (p,d) b).im else 0) =
    2*∑ a, ∑ b, if a≠p ∧ b≠p ∧ a<b then (F (p,d) (a,b)).im else 0 := by
    rw [Fintype.sum_prod_type]
    let G (a b : ι) : ℝ := if a≠p ∧ b≠p then (F (p,d) (a,b)).im else 0
    have hG (a b : ι) : (if pairCharge p (a,b)=0 then (F (p,d) (a,b)).im else 0) = G a b := by
      unfold G
      rw [pairCharge_cases p a b]
      by_cases h1 : a=p <;> by_cases h2 : b=p <;> simp [h1,h2]
    simp_rw [hG]
    rw [sum_pair_symmetric G (fun a b => by simp [G,and_comm,hs' a b])]
    have hg (a : ι) : G a a = 0 := by simp [G,hdiag']
    simp only [hg,Finset.sum_const_zero,zero_add,← two_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases ha : a<b <;> simp [G,ha]
  simp_rw [hs2,← Finset.mul_sum]
  unfold crossSum
  simp only [Complex.im_sum]
  have hm (a b d : ι) :
    (if a≠p ∧ b≠p ∧ a<b then F (p,d) (a,b) else 0).im =
    if a≠p ∧ b≠p ∧ a<b then (F (p,d) (a,b)).im else 0 := by
    split <;> simp
  simp_rw [hm]
  ring

end ButterflyVariance
