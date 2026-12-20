import SpreadContract

open Matrix Finset
open scoped BigOperators
noncomputable section
namespace ButterflyVariance
open ButterflyWalsh

variable {levels blocks j : ℕ}

def activeGram (fit : 4*blocks ≤ 2^levels)
    (H : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (x y : ButterflyMode levels) : ℂ :=
  ∑ b : Fin blocks, ∑ s : Fin 4, H x (localMode fit b s) * star (H y (localMode fit b s))

def diagBlockKernel (fit : 4*blocks ≤ 2^levels)
    (H : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (b c : Fin blocks) :=
  ∑ e : Fin 4, ∑ f : Fin 4, outerKernel (localMinorVector fit H b c e f)

def strictBlockKernel (fit : 4*blocks ≤ 2^levels)
    (H : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (b : Fin blocks) :=
  ∑ e : Fin 4, ∑ f : Fin 4, if e<f then outerKernel (localMinorVector fit H b b e f)
    else 0

def coherenceKernel (fit : 4*blocks ≤ 2^levels)
    (H : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (b : Fin blocks) :=
  (1/2 : ℂ) • outerKernel (localMinorVector fit H b b 0 1 + localMinorVector fit H b b 2 3)

lemma localMinor_swap (fit : 4*blocks ≤ 2^levels)
    (H : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (b c : Fin blocks) (e f : Fin 4) :
    localMinorVector fit H b c e f = -localMinorVector fit H c b f e := by
  funext p
  exact twoMinor_swap_right H p.1 p.2 _ _

lemma outerKernel_neg {ι : Type*} (v : ι × ι → ℂ) :
    outerKernel (-v) = outerKernel v := by
  funext p q
  simp [outerKernel]

lemma diagBlockKernel_sym (fit : 4*blocks ≤ 2^levels)
    (H : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (b c : Fin blocks) :
    diagBlockKernel fit H b c = diagBlockKernel fit H c b := by
  unfold diagBlockKernel
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  rw [localMinor_swap fit H b c, outerKernel_neg]

lemma sum_pair_symmetric {ι A : Type*} [Fintype ι] [LinearOrder ι]
    [AddCommMonoid A] (F : ι → ι → A) (hs : ∀ x y, F x y = F y x) :
    (∑ x, ∑ y, F x y) =
      (∑ x, F x x) + (∑ x, ∑ y, if x<y then F x y else 0) +
        (∑ x, ∑ y, if x<y then F x y else 0) := by
  classical
  have h (x y : ι) : F x y = (if x=y then F x x else 0) +
      (if x<y then F x y else 0) + (if y<x then F y x else 0) := by
    rcases lt_trichotomy x y with hh|hh|hh
    · simp [hh,hh.ne,hh.not_gt]
    · subst y; simp
    · simp [hh,hh.ne.symm,hh.not_gt,hs x y]
  have hswap : (∑ x, ∑ y, if y<x then F y x else 0) =
      ∑ x, ∑ y, if x<y then F x y else 0 := Finset.sum_comm
  have he : (∑ x, ∑ y, F x y) =
      ∑ x, ∑ y, ((if x=y then F x x else 0) +
      (if x<y then F x y else 0) + (if y<x then F y x else 0)) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => h x y
  rw [he]
  simp only [Finset.sum_add_distrib]
  rw [hswap]
  have hd (x : ι) : (∑ y, if x=y then F x x else 0) = F x x := by simp
  simp_rw [hd]

lemma strictBlockKernel_twice (fit : 4*blocks ≤ 2^levels)
    (H : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ) (b : Fin blocks) :
    diagBlockKernel fit H b b = strictBlockKernel fit H b + strictBlockKernel fit H b := by
  unfold diagBlockKernel strictBlockKernel
  have hs := sum_pair_symmetric (fun e f : Fin 4 => outerKernel (localMinorVector fit H b b e f))
    (fun e f => by rw [localMinor_swap fit H b b, outerKernel_neg])
  rw [hs]
  have hd (e : Fin 4) : outerKernel (localMinorVector fit H b b e e) = 0 := by
    funext p q
    simp [outerKernel, localMinorVector, minorVector, twoMinor_self_right]
  simp only [hd, Finset.sum_const_zero, zero_add]

lemma activeGram_wedge (fit : 4*blocks ≤ 2^levels)
    (H : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (p q : ButterflyMode levels × ButterflyMode levels) :
    (∑ b : Fin blocks, ∑ c : Fin blocks, diagBlockKernel fit H b c) p q =
      2 * (activeGram fit H p.1 q.1 * activeGram fit H p.2 q.2 -
        activeGram fit H p.1 q.2 * activeGram fit H p.2 q.1) := by
  let F (b c : Fin blocks) (e f : Fin 4) : ℂ :=
    H p.1 (localMode fit b e) * H p.2 (localMode fit c f) *
      (star (H q.1 (localMode fit b e)) * star (H q.2 (localMode fit c f)) -
        star (H q.2 (localMode fit b e)) * star (H q.1 (localMode fit c f)))
  have he (b c : Fin blocks) (e f : Fin 4) :
      outerKernel (localMinorVector fit H b c e f) p q = F b c e f + F c b f e := by
    unfold outerKernel localMinorVector minorVector twoMinor F
    simp only [star_sub, star_mul]
    ring
  have hswap : (∑ b : Fin blocks, ∑ c : Fin blocks, ∑ e : Fin 4, ∑ f : Fin 4, F c b f e) =
      ∑ b : Fin blocks, ∑ c : Fin blocks, ∑ e : Fin 4, ∑ f : Fin 4, F b c e f := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    exact Finset.sum_comm
  unfold diagBlockKernel
  simp only [Finset.sum_apply]
  simp_rw [he, Finset.sum_add_distrib]
  rw [hswap, ← two_mul]
  congr 1
  unfold activeGram
  simp_rw [sum_product_expand]
  have h (b c : Fin blocks) (e f : Fin 4) :
      F b c e f =
        (H p.1 (localMode fit b e)*star (H q.1 (localMode fit b e))) *
          (H p.2 (localMode fit c f)*star (H q.2 (localMode fit c f))) -
        (H p.1 (localMode fit b e)*star (H q.2 (localMode fit b e))) *
          (H p.2 (localMode fit c f)*star (H q.1 (localMode fit c f))) := by
    unfold F
    ring
  simp_rw [h, Finset.sum_sub_distrib]

theorem blockKernel_decomp (fit : 4*blocks ≤ 2^levels)
    (H : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (p q : ButterflyMode levels × ButterflyMode levels) :
    blockKernel fit H p q =
      (activeGram fit H p.1 q.1 * activeGram fit H p.2 q.2 -
        activeGram fit H p.1 q.2 * activeGram fit H p.2 q.1)/4 +
      ∑ b : Fin blocks, (coherenceKernel fit H b p q -
        strictBlockKernel fit H b p q / 4) := by
  have h := sum_pair_symmetric (fun b c => diagBlockKernel fit H b c p q)
    (fun b c => congrFun (congrFun (diagBlockKernel_sym fit H b c) p) q)
  have hw := activeGram_wedge fit H p q
  have hd (b : Fin blocks) : diagBlockKernel fit H b b p q =
      strictBlockKernel fit H b p q + strictBlockKernel fit H b p q :=
    congrFun (congrFun (strictBlockKernel_twice fit H b) p) q
  simp_rw [hd, Finset.sum_add_distrib] at h
  simp only [Finset.sum_apply] at hw
  rw [hw] at h
  have he (b c : Fin blocks) :
      (if b<c then (1/4:ℂ) • diagBlockKernel fit H b c else 0) p q =
      (if b<c then diagBlockKernel fit H b c p q else 0)/4 := by
    by_cases h : b<c <;> simp [h, div_eq_mul_inv, mul_comm]
  unfold blockKernel
  simp only [Pi.add_apply, Finset.sum_apply]
  change (∑ b, coherenceKernel fit H b p q) + (∑ b, ∑ c,
    (if b<c then (1/4:ℂ) • diagBlockKernel fit H b c else 0) p q) = _
  simp_rw [he, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div]
  linear_combination -h/8

end ButterflyVariance
