import BlockLoss

open Matrix Finset Function
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

variable {levels blocks : ℕ}

def blockSlotEquiv (blocks : ℕ) : (Fin blocks × Fin 2) ≃ Fin (2*blocks) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm blocks 2))

lemma blockSlotEquiv_apply (b : Fin blocks) (e : Fin 2) :
    blockSlotEquiv blocks (b,e) = blockSlot b e := by
  apply Fin.ext
  change e.val+2*b.val = 2*b.val+e.val
  omega

lemma blockSlot_lt_iff (b c : Fin blocks) (e f : Fin 2) :
    blockSlot b e < blockSlot c f ↔ b<c ∨ b=c ∧ e<f := by
  have he := e.isLt
  have hf := f.isLt
  change 2*b.val+e.val < 2*c.val+f.val ↔
    b.val<c.val ∨ b=c ∧ e.val<f.val
  rw [Fin.ext_iff]
  omega

def slotAverage (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (i j : ButterflyMode levels) (r s : Fin (2*blocks)) : ℂ :=
  (∑ a : Fin blocks → Fin 2, ∑ c : Fin blocks → Fin 2,
      (∏ t ∈ (univ.erase r).erase s, matchingDiagonal a c t) *
        star (selectedMinor fit U a i j r s) * selectedMinor fit U c i j r s) /
        (2:ℂ)^blocks

lemma loss_eq_slotAverage (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (hU : Uᴴ*U=1) {i j : ButterflyMode levels} (hij : i ≠ j) :
    (butterflyLoss fit U i j : ℂ) =
      ∑ r : Fin (2*blocks), ∑ s : Fin (2*blocks),
        if r<s then slotAverage fit U i j r s else 0 := by
  classical
  rw [frozenLoss_pairs fit U hU hij]
  have hd (r s : Fin (2*blocks)) : (if r<s then slotAverage fit U i j r s else 0) =
      (if r<s then ∑ a : Fin blocks → Fin 2, ∑ c : Fin blocks → Fin 2,
        (∏ t ∈ (univ.erase r).erase s, matchingDiagonal a c t) *
        star (selectedMinor fit U a i j r s) * selectedMinor fit U c i j r s else 0)/(2:ℂ)^blocks := by
    by_cases h : r<s
    · simp [h,slotAverage]
    · simp [h]
  simp_rw [hd, ← Finset.sum_div]
  congr 1
  let F (a c : Fin blocks → Fin 2) (r s : Fin (2*blocks)) :=
    if r < s then (∏ t ∈ (univ.erase r).erase s, matchingDiagonal a c t) *
      star (selectedMinor fit U a i j r s) * selectedMinor fit U c i j r s else 0
  have h (r s : Fin (2*blocks)) :
    (if r<s then ∑ a : Fin blocks → Fin 2, ∑ c : Fin blocks → Fin 2,
      (∏ t ∈ (univ.erase r).erase s, matchingDiagonal a c t) *
        star (selectedMinor fit U a i j r s) * selectedMinor fit U c i j r s else 0) =
      ∑ a : Fin blocks → Fin 2, ∑ c : Fin blocks → Fin 2, F a c r s := by
    by_cases hh : r<s
    · simp [F, hh]
    · simp [F, hh]
  simp_rw [h]
  change (∑ a, ∑ c, ∑ r, ∑ s, F a c r s) = ∑ r, ∑ s, ∑ a, ∑ c, F a c r s
  calc
    _ = ∑ a, ∑ r, ∑ c, ∑ s, F a c r s := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ r, ∑ a, ∑ c, ∑ s, F a c r s := Finset.sum_comm
    _ = ∑ r, ∑ a, ∑ s, ∑ c, F a c r s := Finset.sum_congr rfl (fun r _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_comm)
    _ = _ := Finset.sum_congr rfl (fun r _ => Finset.sum_comm)

def coherentBlockLoss (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (i j : ButterflyMode levels) (b : Fin blocks) : ℂ :=
  (star (localPair fit U i j b b 0 1 + localPair fit U i j b b 2 3) *
    (localPair fit U i j b b 0 1 + localPair fit U i j b b 2 3))/2

def distinctBlockLoss (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (i j : ButterflyMode levels) (b c : Fin blocks) : ℂ :=
  (∑ e : Fin 4, ∑ f : Fin 4,
    star (localPair fit U i j b c e f) * localPair fit U i j b c e f)/4

lemma sameSlotAverage (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (i j : ButterflyMode levels) (b : Fin blocks) :
    slotAverage fit U i j (blockSlot b 0) (blockSlot b 1) =
      coherentBlockLoss fit U i j b := by
  unfold slotAverage coherentBlockLoss
  rw [show _ = _ from average_sameBlock fit U i j b]
  simp only [Fin.sum_univ_two]
  rfl

lemma distinctSlotAverage_sum (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (i j : ButterflyMode levels) (b c : Fin blocks) (hbc : b≠c) :
    (∑ e : Fin 2, ∑ f : Fin 2,
        slotAverage fit U i j (blockSlot b e) (blockSlot c f)) =
      distinctBlockLoss fit U i j b c := by
  have h (e f : Fin 2) : slotAverage fit U i j (blockSlot b e) (blockSlot c f) =
      (∑ h : Fin 2, ∑ k : Fin 2,
        star (localPair fit U i j b c (localChoice h e) (localChoice k f)) *
          localPair fit U i j b c (localChoice h e) (localChoice k f))/4 :=
    average_distinctBlock fit U i j b c hbc e f
  simp_rw [h]
  unfold distinctBlockLoss
  simp only [← Finset.sum_div]
  congr 1
  simp only [Fin.sum_univ_two, Fin.sum_univ_four]
  have he (a b : Fin 2) : localChoice a b = finProdFinEquiv (a,b) := by
    apply Fin.ext
    change 2*a.val+b.val = b.val+2*a.val
    omega
  simp only [he]
  -- finite 2x2 choices and 4 active labels enumerate the same pairs
  norm_num [finProdFinEquiv]
  ring

theorem frozenLoss_blocks (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (hU : Uᴴ*U=1) {i j : ButterflyMode levels} (hij : i ≠ j) :
    (butterflyLoss fit U i j : ℂ) =
      (∑ b : Fin blocks, coherentBlockLoss fit U i j b) +
      ∑ b : Fin blocks, ∑ c : Fin blocks,
        if b<c then distinctBlockLoss fit U i j b c else 0 := by
  classical
  rw [loss_eq_slotAverage fit U hU hij]
  let e := blockSlotEquiv blocks
  let F (r s : Fin (2*blocks)) := if r<s then slotAverage fit U i j r s else 0
  change (∑ r, ∑ s, F r s) = _
  have h : (∑ r, ∑ s, F r s) =
      ∑ b : Fin blocks, ∑ u : Fin 2, ∑ c : Fin blocks, ∑ v : Fin 2,
        F (blockSlot b u) (blockSlot c v) := by
    rw [← e.sum_comp (fun r => ∑ s, F r s), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro u _
    rw [← e.sum_comp (fun s => F (e (b,u)) s), Fintype.sum_prod_type]
    simp only [e, blockSlotEquiv_apply]
  rw [h]
  have hswap : (∑ b : Fin blocks, ∑ u : Fin 2, ∑ c : Fin blocks, ∑ v : Fin 2,
        F (blockSlot b u) (blockSlot c v)) =
      ∑ b : Fin blocks, ∑ c : Fin blocks, ∑ u : Fin 2, ∑ v : Fin 2,
        F (blockSlot b u) (blockSlot c v) := Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
  rw [hswap]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  have hb : (∑ c : Fin blocks, if c=b then coherentBlockLoss fit U i j b else 0) =
      coherentBlockLoss fit U i j b := by simp
  rw [← hb]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  unfold F
  simp only [blockSlot_lt_iff]
  rcases lt_trichotomy b c with hbc | hbc | hbc
  · simp only [hbc, true_or, ite_true, hbc.ne.symm, ite_false, zero_add]
    exact distinctSlotAverage_sum fit U i j b c hbc.ne
  · subst c
    simp only [lt_irrefl, true_and, false_or, ite_true, ite_false, add_zero]
    simp only [Fin.sum_univ_two]
    norm_num
    exact sameSlotAverage fit U i j b
  · simp [hbc.ne,hbc.ne',hbc.not_gt]

end ButterflyVariance
