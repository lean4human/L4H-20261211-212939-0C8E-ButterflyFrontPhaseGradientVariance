import PairLoss

open Matrix Finset Function
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

variable {blocks : ℕ}

def blockSlot (b : Fin blocks) (e : Fin 2) : Fin (2*blocks) :=
  ⟨2*b.val+e.val, by have hb := b.isLt; have he := e.isLt; omega⟩

lemma slotBlock_blockSlot (b : Fin blocks) (e : Fin 2) :
    slotBlock (blockSlot b e) = b := by
  apply Fin.ext
  change (2*b.val+e.val)/2 = b.val
  have h := e.isLt
  omega

lemma blockSlot_eta (r : Fin (2*blocks)) :
    blockSlot (slotBlock r) ⟨r.val%2, by omega⟩ = r := by
  apply Fin.ext
  change 2*(r.val/2)+r.val%2 = r.val
  omega

lemma slotPair_sameBlock {r s : Fin (2*blocks)} (hrs : r<s)
    (h : slotBlock r = slotBlock s) :
    r=blockSlot (slotBlock r) 0 ∧ s=blockSlot (slotBlock r) 1 := by
  have he := congrArg Fin.val h
  change r.val/2 = s.val/2 at he
  constructor
  · apply Fin.ext
    change r.val = 2*(r.val/2)+0
    omega
  · apply Fin.ext
    change s.val = 2*(r.val/2)+1
    omega

lemma matching_product_same {r s : Fin (2*blocks)} (hrs : r<s)
    (h : slotBlock r = slotBlock s) (a b : Fin blocks → Fin 2) :
    (∏ t ∈ (univ.erase r).erase s, matchingDiagonal a b t) =
      if ∀ c : Fin blocks, c ≠ slotBlock r → a c = b c then 1 else 0 := by
  classical
  have hpair := slotPair_sameBlock hrs h
  by_cases ha : ∀ c : Fin blocks, c ≠ slotBlock r → a c = b c
  · rw [ite_eq_left ha]
    apply Finset.prod_eq_one
    intro t ht
    simp only [mem_erase, mem_univ, and_true] at ht
    have hn : slotBlock t ≠ slotBlock r := by
      intro he
      have hv := congrArg Fin.val he
      have hr := congrArg Fin.val hpair.1
      have hs := congrArg Fin.val hpair.2
      change t.val/2 = r.val/2 at hv
      change r.val = 2*(r.val/2)+0 at hr
      change s.val = 2*(r.val/2)+1 at hs
      have ht' : t.val = r.val ∨ t.val = s.val := by omega
      exact ht'.elim (fun he => ht.2 (Fin.ext he)) (fun he => ht.1 (Fin.ext he))
    simp [matchingDiagonal, ha _ hn]
  · push Not at ha
    obtain ⟨c,hc,hab⟩ := ha
    rw [ite_eq_right (fun ha => hab (ha c hc))]
    apply Finset.prod_eq_zero (i := blockSlot c 0)
    · simp only [mem_erase, mem_univ, and_true]
      have ht := slotBlock_blockSlot c 0
      constructor
      · intro he; exact hc (by rw [←ht, he, ←h])
      · intro he; exact hc (by rw [←ht, he])
    · simp [matchingDiagonal, slotBlock_blockSlot, hab]

lemma matching_product_distinct {r s : Fin (2*blocks)} (_hrs : r ≠ s)
    (h : slotBlock r ≠ slotBlock s) (a b : Fin blocks → Fin 2) :
    (∏ t ∈ (univ.erase r).erase s, matchingDiagonal a b t) =
      if a=b then 1 else 0 := by
  classical
  by_cases he : a=b
  · subst b
    simp [matchingDiagonal]
  · rw [ite_eq_right he]
    obtain ⟨c,hc⟩ : ∃ c, a c ≠ b c := by
      by_contra! h'; exact he (funext h')
    have hex : ∃ t : Fin (2*blocks), t ≠ r ∧ t ≠ s ∧ slotBlock t=c := by
      let t0 := blockSlot c 0
      let t1 := blockSlot c 1
      have h01 : t0 ≠ t1 := by
        intro h'; have hh := congrArg Fin.val h'
        change 2*c.val+0 = 2*c.val+1 at hh
        omega
      have hb0 : slotBlock t0=c := slotBlock_blockSlot c 0
      have hb1 : slotBlock t1=c := slotBlock_blockSlot c 1
      by_cases ht : t0=r
      · refine ⟨t1,fun he => h01 (ht.trans he.symm),?_,hb1⟩
        intro he
        exact h (by rw [←ht,←he,hb0,hb1])
      · by_cases hu : t0=s
        · refine ⟨t1,?_,fun he => h01 (hu.trans he.symm),hb1⟩
          intro he
          exact h (by rw [←he,←hu,hb0,hb1])
        · exact ⟨t0,ht,hu,hb0⟩
    obtain ⟨t,htr,hts,ht⟩ := hex
    apply Finset.prod_eq_zero (i := t)
    · simp [htr,hts]
    · simp [matchingDiagonal,ht,hc]

lemma sum_choice_single (c : Fin blocks) (F : Fin 2 → ℂ) :
    (∑ a : Fin blocks → Fin 2, F (a c)) =
      ((2:ℂ)^(blocks-1)) * (∑ e : Fin 2, F e) := by
  classical
  let e := Equiv.funSplitAt c (Fin 2)
  have h := Fintype.sum_equiv e (fun a => F (a c)) (fun p => F p.1)
    (fun _ => rfl)
  rw [Fintype.sum_prod_type] at h
  rw [h]
  have hc : Fintype.card { b : Fin blocks // b ≠ c } = blocks-1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hc,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]

lemma sum_choice_matching_one (c : Fin blocks) (a : Fin blocks → Fin 2) (F : Fin 2 → ℂ) :
    (∑ b : Fin blocks → Fin 2, if ∀ k, k ≠ c → a k = b k then F (b c) else 0) =
      ∑ e : Fin 2, F e := by
  classical
  let e := Equiv.funSplitAt c (Fin 2)
  let tail : {b : Fin blocks // b ≠ c} → Fin 2 := fun b => a b
  have h := Fintype.sum_equiv e
    (fun b => if ∀ k, k ≠ c → a k = b k then F (b c) else 0)
    (fun v => if v.2 = tail then F v.1 else 0) (by
      intro b
      have hh : (∀ k, k ≠ c → a k = b k) ↔ (e b).2 = tail := by
        constructor
        · intro h
          funext k
          exact (h k k.2).symm
        · intro h k hk
          exact (congrFun h ⟨k, hk⟩).symm
      simp only [hh]
      rfl)
  rw [Fintype.sum_prod_type] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  simp

lemma sum_choice_two_distinct (c d : Fin blocks) (hcd : c ≠ d)
    (F : Fin 2 → Fin 2 → ℂ) :
    (∑ a : Fin blocks → Fin 2, F (a c) (a d)) =
      (2:ℂ)^(blocks-2) * ∑ e : Fin 2, ∑ f : Fin 2, F e f := by
  classical
  let e := Equiv.funSplitAt c (Fin 2)
  let dd : {k : Fin blocks // k ≠ c} := ⟨d, hcd.symm⟩
  let e' := Equiv.funSplitAt dd (Fin 2)
  have h := Fintype.sum_equiv e (fun a => F (a c) (a d))
    (fun v => F v.1 (v.2 dd)) (fun _ => rfl)
  rw [Fintype.sum_prod_type] at h
  rw [h]
  have ht (e0 : Fin 2) : (∑ v : {k : Fin blocks // k ≠ c} → Fin 2, F e0 (v dd)) =
      ((2:ℂ)^(blocks-2)) * ∑ f : Fin 2, F e0 f := by
    have h := Fintype.sum_equiv e' (fun v => F e0 (v dd))
      (fun v => F e0 v.1) (fun _ => rfl)
    rw [Fintype.sum_prod_type] at h
    rw [h]
    have hc : Fintype.card { k : Fin blocks // k ≠ c } = blocks-1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have hd : Fintype.card { k : {k : Fin blocks // k ≠ c} // k ≠ dd } = blocks-2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hc]
      omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hd,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  simp_rw [ht, ← Finset.mul_sum]

end ButterflyVariance
