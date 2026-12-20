import ChoiceFactor

open Matrix Finset Function
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

variable {levels blocks : ℕ}

def localMode (fit : 4*blocks ≤ 2^levels) (b : Fin blocks) (e : Fin 4) :
    ButterflyMode levels :=
  finFunctionFinEquiv.symm ⟨4*b.val+e.val, by have hb := b.isLt; have he := e.isLt; omega⟩

def localPair (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (i j : ButterflyMode levels) (b c : Fin blocks) (e f : Fin 4) : ℂ :=
  U i (localMode fit b e) * U j (localMode fit c f) -
    U j (localMode fit b e) * U i (localMode fit c f)

def localChoice (e f : Fin 2) : Fin 4 :=
  ⟨2*e.val+f.val, by have he := e.isLt; have hf := f.isLt; omega⟩

lemma localMode_blockSlot (fit : 4*blocks ≤ 2^levels) (a : Fin blocks → Fin 2)
    (b : Fin blocks) (e : Fin 2) :
    finFunctionFinEquiv.symm (butterflyBlockMode fit a (blockSlot b e)) =
    localMode fit b (localChoice (a b) e) := by
  apply congrArg finFunctionFinEquiv.symm
  apply Fin.ext
  change 4*((2*b.val+e.val)/2)+2*(a (slotBlock (blockSlot b e))).val+
      (2*b.val+e.val)%2 = 4*b.val+(2*(a b).val+e.val)
  rw [slotBlock_blockSlot]
  have he := e.isLt
  omega

lemma selectedMinor_blockSlot (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (a : Fin blocks → Fin 2) (i j : ButterflyMode levels)
    (b c : Fin blocks) (e f : Fin 2) :
    selectedMinor fit U a i j (blockSlot b e) (blockSlot c f) =
      localPair fit U i j b c (localChoice (a b) e) (localChoice (a c) f) := by
  unfold selectedMinor pairMinor rowCoordinates localPair
  rw [localMode_blockSlot,localMode_blockSlot]

lemma average_sameBlock (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (i j : ButterflyMode levels) (b : Fin blocks) :
    let r := blockSlot b 0
    let s := blockSlot b 1
    (∑ a : Fin blocks → Fin 2, ∑ c : Fin blocks → Fin 2,
      (∏ t ∈ (univ.erase r).erase s, matchingDiagonal a c t) *
        star (selectedMinor fit U a i j r s) * selectedMinor fit U c i j r s) /
        (2:ℂ)^blocks =
        (star (∑ e : Fin 2, localPair fit U i j b b (localChoice e 0) (localChoice e 1)) *
        ∑ e : Fin 2, localPair fit U i j b b (localChoice e 0) (localChoice e 1)) / 2 := by
  classical
  dsimp only
  let r := blockSlot b 0
  let s := blockSlot b 1
  have hrs : r<s := by
    change 2*b.val+0 < 2*b.val+1
    omega
  have hsame : slotBlock r = slotBlock s := by
    simp [r,s,slotBlock_blockSlot]
  let F (e : Fin 2) := localPair fit U i j b b (localChoice e 0) (localChoice e 1)
  have hsum (a : Fin blocks → Fin 2) :
      (∑ c : Fin blocks → Fin 2,
        (∏ t ∈ (univ.erase r).erase s, matchingDiagonal a c t) *
          star (selectedMinor fit U a i j r s) * selectedMinor fit U c i j r s) =
        star (F (a b)) * ∑ e : Fin 2, F e := by
    simp_rw [matching_product_same hrs hsame]
    simp only [r, slotBlock_blockSlot]
    simp only [s, selectedMinor_blockSlot]
    change (∑ c : Fin blocks → Fin 2, (if ∀ k, k ≠ b → a k = c k then (1:ℂ) else 0) *
      star (F (a b)) * F (c b)) = _
    have h (c : Fin blocks → Fin 2) :
        (if ∀ k, k ≠ b → a k = c k then (1:ℂ) else 0) *
          star (F (a b)) * F (c b) =
        if ∀ k, k ≠ b → a k = c k then star (F (a b)) * F (c b) else 0 := by
      split <;> simp
    simp_rw [h]
    rw [sum_choice_matching_one b a (fun e => star (F (a b)) * F e), ← Finset.mul_sum]
  change (∑ a : Fin blocks → Fin 2, ∑ c : Fin blocks → Fin 2,
      (∏ t ∈ (univ.erase r).erase s, matchingDiagonal a c t) *
        star (selectedMinor fit U a i j r s) * selectedMinor fit U c i j r s) / (2:ℂ)^blocks = _
  simp_rw [hsum]
  rw [← Finset.sum_mul, sum_choice_single b (fun e => star (F e)), ← star_sum]
  have hb : 1 ≤ blocks := by have h := b.isLt; omega
  have hp : (2:ℂ)^blocks = 2 * 2^(blocks-1) := by
    conv_lhs => rw [show blocks=(blocks-1)+1 by omega, pow_succ, mul_comm]
  rw [hp]
  field_simp
  rfl

lemma average_distinctBlock (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (i j : ButterflyMode levels) (b c : Fin blocks) (hbc : b ≠ c) (e f : Fin 2) :
    let r := blockSlot b e
    let s := blockSlot c f
    (∑ a : Fin blocks → Fin 2, ∑ d : Fin blocks → Fin 2,
      (∏ t ∈ (univ.erase r).erase s, matchingDiagonal a d t) *
        star (selectedMinor fit U a i j r s) * selectedMinor fit U d i j r s) /
        (2:ℂ)^blocks =
      (∑ h : Fin 2, ∑ k : Fin 2,
        star (localPair fit U i j b c (localChoice h e) (localChoice k f)) *
          localPair fit U i j b c (localChoice h e) (localChoice k f)) / 4 := by
  classical
  dsimp only
  let r := blockSlot b e
  let s := blockSlot c f
  have hblock : slotBlock r ≠ slotBlock s := by
    simpa only [r,s,slotBlock_blockSlot] using hbc
  have hrs : r ≠ s := fun h => hblock (congrArg slotBlock h)
  let F (h k : Fin 2) := localPair fit U i j b c (localChoice h e) (localChoice k f)
  have hsum (a : Fin blocks → Fin 2) :
      (∑ d : Fin blocks → Fin 2,
        (∏ t ∈ (univ.erase r).erase s, matchingDiagonal a d t) *
          star (selectedMinor fit U a i j r s) * selectedMinor fit U d i j r s) =
        star (F (a b) (a c)) * F (a b) (a c) := by
    simp_rw [matching_product_distinct hrs hblock]
    simp_rw [show ∀ d : Fin blocks → Fin 2, _ from fun d =>
      show (if a=d then (1:ℂ) else 0) * star (selectedMinor fit U a i j r s) *
        selectedMinor fit U d i j r s =
        if a=d then star (selectedMinor fit U a i j r s) * selectedMinor fit U d i j r s else 0 by
          split <;> simp]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, r,s,selectedMinor_blockSlot,F]
  change (∑ a : Fin blocks → Fin 2, ∑ d : Fin blocks → Fin 2,
        (∏ t ∈ (univ.erase r).erase s, matchingDiagonal a d t) *
          star (selectedMinor fit U a i j r s) * selectedMinor fit U d i j r s) / (2:ℂ)^blocks = _
  simp_rw [hsum]
  rw [sum_choice_two_distinct b c hbc (fun h k => star (F h k)* F h k)]
  have hb : 2 ≤ blocks := by
    have h1 := b.isLt
    have h2 := c.isLt
    have hn : b.val ≠ c.val := fun h => hbc (Fin.ext h)
    omega
  have hp : (2:ℂ)^blocks = 4 * 2^(blocks-2) := by
    conv_lhs => rw [show blocks=(blocks-2)+2 by omega, pow_add, mul_comm]
    norm_num
  rw [hp]
  field_simp
  rfl

end ButterflyVariance
