import RelativeWeightedSum

open Finset
open scoped BigOperators

namespace ButterflyWalsh

variable {d : ℕ}

noncomputable def splitMode (a : ButterflyMode (2+d)) : Mode d :=
  (Equiv.ofBijective joinMode ⟨joinMode_injective,joinMode_surjective⟩).symm a

theorem join_splitMode (a : ButterflyMode (2+d)) : joinMode (splitMode a) = a :=
  (Equiv.ofBijective joinMode ⟨joinMode_injective,joinMode_surjective⟩).apply_symm_apply a

theorem split_joinMode (a : Mode d) : splitMode (joinMode a) = a :=
  (Equiv.ofBijective joinMode ⟨joinMode_injective,joinMode_surjective⟩).symm_apply_apply a

noncomputable def relativeMode (p a : ButterflyMode (2+d)) : Mode d :=
  splitMode (bitTranslate p a)

theorem relativeMode_eq (p a : ButterflyMode (2+d)) :
    relativeMode p a = modeXor (splitMode a) (splitMode p) := by
  apply joinMode_injective
  rw [relativeMode,join_splitMode,joinMode_xor,join_splitMode,join_splitMode]
  rfl

theorem relativeMode_self (p : ButterflyMode (2+d)) : relativeMode p p = (0,0) := by
  rw [relativeMode_eq,modeXor_self]

theorem relativeMode_ne {p a : ButterflyMode (2+d)} (h : a≠p) : relativeMode p a ≠ (0,0) := by
  intro e
  apply h
  apply (bitTranslate p).injective
  have he : relativeMode p a = relativeMode p p := e.trans (relativeMode_self p).symm
  simpa only [relativeMode,join_splitMode] using congrArg joinMode he

noncomputable def relativeComponent
    (f : ℕ → Fin 4 → Fin 4 → Fin 4 → Bits d → Bits d → Bits d → ℝ)
    (B : ℕ) (p c a b : ButterflyMode (2+d)) : ℂ :=
  let x := relativeMode p c
  let y := relativeMode p a
  let z := relativeMode p b
  (f B x.1 y.1 z.1 x.2 y.2 z.2 : ℂ)/((2:ℂ)^(2+d))^2

theorem relativeComponents_sum (B : ℕ) (p c a b : ButterflyMode (2+d)) :
    normalizedSpread B (splitMode p) (splitMode c) (splitMode a) (splitMode b) =
      relativeComponent spreadConnected B p c a b +
      relativeComponent spreadForward B p c a b +
      relativeComponent spreadBackward B p c a b := by
  rw [← normalizedSpread_xor B _ _ _ _ (splitMode p), modeXor_self,
      ← relativeMode_eq, ← relativeMode_eq, ← relativeMode_eq]
  rcases h1 : relativeMode p c with ⟨cl,ch⟩
  rcases h2 : relativeMode p a with ⟨al,ah⟩
  rcases h3 : relativeMode p b with ⟨bl,bh⟩
  change normalizedSpread B (0, fun _ => 0) (cl,ch) (al,ah) (bl,bh) = _
  rw [normalizedSpread_first_zero]
  simp only [relativeComponent,h1,h2,h3,spreadNumerator,Complex.ofReal_add,add_div]

theorem normSq_component (f : ℝ) :
    Complex.normSq ((f:ℂ)/((2:ℂ)^(2+d))^2) = f^2/((2:ℝ)^(2+d))^4 := by
  rw [Complex.normSq_div,Complex.normSq_ofReal,map_pow,map_pow]
  have h : Complex.normSq (2:ℂ) = (2:ℝ)^2 := by norm_num [Complex.normSq_apply]
  rw [h, ← pow_mul, ← pow_mul, ← pow_mul]
  congr 1
  · ring
  · congr 1; omega

theorem relativeComponent_connected_bound (B : ℕ) (p c a b : ButterflyMode (2+d)) :
    Complex.normSq (relativeComponent spreadConnected B p c a b) ≤
      64*(B:ℝ)^2 / ((2:ℝ)^(2+d))^4 := by
  unfold relativeComponent
  rw [normSq_component]
  have h := spreadConnected_bound B (relativeMode p c).1 (relativeMode p a).1
     (relativeMode p b).1 (relativeMode p c).2 (relativeMode p a).2 (relativeMode p b).2
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [←sq_abs]
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith only [he]

theorem relativeWeight_eq (B : ℕ) (p a : ButterflyMode (2+d)) :
    relativeWeight B p a = if (relativeMode p a).1=0 ∧ (relativeMode p a).2≠0
      then (prefixTransform B (relativeMode p a).2)^2 else 0 := by
  unfold relativeWeight
  rw [← join_splitMode (bitTranslate p a), highWeight_join]
  rfl

end ButterflyWalsh
