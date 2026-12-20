import RotationLoss

open Matrix Function
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

variable {K blocks : ℕ}

def gateMode (lev : Fin (K+1)) (g : ButterflyPairLabel lev) (b : Fin 2) :
    ButterflyMode (K+1) :=
  fun l => if h : l = lev then b else g ⟨l,h⟩

lemma gateMode_bit (lev : Fin (K+1)) (g : ButterflyPairLabel lev) (b : Fin 2) :
    gateMode lev g b lev = b := by simp [gateMode]

lemma gateMode_offBit (lev : Fin (K+1)) (g : ButterflyPairLabel lev) (b : Fin 2)
    {l : Fin (K+1)} (hl : l ≠ lev) : gateMode lev g b l = g ⟨l,hl⟩ := by
  simp [gateMode, hl]

lemma gateMode_ne (lev : Fin (K+1)) (g : ButterflyPairLabel lev) :
    gateMode lev g 0 ≠ gateMode lev g 1 := by
  intro h
  have hb := congrFun h lev
  simp [gateMode_bit] at hb

lemma eq_gateMode (lev : Fin (K+1)) (g : ButterflyPairLabel lev) (row : ButterflyMode (K+1))
    (h : ∀ l (hl : l ≠ lev), row l = g ⟨l,hl⟩) :
    row = gateMode lev g (row lev) := by
  funext l
  by_cases hl : l = lev
  · subst l
    rw [gateMode_bit]
  · exact (h l hl).trans (gateMode_offBit lev g (row lev) hl).symm

lemma gate_cols {lev : Fin (K+1)} {g : ButterflyPairLabel lev}
    (col : ButterflyMode (K+1))
    (hm : ∀ bit, bit ≠ lev → gateMode lev g 0 bit = col bit) :
    col = gateMode lev g 0 ∨ col = gateMode lev g 1 := by
  have h := eq_gateMode lev g col (fun l hl => (hm l hl).symm.trans (gateMode_offBit _ _ _ hl))
  have hc : col lev = 0 ∨ col lev = 1 := by
    generalize col lev = b
    fin_cases b <;> simp
  rcases hc with hc | hc
  · exact Or.inl (by simpa only [hc] using h)
  · exact Or.inr (by simpa only [hc] using h)

lemma update_rotation_rows (lev : Fin (K+1)) (g : ButterflyPairLabel lev)
    (angles : ButterflyAngles (K+1)) (θ : ℝ)
    (V : Matrix (ButterflyMode (K+1)) (ButterflyMode (K+1)) ℂ) :
    butterflyRotation (update angles (Sum.inl ⟨lev,g⟩) θ) lev * V =
      rotateRows (butterflyRotation (update angles (Sum.inl ⟨lev,g⟩) 0) lev * V)
        (gateMode lev g 0) (gateMode lev g 1) θ := by
  classical
  let u := gateMode lev g 0
  let v := gateMode lev g 1
  have huv : u ≠ v := gateMode_ne lev g
  change butterflyRotation (update angles (Sum.inl ⟨lev,g⟩) θ) lev * V =
    rotateRows (butterflyRotation (update angles (Sum.inl ⟨lev,g⟩) 0) lev * V) u v θ
  have row_u (t : ℝ) (c : ButterflyMode (K+1)) :
      butterflyRotation (update angles (Sum.inl ⟨lev,g⟩) t) lev u c =
        if c = u then (Real.cos t : ℂ) else if c = v then -(Real.sin t : ℂ) else 0 := by
    unfold butterflyRotation
    by_cases hm : ∀ bit (hb : bit ≠ lev), u bit = c bit
    · rw [ite_eq_left hm]
      have hg : (fun b : { bit : Fin (K+1) // bit ≠ lev } => c b.1) = g :=
        funext (fun b => (hm b.1 b.2).symm.trans (gateMode_offBit _ _ _ b.2))
      dsimp only
      rw [hg, update_self]
      have hu : u lev = 0 := gateMode_bit _ _ _
      have hv : v lev = 1 := gateMode_bit _ _ _
      have hc : c = u ∨ c = v := gate_cols c hm
      rcases hc with hc | hc
      · rw [hc]
        simp
      · rw [hc]
        simp [hu, hv, huv.symm]
    · have hcu : c ≠ u := by rintro rfl; exact hm (fun _ _ => rfl)
      have hcv : c ≠ v := by
        rintro rfl
        exact hm (fun l hl => (gateMode_offBit _ _ _ hl).trans (gateMode_offBit _ _ _ hl).symm)
      simp [hm,hcu,hcv]
  have row_v (t : ℝ) (c : ButterflyMode (K+1)) :
      butterflyRotation (update angles (Sum.inl ⟨lev,g⟩) t) lev v c =
        if c = v then (Real.cos t : ℂ) else if c = u then (Real.sin t : ℂ) else 0 := by
    unfold butterflyRotation
    by_cases hm : ∀ bit (hb : bit ≠ lev), v bit = c bit
    · have hm' (bit : Fin (K+1)) (hb : bit ≠ lev) : u bit = c bit :=
        (gateMode_offBit _ _ _ hb).trans ((gateMode_offBit _ _ _ hb).symm.trans (hm bit hb))
      rw [ite_eq_left hm]
      have hg : (fun b : { bit : Fin (K+1) // bit ≠ lev } => c b.1) = g :=
        funext (fun b => (hm b.1 b.2).symm.trans (gateMode_offBit _ _ _ b.2))
      dsimp only
      rw [hg, update_self]
      have hu : u lev = 0 := gateMode_bit _ _ _
      have hv : v lev = 1 := gateMode_bit _ _ _
      have hc : c = u ∨ c = v := gate_cols c hm'
      rcases hc with hc | hc
      · rw [hc]
        simp [hu, hv, huv]
      · rw [hc]
        simp
    · have hcv : c ≠ v := by rintro rfl; exact hm (fun _ _ => rfl)
      have hcu : c ≠ u := by
        rintro rfl
        exact hm (fun l hl => (gateMode_offBit _ _ _ hl).trans (gateMode_offBit _ _ _ hl).symm)
      simp [hm,hcv,hcu]
  have mul_u (t : ℝ) (c : ButterflyMode (K+1)) :
      (butterflyRotation (update angles (Sum.inl ⟨lev,g⟩) t) lev * V) u c =
        (Real.cos t : ℂ) * V u c - (Real.sin t : ℂ) * V v c := by
    simp only [Matrix.mul_apply, row_u, ite_mul, zero_mul]
    have h (j : ButterflyMode (K+1)) : (if j = u then (Real.cos t : ℂ) * V j c
        else if j = v then (-(Real.sin t : ℂ)) * V j c else 0) =
        (if j = u then (Real.cos t : ℂ) * V j c else 0) +
        (if j = v then (-(Real.sin t : ℂ)) * V j c else 0) := by
      by_cases hu : j = u
      · subst j; simp [huv]
      · simp [hu]
    simp_rw [h, Finset.sum_add_distrib]
    simp [sub_eq_add_neg]
  have mul_v (t : ℝ) (c : ButterflyMode (K+1)) :
      (butterflyRotation (update angles (Sum.inl ⟨lev,g⟩) t) lev * V) v c =
        (Real.sin t : ℂ) * V u c + (Real.cos t : ℂ) * V v c := by
    simp only [Matrix.mul_apply, row_v, ite_mul, zero_mul]
    have h (j : ButterflyMode (K+1)) : (if j = v then (Real.cos t : ℂ) * V j c
        else if j = u then (Real.sin t : ℂ) * V j c else 0) =
        (if j = u then (Real.sin t : ℂ) * V j c else 0) +
        (if j = v then (Real.cos t : ℂ) * V j c else 0) := by
      by_cases hv : j = v
      · subst j; simp [huv.symm]
      · simp [hv]
    simp_rw [h, Finset.sum_add_distrib]
    simp
  apply Matrix.ext
  intro r c
  by_cases hr : r = u
  · subst r
    simp [rotateRows, huv, Pi.smul_apply, mul_u, mul_v]
  · by_cases hs : r = v
    · subst r
      simp [rotateRows, Pi.smul_apply, mul_u, mul_v]
    · simp only [rotateRows, updateRow_ne hr, updateRow_ne hs, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro j _
      apply congrArg (fun z : ℂ => z * V j c)
      unfold butterflyRotation
      by_cases h : ∀ bit (hb : bit ≠ lev), r bit = j bit
      · have hn : (fun b : { bit : Fin (K+1) // bit ≠ lev } => j b.1) ≠ g := by
          intro he
          have hrow := eq_gateMode lev g r (fun l hl => (h l hl).trans (congrFun he ⟨l,hl⟩))
          have hbit : r lev = 0 ∨ r lev = 1 := by
            generalize r lev = b
            fin_cases b <;> simp
          rcases hbit with hb | hb
          · exact hr (by simpa only [hb] using hrow)
          · exact hs (by simpa only [hb] using hrow)
        have hidx : (Sum.inl ⟨lev,fun b => j b.1⟩ : ButterflyAngleIndex (K+1)) ≠ Sum.inl ⟨lev,g⟩ := by
          intro he
          apply hn
          simpa using he
        simp only [update_of_ne hidx]
      · simp only [h, ite_false]

end ButterflyVariance
