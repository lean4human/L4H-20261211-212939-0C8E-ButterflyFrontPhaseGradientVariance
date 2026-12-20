import CrossRowIntegral

open MeasureTheory Finset
open scoped BigOperators

namespace ButterflyWalsh

variable {K : ℕ}

theorem cross_row_joint (i a j b : ButterflyMode K) (t r : Fin K)
    (hdef : a t ≠ b t) (htop : ∀ k : Fin K, t.val < k.val → a k=b k)
    (hrow : i r ≠ j r) (hbot : ∀ k : Fin K, k.val < r.val → i k=j k) :
    (∫ angles, Complex.normSq (butterflyCircuit angles i a) *
      Complex.normSq (butterflyCircuit angles j b) ∂butterflyInitialization K) =
      crossRowMoment K t.val r.val := by
  classical
  rw [joint_path_integral]
  simp_rw [moment_cross_row i a j b t r hdef htop hrow hbot]
  unfold crossRowMoment
  by_cases hrt : r.val < t.val
  · rw [ite_eq_left hrt]
    have ha (s : Fin K) : ¬ (t.val ≤ s.val ∧ s.val ≤ r.val) := by omega
    simp_rw [ite_eq_right (ha _)]
    simp [Finset.prod_const, one_div]
  · rw [ite_eq_right hrt]
    by_cases htr : t.val=r.val
    · have he : t=r := Fin.ext htr
      subst r
      rw [ite_eq_left rfl]
      have hf (s : Fin K) :
          (if t.val ≤ s.val ∧ s.val ≤ t.val then
            if (s=t ∧ s≠t) ∨ (s=t ∧ s≠t) then (1:ℝ)/8 else 3/8 else 1/4) =
          (1:ℝ)/4 * (if s=t then 3/2 else 1) := by
        by_cases hs : s=t
        · subst s; norm_num
        · have hv : s.val ≠ t.val := fun he => hs (Fin.ext he)
          have hn : ¬ (t.val ≤ s.val ∧ s.val ≤ t.val) := by omega
          rw [ite_eq_right hn]; simp [hs]
      simp_rw [hf,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rw [Finset.prod_eq_single t]
      · simp [one_div]
      · intro s hs hne; simp [hne]
      · simp
    · rw [ite_eq_right htr]
      have ht : t<r := by
        exact Fin.lt_def.mpr (by omega)
      have hf (s : Fin K) :
          (if t.val ≤ s.val ∧ s.val ≤ r.val then
            if (s=t ∧ s≠r) ∨ (s=r ∧ s≠t) then (1:ℝ)/8 else 3/8 else 1/4) =
          (1:ℝ)/4 * (if s=t then 1/2 else 1) * (if s=r then 1/2 else 1) *
            (if t<s ∧ s<r then 3/2 else 1) := by
        by_cases hst : s=t
        · subst s; norm_num [ht.le,ht.ne]
        · by_cases hsr : s=r
          · subst s; norm_num [ht.le,ht.ne.symm]
          · have hv₁ : s.val ≠ t.val := fun he => hst (Fin.ext he)
            have hv₂ : s.val ≠ r.val := fun he => hsr (Fin.ext he)
            by_cases hi : t<s ∧ s<r
            · have hle : t.val ≤ s.val ∧ s.val ≤ r.val := ⟨hi.1.le,hi.2.le⟩
              norm_num [hle,hst,hsr,hi]
            · have hn : ¬(t.val ≤ s.val ∧ s.val ≤ r.val) := by
                intro h
                apply hi
                exact ⟨Fin.lt_def.mpr (by omega),Fin.lt_def.mpr (by omega)⟩
              rw [ite_eq_right hn]; norm_num [hst,hsr,hi]
      simp_rw [hf, Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      have hs (x : Fin K) : ∏ s : Fin K, (if s=x then (1:ℝ)/2 else 1) = 1/2 := by
        rw [Finset.prod_eq_single x]
        · simp
        · intro s hs hne; simp [hne]
        · simp
      rw [hs,hs,← Finset.prod_filter]
      have he : Finset.univ.filter (fun s : Fin K => t<s ∧ s<r) = Finset.Ioo t r := by
        ext s; simp
      rw [he,Finset.prod_const,Fin.card_Ioo]
      ring

end ButterflyWalsh
