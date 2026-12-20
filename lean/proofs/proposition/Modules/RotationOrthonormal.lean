import RotationUnitary
open Matrix Function Finset
open scoped BigOperators
namespace ButterflyWalsh
variable {K : ℕ}

theorem rotation_row_sum (angles : ButterflyAngles K) (s : Fin K) (r : ButterflyMode K) :
    ∑ c, Complex.normSq (butterflyRotation angles s r c) = 1 := by
  classical
  let z := flipBit s r
  have hne : z ≠ r := flipBit_ne s r
  have he (c : ButterflyMode K) : Complex.normSq (butterflyRotation angles s r c) =
      (if c=r then Real.cos (rotationAngle angles s r)^2 else 0) +
        (if c=z then Real.sin (rotationAngle angles s r)^2 else 0) := by
    by_cases hc : c=r
    · subst c
      rw [rotation_apply_diag,Complex.normSq_ofReal,← pow_two]
      simp [hne.symm]
    · by_cases hz : c=z
      · subst c
        rw [rotation_apply_flip]
        split <;> simp only [Complex.normSq_neg,Complex.normSq_ofReal,← pow_two,
          ite_true,zero_add]
      · rw [rotation_apply_zero angles s r c hc hz,Complex.normSq_zero,
          ite_eq_right hc,ite_eq_right hz,add_zero]
  simp_rw [he,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  linarith [Real.sin_sq_add_cos_sq (rotationAngle angles s r)]

theorem rotation_row_orthogonal (angles : ButterflyAngles K) (s : Fin K)
    (r u : ButterflyMode K) (hru : r≠u) :
    ∑ c, butterflyRotation angles s r c * star (butterflyRotation angles s u c) = 0 := by
  classical
  let z := flipBit s r
  have hne : z ≠ r := flipBit_ne s r
  by_cases hu : u=z
  · subst u
    have hsum : (∑ c, butterflyRotation angles s r c *
        star (butterflyRotation angles s z c)) =
        butterflyRotation angles s r r * star (butterflyRotation angles s z r) +
        butterflyRotation angles s r z * star (butterflyRotation angles s z z) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({r,z} : Finset _)) (fun c _ hc => ?_)]
      · rw [Finset.sum_insert (by simpa using hne.symm), Finset.sum_singleton]
      · have h : c≠r ∧ c≠z := by simpa using hc
        rw [rotation_apply_zero angles s r c h.1 h.2,zero_mul]
    rw [hsum, rotation_apply_diag, rotation_apply_diag, rotation_apply_flip]
    have hz : flipBit s z = r := flipBit_involutive s r
    have hzr := rotation_apply_flip angles s z
    rw [hz] at hzr
    rw [hzr]
    rw [show rotationAngle angles s z=rotationAngle angles s r from rotationAngle_flip angles s r]
    have hrz : z s ≠ r s := flipBit_at s r
    generalize r s = x at hrz ⊢
    generalize z s = y at hrz ⊢
    have hb (v : Fin 2) : v=0 ∨ v=1 := by fin_cases v <;> decide
    rcases hb x with hx|hx
    · rcases hb y with hy|hy
      · exact (hrz (hy.trans hx.symm)).elim
      · rw [hx,hy]; norm_num only [Fin.zero_ne_one, (show (1 : Fin 2) ≠ 0 by decide), ite_true, ite_false, star_neg, Complex.star_def, Complex.conj_ofReal]; ring
    · rcases hb y with hy|hy
      · rw [hx,hy]; norm_num only [Fin.zero_ne_one, (show (1 : Fin 2) ≠ 0 by decide), ite_true, ite_false, star_neg, Complex.star_def, Complex.conj_ofReal]; ring
      · exact (hrz (hy.trans hx.symm)).elim
  · apply Finset.sum_eq_zero
    intro c hc
    by_cases hcr : c=r
    · subst c
      have h : r ≠ flipBit s u := by
        intro h
        apply hu
        change u = flipBit s r
        rw [h,flipBit_involutive]
      rw [rotation_apply_zero angles s u r hru h,star_zero,mul_zero]
    · by_cases hcz : c=z
      · subst c
        have h : z ≠ flipBit s u := by
          intro h
          apply hru
          have hh := congrArg (flipBit s) h
          exact by simpa only [z,flipBit_involutive] using hh
        rw [rotation_apply_zero angles s u z (Ne.symm hu) h,star_zero,mul_zero]
      · rw [rotation_apply_zero angles s r c hcr hcz,zero_mul]

end ButterflyWalsh
