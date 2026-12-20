import PathProduct

open Matrix Finset
open scoped BigOperators

namespace ButterflyWalsh

variable {K : ℕ}

noncomputable def pathFactor (angles : ButterflyAngles K) (i a : ButterflyMode K) (s : Fin K) : ℂ :=
  butterflyStride angles s (pathMode i a (s.val+1)) (pathMode i a s.val)

theorem pathPrefix_at_path (angles : ButterflyAngles K) (i a : ButterflyMode K) (s : Fin (K+1)) :
    pathPrefix angles s (pathMode i a s.val) a =
      ∏ l : Fin s.val, pathFactor angles i a
        ⟨l.val, l.isLt.trans_le (Nat.le_of_lt_succ s.isLt)⟩ := by
  classical
  induction s using Fin.induction with
  | zero => change pathPrefix angles 0 (pathMode i a 0) a = ∏ l : Fin 0, _; simp [pathPrefix_zero]
  | succ s ih =>
    rw [pathPrefix_step, Matrix.mul_apply]
    rw [Finset.sum_eq_single (pathMode i a s.val)]
    · simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
      rw [ih, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, pathFactor]
      ring
    · intro c hc hne
      by_contra h
      have hs := mul_ne_zero_iff.mp h
      apply hne
      funext b
      by_cases hb : b.val < s.val
      · have hbs : b ≠ s := fun he => (ne_of_lt hb) (congrArg Fin.val he)
        have he : (pathMode i a (s.val+1)) b = c b := by
          by_contra hne'
          exact hs.1 (stride_zero_of_off angles s _ c b hbs hne')
        have h1 : (pathMode i a (s.val+1)) b = i b := by simp [pathMode, show b.val < s.val+1 by omega]
        rw [h1] at he
        exact he.symm.trans (by simp [pathMode,hb])
      · have he : c b = a b := by
          by_contra hne'
          exact hs.2 (pathPrefix_support angles s.castSucc c a b (by simpa using Nat.le_of_not_gt hb) hne')
        exact he.trans (by simp [pathMode,hb])
    · simp

theorem butterflyCircuit_unique_path (angles : ButterflyAngles K) (i a : ButterflyMode K) :
    butterflyCircuit angles i a = ∏ s : Fin K, pathFactor angles i a s := by
  simpa only [pathPrefix_full, Fin.val_last, pathMode_top] using
    pathPrefix_at_path angles i a (Fin.last K)

end ButterflyWalsh
