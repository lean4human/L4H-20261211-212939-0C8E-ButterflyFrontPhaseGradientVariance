import RowPath

open Matrix Finset
open scoped BigOperators

namespace ButterflyWalsh

variable {K : ℕ}

/-- Initial s strides; the list order is decreasing as in the frozen matrix product. -/
noncomputable def pathPrefix (angles : ButterflyAngles K) (s : Fin (K+1)) :
    Matrix (ButterflyMode K) (ButterflyMode K) ℂ :=
  ((List.finRange s.val).reverse.map fun l =>
    butterflyStride angles ⟨l.val, Nat.lt_of_lt_of_le l.isLt (by exact Nat.le_of_lt_succ s.isLt)⟩).prod

theorem pathPrefix_step (angles : ButterflyAngles K) (s : Fin K) :
    pathPrefix angles s.succ = butterflyStride angles s * pathPrefix angles s.castSucc := by
  unfold pathPrefix
  simp only [Fin.val_succ, Fin.val_castSucc, List.finRange_succ_last, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
    List.singleton_append, List.prod_cons, List.map_reverse, List.map_map,
    Function.comp_def, Fin.val_last, Fin.val_castSucc]

theorem pathPrefix_zero (angles : ButterflyAngles K) :
    pathPrefix angles 0 = 1 := rfl

theorem pathPrefix_full (angles : ButterflyAngles K) :
    pathPrefix angles (Fin.last K) = butterflyCircuit angles := by
  unfold pathPrefix butterflyCircuit butterflyStride
  rfl

theorem pathPrefix_support (angles : ButterflyAngles K) (s : Fin (K+1))
    (r a : ButterflyMode K) (b : Fin K) (hb : s.val ≤ b.val) (hne : r b ≠ a b) :
    pathPrefix angles s r a = 0 := by
  induction s using Fin.induction generalizing r with
  | zero =>
    rw [pathPrefix_zero]
    refine Matrix.one_apply_ne ?_
    exact fun h => hne (congrFun h b)
  | succ s ih =>
    rw [pathPrefix_step, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro c hc
    have hsb : s.val ≠ b.val := by simp only [Fin.val_succ] at hb; omega
    by_cases hcb : c b = a b
    · have hrc : r b ≠ c b := by rwa [hcb]
      rw [stride_zero_of_off angles s r c b (fun h => hsb (congrArg Fin.val h).symm) hrc, zero_mul]
    · rw [ih c (by simp only [Fin.val_succ] at hb; simp only [Fin.val_castSucc]; omega) hcb, mul_zero]

end ButterflyWalsh
