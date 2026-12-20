import JointPathIntegral

open MeasureTheory Finset
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

variable {K : ℕ}

theorem gate_overlap_iff (i a j b : ButterflyMode K) (s : Fin K) :
    pathGate i a s = pathGate j b s ↔
      (∀ k : Fin K, k.val < s.val → i k=j k) ∧
      (∀ k : Fin K, s.val < k.val → a k=b k) := by
  constructor
  · intro he
    have hg : (fun k : {k : Fin K // k ≠ s} => pathMode i a s.val k.val) =
        fun k : {k : Fin K // k ≠ s} => pathMode j b s.val k.val := by
      simpa only [pathGate, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] using he
    refine ⟨?_,?_⟩
    · intro k hk
      have hks : k ≠ s := fun h => (ne_of_lt hk) (congrArg Fin.val h)
      simpa [pathMode,hk] using congrFun hg ⟨k,hks⟩
    · intro k hk
      have hks : k ≠ s := fun h => (ne_of_gt hk) (congrArg Fin.val h)
      have hn : ¬ k.val < s.val := not_lt_of_gt hk
      simpa [pathMode,hn] using congrFun hg ⟨k,hks⟩
  · rintro ⟨hi,ha⟩
    unfold pathGate
    congr 2
    funext k
    by_cases hk : k.val.val < s.val
    · simp only [pathMode,hk,ite_true]
      exact hi k.val hk
    · have hne : k.val.val ≠ s.val := fun h => k.2 (Fin.ext h)
      have hh : s.val < k.val.val := by omega
      simp only [pathMode,hk,ite_false]
      exact ha k.val hh

theorem moment_same_row (i a b : ButterflyMode K) (t : Fin K)
    (hdef : a t ≠ b t) (htop : ∀ k : Fin K, t.val < k.val → a k=b k) (s : Fin K) :
    jointAngleMoment (pathGate i a s) (pathGate i b s)
        (decide (i s=a s)) (decide (i s=b s)) =
      if s.val<t.val then 1/4 else if s=t then 1/8 else 3/8 := by
  by_cases hs : s.val<t.val
  · have hn : pathGate i a s ≠ pathGate i b s := by
      intro he
      exact hdef (((gate_overlap_iff i a i b s).mp he).2 t hs)
    simp [jointAngleMoment,hs,hn]
  · have he : pathGate i a s = pathGate i b s := by
      apply (gate_overlap_iff i a i b s).mpr
      refine ⟨fun _ _ => rfl, fun k hk => htop k (by omega)⟩
    by_cases hst : s=t
    · subst s
      have hb : decide (i t=a t) ≠ decide (i t=b t) := by
        generalize i t = x
        generalize a t = y at hdef
        generalize b t = z at hdef
        fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
      simp [jointAngleMoment,he,hb]
    · have hlt : t.val<s.val := by
        have hh : s.val ≠ t.val := fun h => hst (Fin.ext h)
        omega
      simp [jointAngleMoment,he,hs,hst,htop s hlt]

end ButterflyWalsh
