import PathMoments

open MeasureTheory Finset
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

variable {K : ℕ}

noncomputable def jointAngleMoment (g h : ButterflyAngleIndex K) (b c : Bool) : ℝ :=
  if g=h then (if b=c then 3/8 else 1/8) else 1/4

theorem gate_same_level (i a j b : ButterflyMode K) (s t : Fin K)
    (he : pathGate i a s = pathGate j b t) : s=t := by
  have h' : (Sigma.mk s (fun x : {bit : Fin K // bit ≠ s} => pathMode i a s.val x.val) :
      Σ l : Fin K, ButterflyPairLabel l) =
      Sigma.mk t (fun x : {bit : Fin K // bit ≠ t} => pathMode j b t.val x.val) := Sum.inl.inj he
  exact congrArg Sigma.fst h'

theorem joint_fiber_integral (i a j b : ButterflyMode K) (q : ButterflyAngleIndex K) :
    let g := pathGate i a
    let h := pathGate j b
    let f := fun θ : ℝ =>
      (∏ s ∈ Finset.univ.filter (fun s => g s=q), coordProbability (decide (i s=a s)) θ) *
      (∏ s ∈ Finset.univ.filter (fun s => h s=q), coordProbability (decide (j s=b s)) θ)
    (∫ θ, f θ ∂uniformAngle) =
      if ∃ s, g s=q then
        if ∃ t, h t=q then
          ∏ s ∈ Finset.univ.filter (fun s => g s=q),
            (if decide (i s=a s)=decide (j s=b s) then 3/8 else 1/8)
        else 1/2
      else if ∃ t, h t=q then 1/2 else 1 := by
  classical
  dsimp only
  let g := pathGate i a
  let h := pathGate j b
  change _ = if ∃ s, g s=q then _ else _
  -- Each path has at most one rotation at a fixed coordinate.
  have singleton (u v : ButterflyMode K) (s : Fin K) (hs : pathGate u v s=q) :
      Finset.univ.filter (fun t => pathGate u v t=q) = {s} := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun he => pathGate_injective u v (he.trans hs.symm),fun he => he ▸ hs⟩
  have empty (u v : ButterflyMode K) (hn : ¬ ∃ s, pathGate u v s=q) :
      Finset.univ.filter (fun t => pathGate u v t=q) = ∅ := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    exact fun he => hn ⟨t,he⟩
  by_cases hg : ∃ s, g s=q
  · obtain ⟨s,hs⟩ := hg
    by_cases hh : ∃ t, h t=q
    · obtain ⟨t,ht⟩ := hh
      have he : s=t := gate_same_level i a j b s t (hs.trans ht.symm)
      subst t
      simp only [singleton i a s hs, singleton j b s ht, Finset.prod_singleton,
        ite_eq_left (show ∃ t, g t=q from ⟨s,hs⟩),
        ite_eq_left (show ∃ t, pathGate j b t=q from ⟨s,ht⟩),coordProbability_joint]
    · simp only [singleton i a s hs,empty j b hh,Finset.prod_singleton,
        Finset.prod_empty,mul_one,ite_eq_left (show ∃ t, g t=q from ⟨s,hs⟩),
        ite_eq_right (show ¬ ∃ t, pathGate j b t=q from hh),coordProbability_integral]
  · by_cases hh : ∃ t, h t=q
    · obtain ⟨t,ht⟩ := hh
      simp only [empty i a hg,singleton j b t ht,Finset.prod_empty,
        Finset.prod_singleton,one_mul,ite_eq_right hg,
        ite_eq_left (show ∃ s, pathGate j b s=q from ⟨t,ht⟩),coordProbability_integral]
    · simp [empty i a hg,empty j b hh,hg,(show ¬ ∃ t, pathGate j b t=q from hh),integral_const]

end ButterflyWalsh
