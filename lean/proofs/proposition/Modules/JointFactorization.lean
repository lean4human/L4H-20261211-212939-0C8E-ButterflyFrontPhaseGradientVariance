import JointMoments

open MeasureTheory Finset
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

variable {K : ℕ}

noncomputable def slotJoint (g h q : ButterflyAngleIndex K) (b c : Bool) : ℝ :=
    if g=q then
      if h=q then (if b=c then 3/8 else 1/8) else 1/2
    else if h=q then 1/2 else 1

theorem slotJoint_prod (g h : ButterflyAngleIndex K) (b c : Bool) :
    ∏ q : ButterflyAngleIndex K, slotJoint g h q b c = jointAngleMoment g h b c := by
  classical
  by_cases he : g=h
  · subst h
    unfold slotJoint jointAngleMoment
    simp only [ite_true]
    rw [Finset.prod_eq_single g]
    · simp
    · intro q hq hne
      simp [Ne.symm hne]
    · simp
  · unfold slotJoint jointAngleMoment
    rw [ite_eq_right he]
    have hf (q : ButterflyAngleIndex K) :
        (if g=q then if h=q then if b=c then (3:ℝ)/8 else 1/8 else 1/2
          else if h=q then 1/2 else 1) =
        (if g=q then (1:ℝ)/2 else 1) * (if h=q then (1:ℝ)/2 else 1) := by
      by_cases hg : g=q <;> by_cases hh : h=q <;> simp_all
    simp_rw [hf, Finset.prod_mul_distrib]
    have hp (x : ButterflyAngleIndex K) : ∏ q : ButterflyAngleIndex K,
        (if x=q then (1:ℝ)/2 else 1) = 1/2 := by
      rw [Finset.prod_eq_single x]
      · simp
      · intro q hq hne
        simp [Ne.symm hne]
      · simp
    rw [hp,hp]
    norm_num

theorem joint_angle_fiber_product (i a j b : ButterflyMode K) (q : ButterflyAngleIndex K) :
    let g := pathGate i a
    let h := pathGate j b
    (∫ θ, (∏ s ∈ Finset.univ.filter (fun s => g s=q), coordProbability (decide (i s=a s)) θ) *
      (∏ s ∈ Finset.univ.filter (fun s => h s=q), coordProbability (decide (j s=b s)) θ)
      ∂uniformAngle) =
      ∏ s : Fin K, slotJoint (g s) (h s) q (decide (i s=a s)) (decide (j s=b s)) := by
  classical
  dsimp only
  rw [joint_fiber_integral]
  let g := pathGate i a
  let h := pathGate j b
  change _ = ∏ s : Fin K, slotJoint (g s) (h s) q _ _
  by_cases hg : ∃ s, g s=q
  · obtain ⟨s,hs⟩ := hg
    have hg' : ∃ t, g t=q := ⟨s,hs⟩
    by_cases hh : ∃ t, h t=q
    · obtain ⟨t,ht⟩ := hh
      have he : s=t := gate_same_level i a j b s t (hs.trans ht.symm)
      subst t
      rw [ite_eq_left hg', ite_eq_left (show ∃ t, h t=q from ⟨s,ht⟩)]
      have hset : Finset.univ.filter (fun t => g t=q) = {s} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun he => pathGate_injective i a (he.trans hs.symm),fun he => he ▸ hs⟩
      rw [hset,Finset.prod_singleton,Finset.prod_eq_single s]
      · simp [slotJoint,hs,ht]
      · intro u hu hne
        have hn1 : g u ≠ q := fun hgu => hne (pathGate_injective i a (hgu.trans hs.symm))
        have hn2 : h u ≠ q := fun hhu => hne (pathGate_injective j b (hhu.trans ht.symm))
        simp [slotJoint,hn1,hn2]
      · simp
    · rw [ite_eq_left hg',ite_eq_right hh,Finset.prod_eq_single s]
      · simp [slotJoint, hs, show h s≠q from fun he => hh ⟨s,he⟩]
      · intro u hu hne
        have hn1 : g u ≠ q := fun he => hne (pathGate_injective i a (he.trans hs.symm))
        simp [slotJoint,hn1,show h u≠q from fun he => hh ⟨u,he⟩]
      · simp
  · rw [ite_eq_right hg]
    by_cases hh : ∃ t, h t=q
    · obtain ⟨t,ht⟩ := hh
      rw [ite_eq_left (show ∃ s, h s=q from ⟨t,ht⟩),Finset.prod_eq_single t]
      · simp [slotJoint,ht,show g t≠q from fun he => hg ⟨t,he⟩]
      · intro u hu hne
        have hn2 : h u ≠ q := fun he => hne (pathGate_injective j b (he.trans ht.symm))
        simp [slotJoint,hn2,show g u≠q from fun he => hg ⟨u,he⟩]
      · simp
    · rw [ite_eq_right hh]
      symm
      apply Finset.prod_eq_one
      intro s hs
      simp [slotJoint,show g s≠q from fun he => hg ⟨s,he⟩,
        show h s≠q from fun he => hh ⟨s,he⟩]

end ButterflyWalsh
