import AngleMoments

open MeasureTheory Finset
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

variable {K : ℕ}

noncomputable def coordProbability (eqbit : Bool) (t : ℝ) : ℝ :=
  if eqbit then (Real.cos t)^2 else (Real.sin t)^2

theorem coordProbability_integral (b : Bool) :
    (∫ θ, coordProbability b θ ∂uniformAngle) = 1/2 := by
  cases b <;> simp only [coordProbability, ite_false, ite_true, Bool.false_eq_true, angle_cos_sq, angle_sin_sq]

theorem coordProbability_joint (b c : Bool) :
    (∫ θ, coordProbability b θ * coordProbability c θ ∂uniformAngle) =
      if b=c then 3/8 else 1/8 := by
  cases b <;> cases c <;> simp [coordProbability, angle_cos_fourth, angle_sin_fourth, angle_cross, mul_comm (Real.sin _ ^ 2) (Real.cos _ ^ 2)]

theorem pathGate_injective (i a : ButterflyMode K) :
    Function.Injective (pathGate i a) := by
  intro s t h
  have h' : (Sigma.mk s (fun b : {bit : Fin K // bit ≠ s} => pathMode i a s.val b.val) :
      Σ l : Fin K, ButterflyPairLabel l) =
      Sigma.mk t (fun b : {bit : Fin K // bit ≠ t} => pathMode i a t.val b.val) := Sum.inl.inj h
  exact congrArg Sigma.fst h'

theorem pathProbability_coord (angles : ButterflyAngles K) (i a : ButterflyMode K) (s : Fin K) :
    pathProbability angles i a s =
      coordProbability (decide (i s = a s)) (angles (pathGate i a s)) := by
  simp [coordProbability,pathProbability]

theorem path_single_moment (i a : ButterflyMode K) :
    (∫ angles, Complex.normSq (butterflyCircuit angles i a) ∂butterflyInitialization K) =
      (1/2:ℝ)^K := by
  classical
  let gate := pathGate i a
  let f : ButterflyAngleIndex K → ℝ → ℝ := fun c θ =>
    ∏ s ∈ Finset.univ.filter (fun s => gate s = c), coordProbability (decide (i s=a s)) θ
  simp_rw [circuit_probability_product, pathProbability_coord]
  have he (angles : ButterflyAngles K) :
      (∏ s : Fin K, coordProbability (decide (i s = a s)) (angles (gate s))) =
      ∏ c : ButterflyAngleIndex K, f c (angles c) := by
    unfold f
    rw [← Finset.prod_fiberwise univ gate]
    apply Finset.prod_congr rfl
    intro c hc
    apply Finset.prod_congr rfl
    intro s hs
    rw [(Finset.mem_filter.mp hs).2]
  simp_rw [show pathGate i a = gate from rfl, he]
  change (∫ angles, ∏ c, f c (angles c) ∂(Measure.pi fun _ => uniformAngle)) = _
  rw [integral_fintype_prod_eq_prod]
  have hf (c : ButterflyAngleIndex K) :
      (∫ θ, f c θ ∂uniformAngle) = ∏ s ∈ Finset.univ.filter (fun s => gate s = c), (1/2:ℝ) := by
    by_cases h : ∃ s, gate s=c
    · obtain ⟨s, hs⟩ := h
      have hset : Finset.univ.filter (fun t => gate t=c) = {s} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => pathGate_injective i a (h.trans hs.symm), fun h => h ▸ hs⟩
      simp only [f,hset,Finset.prod_singleton,coordProbability_integral]
    · have he : Finset.univ.filter (fun s => gate s=c) = ∅ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun hs => h ⟨s,hs⟩
      simp [f,he,integral_const]
  simp_rw [hf]
  rw [Finset.prod_fiberwise univ gate]
  simp

end ButterflyWalsh
