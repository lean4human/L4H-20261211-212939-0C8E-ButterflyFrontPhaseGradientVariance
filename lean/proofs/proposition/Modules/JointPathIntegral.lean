import JointFactorization

open MeasureTheory Finset
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

variable {K : ℕ}

theorem joint_path_integral (i a j b : ButterflyMode K) :
    (∫ angles, Complex.normSq (butterflyCircuit angles i a) *
      Complex.normSq (butterflyCircuit angles j b) ∂butterflyInitialization K) =
      ∏ s : Fin K, jointAngleMoment (pathGate i a s) (pathGate j b s)
        (decide (i s=a s)) (decide (j s=b s)) := by
  classical
  let g := pathGate i a
  let h := pathGate j b
  let f : ButterflyAngleIndex K → ℝ → ℝ := fun q θ =>
    (∏ s ∈ Finset.univ.filter (fun s => g s=q), coordProbability (decide (i s=a s)) θ) *
    (∏ s ∈ Finset.univ.filter (fun s => h s=q), coordProbability (decide (j s=b s)) θ)
  have fiber (u v : ButterflyMode K) (angles : ButterflyAngles K) :
      (∏ s : Fin K, coordProbability (decide (u s=v s)) (angles (pathGate u v s))) =
      ∏ c : ButterflyAngleIndex K, ∏ s ∈ Finset.univ.filter (fun s => pathGate u v s=c),
        coordProbability (decide (u s=v s)) (angles c) := by
    rw [← Finset.prod_fiberwise univ (pathGate u v)]
    apply Finset.prod_congr rfl
    intro c hc
    apply Finset.prod_congr rfl
    intro s hs
    rw [(Finset.mem_filter.mp hs).2]
  simp_rw [circuit_probability_product, pathProbability_coord, fiber, ← Finset.prod_mul_distrib]
  change (∫ angles, ∏ c, f c (angles c) ∂(Measure.pi fun _ => uniformAngle)) = _
  rw [integral_fintype_prod_eq_prod]
  have hprod (q : ButterflyAngleIndex K) : (∫ θ, f q θ ∂uniformAngle) =
      ∏ s : Fin K, slotJoint (g s) (h s) q (decide (i s=a s)) (decide (j s=b s)) :=
    joint_angle_fiber_product i a j b q
  simp_rw [hprod]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro s hs
  exact slotJoint_prod _ _ _ _

end ButterflyWalsh
