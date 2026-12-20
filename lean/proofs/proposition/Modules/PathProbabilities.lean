import UniquePath

open Matrix Finset
open scoped BigOperators

namespace ButterflyWalsh

variable {K : ℕ}

def pathGate (i a : ButterflyMode K) (s : Fin K) : ButterflyAngleIndex K :=
  Sum.inl ⟨s, fun b => pathMode i a s.val b.val⟩

noncomputable def pathProbability (angles : ButterflyAngles K) (i a : ButterflyMode K)
    (s : Fin K) : ℝ :=
  if i s = a s then Real.cos (angles (pathGate i a s))^2
  else Real.sin (angles (pathGate i a s))^2

theorem pathFactor_probability (angles : ButterflyAngles K) (i a : ButterflyMode K) (s : Fin K) :
    Complex.normSq (pathFactor angles i a s) = pathProbability angles i a s := by
  unfold pathFactor
  rw [stride_apply, Complex.normSq_mul]
  have hphase : Complex.normSq (Circle.exp (-angles (Sum.inr (s,pathMode i a s.val))) : ℂ) = 1 := by
    rw [← Complex.sq_norm]
    simp
  rw [hphase,mul_one]
  unfold butterflyRotation pathProbability pathGate
  rw [ite_eq_left (fun b hb => pathMode_off i a s b hb),pathMode_in,pathMode_out]
  split
  · simp only [Complex.normSq_ofReal,pow_two]
  ·
    split <;> simp only [Complex.normSq_neg,Complex.normSq_ofReal,pow_two]

theorem circuit_probability_product (angles : ButterflyAngles K) (i a : ButterflyMode K) :
    Complex.normSq (butterflyCircuit angles i a) = ∏ s : Fin K, pathProbability angles i a s := by
  rw [butterflyCircuit_unique_path]
  rw [map_prod]
  simp_rw [pathFactor_probability]

end ButterflyWalsh
