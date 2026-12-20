import RelativeWeightedSum

open MeasureTheory Matrix Finset
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

variable {K : ℕ}

noncomputable def circuitWedge (i j : ButterflyMode K) (ω : ButterflyAngles K)
    (a b : ButterflyMode K) : ℂ :=
  butterflyCircuit ω i a * butterflyCircuit ω j b -
    butterflyCircuit ω i b * butterflyCircuit ω j a

theorem circuitRows_orthonormal (ω : ButterflyAngles K) (i j : ButterflyMode K) :
    (∑ a, butterflyCircuit ω i a * star (butterflyCircuit ω j a)) =
      if i=j then 1 else 0 := by
  have h := Matrix.mem_unitaryGroup_iff.mp (circuit_unitary ω)
  change butterflyCircuit ω * (butterflyCircuit ω)ᴴ = 1 at h
  have e := congrFun (congrFun h i) j
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using e

theorem circuitRows_norm (ω : ButterflyAngles K) (i : ButterflyMode K) :
    ∑ a, Complex.normSq (butterflyCircuit ω i a) = 1 := by
  have h := circuitRows_orthonormal ω i i
  simp only [ite_true,Complex.star_def] at h
  simp_rw [Complex.mul_conj,← Complex.ofReal_sum] at h
  exact_mod_cast h

theorem circuitWedge_mass (i j : ButterflyMode K) (hij : i≠j) (ω : ButterflyAngles K)
    (a : ButterflyMode K) : ∑ b, Complex.normSq (circuitWedge i j ω a b) = circuitMass i j ω a := by
  exact wedge_mass _ _ (circuitRows_norm ω i) (circuitRows_norm ω j)
    (by simpa [hij] using circuitRows_orthonormal ω i j) a

theorem circuitWedge_symm (i j : ButterflyMode K) (ω : ButterflyAngles K) (a b : ButterflyMode K) :
    Complex.normSq (circuitWedge i j ω a b) = Complex.normSq (circuitWedge i j ω b a) := by
  rw [show circuitWedge i j ω a b = -circuitWedge i j ω b a by unfold circuitWedge; ring,
    Complex.normSq_neg]

theorem circuitWedge_diag (i j : ButterflyMode K) (ω : ButterflyAngles K) (a : ButterflyMode K) :
    circuitWedge i j ω a a = 0 := by simp [circuitWedge]

theorem circuitWedge_bound (i j : ButterflyMode K) (ω : ButterflyAngles K) (a b : ButterflyMode K) :
    Complex.normSq (circuitWedge i j ω a b) ≤ circuitMass i j ω a * circuitMass i j ω b :=
  wedge_normSq_le _ _ a b

theorem circuitWedge_total [LinearOrder (ButterflyMode K)] (i j : ButterflyMode K)
    (hij : i≠j) (ω : ButterflyAngles K) : wedgeMassTotal (circuitWedge i j ω) = 1 := by
  exact wedge_total _ _ (circuitWedge_mass i j hij ω) (circuitWedge_symm i j ω)
    (circuitWedge_diag i j ω) (circuitMass_total i j ω)

theorem circuitWedge_continuous (i j a b : ButterflyMode K) :
    Continuous (fun ω : ButterflyAngles K => circuitWedge i j ω a b) := by
  unfold circuitWedge
  exact ((circuit_smooth contDiff_id i a).continuous.mul (circuit_smooth contDiff_id j b).continuous).sub
    ((circuit_smooth contDiff_id i b).continuous.mul (circuit_smooth contDiff_id j a).continuous)

end ButterflyWalsh
