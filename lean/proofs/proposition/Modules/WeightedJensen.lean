import VarianceCauchy

open MeasureTheory

namespace ButterflyWalsh

theorem weighted_jensen {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Z : Ω→ℝ) (hX : ∀ ω, 0≤X ω)
    (hI : Integrable X μ) (hIZ : Integrable (fun ω => X ω*Z ω) μ)
    (hIZ2 : Integrable (fun ω => X ω*(Z ω)^2) μ)
    (hpos : 0<∫ ω,X ω ∂μ) :
    (∫ ω,X ω*Z ω ∂μ)^2/(∫ ω,X ω ∂μ) ≤ ∫ ω,X ω*(Z ω)^2 ∂μ := by
  let c := (∫ ω,X ω*Z ω ∂μ)/(∫ ω,X ω ∂μ)
  have he (ω : Ω) : X ω*(Z ω-c)^2 =
      (X ω*(Z ω)^2 - (2*c)*(X ω*Z ω)) + c^2*X ω := by ring
  have hp : 0≤∫ ω,X ω*(Z ω-c)^2 ∂μ :=
    integral_nonneg fun ω => mul_nonneg (hX ω) (sq_nonneg _)
  simp_rw [he] at hp
  change 0 ≤ ∫ ω, ((fun x => X x*Z x^2) - (fun x => (2*c)*(X x*Z x))) ω + c^2*X ω ∂μ at hp
  rw [integral_add (hIZ2.sub (hIZ.const_mul _)) (hI.const_mul _),
      integral_const_mul] at hp
  change 0 ≤ (∫ ω, X ω*Z ω^2 - (2*c)*(X ω*Z ω) ∂μ) + c^2*(∫ ω,X ω ∂μ) at hp
  rw [integral_sub hIZ2 (hIZ.const_mul _), integral_const_mul] at hp
  apply (div_le_iff₀ hpos).mpr
  have hmul := mul_nonneg hp (le_of_lt hpos)
  dsimp only [c] at hmul
  field_simp at hmul
  nlinarith only [hmul]

end ButterflyWalsh
