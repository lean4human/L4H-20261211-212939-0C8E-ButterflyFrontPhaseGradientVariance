import ActualRowMass

open MeasureTheory Matrix Finset
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

variable {K : ℕ}

theorem circuit_probability_continuous (i a : ButterflyMode K) :
    Continuous (fun angles : ButterflyAngles K => Complex.normSq (butterflyCircuit angles i a)) :=
  Continuous.comp Complex.continuous_normSq (circuit_smooth contDiff_id i a).continuous

theorem circuitMass_continuous (i j a : ButterflyMode K) :
    Continuous (fun angles : ButterflyAngles K => circuitMass i j angles a) :=
  (circuit_probability_continuous i a).add (circuit_probability_continuous j a)

theorem circuitMass_joint_bound (i j p a : ButterflyMode K) (hij : i≠j) (t : Fin K)
    (ht : p t≠a t) (htop : ∀ k : Fin K, t.val<k.val → p k=a k) :
    (∫ angles, circuitMass i j angles p * circuitMass i j angles a ∂butterflyInitialization K)
      ≤ 8 * rowMoment K t.val := by
  obtain ⟨r,hr,hbot⟩ := lowest_differing_bit i j hij
  let P (a : ButterflyMode K) (angles : ButterflyAngles K) := Complex.normSq (butterflyCircuit angles i a)
  let Q (a : ButterflyMode K) (angles : ButterflyAngles K) := Complex.normSq (butterflyCircuit angles j a)
  have hP (a : ButterflyMode K) : Continuous (P a) := circuit_probability_continuous i a
  have hQ (a : ButterflyMode K) : Continuous (Q a) := circuit_probability_continuous j a
  have hI (f : ButterflyAngles K → ℝ) (hf : Continuous f) : Integrable f (butterflyInitialization K) :=
    continuous_integrable_angleProduct hf
  have he : (fun angles => circuitMass i j angles p * circuitMass i j angles a) =
      fun angles => ((P p angles * P a angles + P p angles * Q a angles) +
        Q p angles * P a angles) + Q p angles * Q a angles := by
    funext angles
    unfold circuitMass P Q
    ring
  rw [he]
  have hpp : Integrable (fun ω => P p ω * P a ω) (butterflyInitialization K) :=
    hI _ ((hP p).mul (hP a))
  have hpq : Integrable (fun ω => P p ω * Q a ω) (butterflyInitialization K) :=
    hI _ ((hP p).mul (hQ a))
  have hqp : Integrable (fun ω => Q p ω * P a ω) (butterflyInitialization K) :=
    hI _ ((hQ p).mul (hP a))
  have hqq : Integrable (fun ω => Q p ω * Q a ω) (butterflyInitialization K) :=
    hI _ ((hQ p).mul (hQ a))
  have h1' : Integrable (fun ω => P p ω * P a ω + P p ω * Q a ω) (butterflyInitialization K) :=
    hpp.add hpq
  have h2' : Integrable (fun ω => P p ω * P a ω + P p ω * Q a ω + Q p ω * P a ω) (butterflyInitialization K) :=
    h1'.add hqp
  rw [integral_add h2' hqq, integral_add h1' hqp, integral_add hpp hpq]
  change ((∫ angles, Complex.normSq (butterflyCircuit angles i p) * Complex.normSq (butterflyCircuit angles i a) ∂butterflyInitialization K) +
    (∫ angles, Complex.normSq (butterflyCircuit angles i p) * Complex.normSq (butterflyCircuit angles j a) ∂butterflyInitialization K) +
    (∫ angles, Complex.normSq (butterflyCircuit angles j p) * Complex.normSq (butterflyCircuit angles i a) ∂butterflyInitialization K) +
    (∫ angles, Complex.normSq (butterflyCircuit angles j p) * Complex.normSq (butterflyCircuit angles j a) ∂butterflyInitialization K)) ≤ _
  rw [same_row_moment i p a t ht htop, same_row_moment j p a t ht htop]
  have h1 := cross_row_bound i p j a t r ht htop hr hbot
  have h2 := cross_row_bound j p i a t r ht htop hr.symm (fun k hk => (hbot k hk).symm)
  linarith

end ButterflyWalsh
