import RouteEndpoint
import FrozenVarianceIntegral

open Matrix MeasureTheory Function Finset
open scoped BigOperators ENNReal
noncomputable section
namespace ButterflyVariance
variable {K blocks : ℕ}

lemma routedAngles_continuous (i j p : ButterflyMode (K+1)) :
    Continuous (fun a => routedAngles a i j p) := by
  unfold routedAngles
  split
  · exact continuous_id.update _ continuous_const
  · exact (continuous_id.update _ continuous_const).update _ continuous_const

lemma route_front_commute (angles : ButterflyAngles (K+1)) (θ : ButterflyMode (K+1) → ℝ)
    (i j p : ButterflyMode (K+1)) :
    routedAngles (setFrontPhase angles θ) i j p =
      setFrontPhase (routedAngles angles i j p) θ := by
  have hu (g : ButterflyPairLabel (Fin.last K)) (t : ℝ) (a : ButterflyAngles (K+1)) :
      update (setFrontPhase a θ) (lastIndex g) t =
        setFrontPhase (update a (lastIndex g) t) θ := by
    funext x
    by_cases hx : x=lastIndex g
    · subst x
      have h : ¬ ∃ q : ButterflyMode (K+1), lastIndex g = Sum.inr (0,q) := by simp [lastIndex]
      rw [update_self,setFrontPhase,dite_eq_right h,update_self]
    · rw [update_of_ne hx]
      unfold setFrontPhase
      split <;> simp [update_of_ne hx]
  unfold routedAngles
  split <;> simp_rw [hu]

theorem routed_square_le (fit : 4*blocks ≤ 2^(K+1))
    (data : ButterflyMode (K+1) → ℝ) (i j p : ButterflyMode (K+1)) :
    (∫ a, (butterflyFrontGradient fit (routedAngles a i j p) data i j p)^2
      ∂butterflyInitialization (K+1)) ≤ 9 * butterflyFrontVariance fit data i j p := by
  unfold routedAngles
  split <;> rename_i h
  · have h1 : (∫ a, (butterflyFrontGradient fit
        (update a (lastIndex (rowGate i)) (routeAngle (topBit i) (topBit p))) data i j p)^2
        ∂butterflyInitialization (K+1)) ≤ 3*butterflyFrontVariance fit data i j p := by
      rw [frontVariance_eq_square]
      exact fix_rotation_coordinate _ (frontGradient_continuous fit data i j p)
        (lastIndex (rowGate i)) _ (fun a => frontGradient_last_harmonic fit data i j p a (rowGate i))
    refine h1.trans ?_
    rw [frontVariance_eq_square]
    have hp : 0 ≤ ∫ a, (butterflyFrontGradient fit a data i j p)^2
        ∂butterflyInitialization (K+1) := integral_nonneg fun a => sq_nonneg _
    linarith
  · exact frozen_fix_two_last_coordinates fit data i j p h _ _

theorem routed_grouped_integral [LinearOrder (ButterflyMode (K+1))]
    (fit : 4*blocks ≤ 2^(K+1)) (data : ButterflyMode (K+1) → ℝ)
    (i j p : ButterflyMode (K+1)) (hij : i≠j) :
    (∫ angles, (butterflyFrontGradient fit (routedAngles angles i j p) data i j p)^2
      ∂butterflyInitialization (K+1)) =
      ∫ angles, frozenGroupedSquare fit (routedAngles angles i j p) i j p
        ∂butterflyInitialization (K+1) := by
  let F (a : ButterflyAngles (K+1)) := (butterflyFrontGradient fit (routedAngles a i j p) data i j p)^2
  let G (a : ButterflyAngles (K+1)) := frozenGroupedSquare fit (routedAngles a i j p) i j p
  change (∫ a, F a ∂angleProduct _) = ∫ a, G a ∂angleProduct _
  have hFc : Continuous F := ((frontGradient_continuous fit data i j p).comp (routedAngles_continuous i j p)).pow 2
  have hGc : Continuous G := (frozenGroupedSquare_continuous fit i j p).comp (routedAngles_continuous i j p)
  have hF (a : ButterflyAngles (K+1)) : 0 ≤ F a := sq_nonneg _
  have hG (a : ButterflyAngles (K+1)) : 0 ≤ G a := groupedSquare_nonnegative _ _ _
  have heq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ENNReal.ofReal x = ENNReal.ofReal y → x=y := by
    intro x y hx hy h
    exact le_antisymm ((ENNReal.ofReal_le_ofReal_iff hy).mp h.le)
      ((ENNReal.ofReal_le_ofReal_iff hx).mp h.ge)
  apply heq _ _ (integral_nonneg hF) (integral_nonneg hG)
  rw [ofReal_integral_eq_lintegral_ofReal (continuous_integrable_angleProduct hFc) (ae_of_all _ hF),
    ofReal_integral_eq_lintegral_ofReal (continuous_integrable_angleProduct hGc) (ae_of_all _ hG)]
  apply lintegral_eq_of_lmarginal_eq (μ := fun _ => uniformAngle) (frontSet K)
    (ENNReal.continuous_ofReal.comp hFc).measurable (ENNReal.continuous_ofReal.comp hGc).measurable
  funext a
  rw [front_lmarginal,front_lmarginal]
  have hfint : Integrable (fun θ => F (setFrontPhase a θ)) (angleProduct (ButterflyMode (K+1))) :=
    continuous_integrable_angleProduct (hFc.comp (setFrontPhase_continuous_phase a))
  change (∫⁻ θ, ENNReal.ofReal (F (setFrontPhase a θ)) ∂angleProduct (ButterflyMode (K+1))) =
    ∫⁻ θ, ENNReal.ofReal (G (setFrontPhase a θ)) ∂angleProduct (ButterflyMode (K+1))
  rw [← ofReal_integral_eq_lintegral_ofReal hfint (ae_of_all _ fun θ => hF _)]
  have he (θ : ButterflyMode (K+1) → ℝ) : F (setFrontPhase a θ) =
      (butterflyFrontGradient fit (setFrontPhase (routedAngles a i j p) θ) data i j p)^2 := by
    unfold F
    rw [route_front_commute]
  simp_rw [he]
  rw [frozen_conditional_square fit (routedAngles a i j p) data i j p hij]
  have hg (θ : ButterflyMode (K+1) → ℝ) : G (setFrontPhase a θ) = G a := by
    unfold G
    rw [route_front_commute,frozenGroupedSquare_setFront]
  simp_rw [hg,lintegral_const,measure_univ,mul_one]
  rfl

end ButterflyVariance
