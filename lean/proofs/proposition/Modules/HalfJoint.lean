import HalfMoments

open MeasureTheory Matrix Finset Function
open scoped BigOperators
noncomputable section
namespace ButterflyVariance
open ButterflyWalsh
variable {K : ℕ}

lemma halfJointMoment (i a b : ButterflyMode (K+1))
    (hhalf : topBit a=topBit b) (t : Fin K)
    (hdef : a t.castSucc ≠ b t.castSucc)
    (htop : ∀ k : Fin (K+1), t.val<k.val → a k=b k) :
    (∫ angles, halfPathMass angles i a * halfPathMass angles i b
      ∂butterflyInitialization (K+1)) = (1/4:ℝ)^t.val * (1/8) * (3/8)^(K-1-t.val) := by
  let q := pathGate i a (Fin.last K)
  let X (angles : ButterflyAngles (K+1)) := halfPathMass angles i a * halfPathMass angles i b
  let Y (angles : ButterflyAngles (K+1)) := pathProbability angles i a (Fin.last K)^2
  have hY (angles : ButterflyAngles (K+1)) :
      pathProbability angles i b (Fin.last K) = pathProbability angles i a (Fin.last K) := by
    unfold pathProbability
    rw [pathGate_last,pathGate_last]
    change (if topBit i=topBit b then _ else _) = _
    rw [← hhalf]
    rfl
  have hcontX : Continuous X := (halfPathMass_continuous i a).mul (halfPathMass_continuous i b)
  have hcontY : Continuous Y := (pathProbability_continuous i a _).pow 2
  have h := integral_mul_of_coord_disjoint (halfGates i a ∪ halfGates i b) {q}
    (disjoint_union_left.mpr ⟨halfGates_last_disjoint i a i a,halfGates_last_disjoint i b i a⟩)
    X Y hcontX hcontY
    (fun x y h => by unfold X; rw [halfPathMass_congr i a x y (fun s hs => h s (mem_union_left _ hs)),
      halfPathMass_congr i b x y (fun s hs => h s (mem_union_right _ hs))])
    (fun x y h => by unfold Y pathProbability; rw [h _ (mem_singleton_self q)])
  change (∫ angles, X angles*Y angles ∂butterflyInitialization (K+1)) =
    (∫ angles, X angles ∂butterflyInitialization (K+1))*
      (∫ angles, Y angles ∂butterflyInitialization (K+1)) at h
  have hm (angles : ButterflyAngles (K+1)) : X angles * Y angles =
      Complex.normSq (butterflyCircuit angles i a)*Complex.normSq (butterflyCircuit angles i b) := by
    rw [circuit_probability_product,circuit_probability_product,
      Fin.prod_univ_castSucc,Fin.prod_univ_castSucc]
    change X angles*Y angles = halfPathMass angles i a*pathProbability angles i a _ *
      (halfPathMass angles i b*pathProbability angles i b _)
    rw [hY]
    unfold X Y
    ring
  simp_rw [hm,same_row_joint i a b t.castSucc hdef htop] at h
  have hsingle : (∫ angles, Y angles ∂butterflyInitialization (K+1)) = (3:ℝ)/8 := by
    unfold Y
    simp_rw [pathProbability_coord]
    let b := decide (i (Fin.last K)=a (Fin.last K))
    change (∫ angles, coordProbability b (angles q)^2
        ∂Measure.pi (fun _ => uniformAngle)) = _
    let f : ℝ → ℝ := fun θ => coordProbability b θ ^ 2
    change (∫ angles, f (angles q) ∂Measure.pi (fun _ => uniformAngle)) = _
    have hc : Continuous f := by
      unfold f coordProbability; split <;> fun_prop
    have hm : (∫ θ, f θ ∂((Measure.pi fun _ : ButterflyAngleIndex (K+1) => uniformAngle).map
        (fun x : ButterflyAngles (K+1) => x q))) =
        ∫ angles : ButterflyAngles (K+1), f (angles q) ∂Measure.pi (fun _ => uniformAngle) :=
      integral_map (measurable_pi_apply q).aemeasurable hc.aestronglyMeasurable
    rw [← hm, (measurePreserving_eval (fun _ : ButterflyAngleIndex (K+1) => uniformAngle) q).map_eq]
    simp only [f,pow_two,coordProbability_joint,ite_true]
  rw [hsingle] at h
  simp only [Fin.val_castSucc, Nat.add_sub_cancel] at h
  have hK : K-t.val = (K-1-t.val)+1 := by omega
  rw [hK,pow_succ] at h
  unfold X at h
  linarith

theorem halfJointMoment_highest (i p a : ButterflyMode (K+2))
    (hhalf : topBit a=topBit p) (hdef : a (Fin.last K).castSucc ≠ p (Fin.last K).castSucc) :
    (∫ angles, halfPathMass angles i p * halfPathMass angles i a
      ∂butterflyInitialization (K+2)) = (1/4:ℝ)^K / 8 := by
  have htop (k : Fin (K+2)) (hk : (Fin.last K).val < k.val) : p k=a k := by
    have he : k=Fin.last (K+1) := Fin.ext (by simp only [Fin.val_last] at hk ⊢; omega)
    subst k
    exact hhalf.symm
  rw [halfJointMoment i p a hhalf.symm (Fin.last K) hdef.symm htop]
  simp [div_eq_mul_inv]

theorem halfTripleMoment_highest (i j p a c : ButterflyMode (K+2))
    (hhalf : topBit a=topBit p) (hdef : a (Fin.last K).castSucc ≠ p (Fin.last K).castSucc)
    (hc : topBit c≠topBit p) :
    (∫ angles, (halfPathMass angles i p*halfPathMass angles i a)*halfPathMass angles j c
      ∂butterflyInitialization (K+2)) = ((1/4:ℝ)^K/8)*(1/2:ℝ)^(K+1) := by
  rw [halfPathMass_mul_halfPathMass i p a j c hc.symm (hhalf.trans_ne hc.symm),
    halfJointMoment_highest i p a hhalf hdef,halfSingleMoment]

end ButterflyVariance
