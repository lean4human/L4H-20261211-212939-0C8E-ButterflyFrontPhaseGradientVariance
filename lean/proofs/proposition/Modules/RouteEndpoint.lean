import FrozenInterpolation
import JointMomentBounds
import MarginalFront

open Matrix MeasureTheory Function Finset
open scoped BigOperators
noncomputable section
namespace ButterflyVariance
open ButterflyWalsh
variable {K blocks : ℕ}

def topBit (a : ButterflyMode (K+1)) : Fin 2 := a (Fin.last K)

def rowGate (a : ButterflyMode (K+1)) : ButterflyPairLabel (Fin.last K) := fun b => a b.val

def routeAngle (out inp : Fin 2) : ℝ := if out=inp then 0 else Real.pi/2

def routedAngles (angles : ButterflyAngles (K+1)) (i j p : ButterflyMode (K+1)) :=
  if rowGate i=rowGate j then update angles (lastIndex (rowGate i)) (routeAngle (topBit i) (topBit p))
  else update (update angles (lastIndex (rowGate i)) (routeAngle (topBit i) (topBit p)))
    (lastIndex (rowGate j)) (routeAngle (topBit j) (topBit p+1))

lemma lastIndex_injective : Injective (lastIndex (K := K)) := by
  intro g h e
  exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj e)).2

lemma rowGate_top_injective {i j : ButterflyMode (K+1)}
    (hg : rowGate i=rowGate j) (ht : topBit i=topBit j) : i=j := by
  funext k
  by_cases hk : k=Fin.last K
  · subst k; exact ht
  · exact congrFun hg ⟨k,hk⟩

lemma routeAngle_complement (x y : Fin 2) : routeAngle (x+1) (y+1) = routeAngle x y := by
  unfold routeAngle
  fin_cases x <;> fin_cases y <;> simp

lemma routedAngles_i (angles : ButterflyAngles (K+1)) (i j p : ButterflyMode (K+1)) :
    routedAngles angles i j p (lastIndex (rowGate i)) = routeAngle (topBit i) (topBit p) := by
  unfold routedAngles
  split <;> rename_i h
  · simp
  · rw [update_of_ne (fun e => h (lastIndex_injective e)),update_self]

lemma routedAngles_j (angles : ButterflyAngles (K+1)) (i j p : ButterflyMode (K+1)) (hij : i≠j) :
    routedAngles angles i j p (lastIndex (rowGate j)) = routeAngle (topBit j) (topBit p+1) := by
  unfold routedAngles
  split <;> rename_i h
  · rw [h,update_self]
    have ht : topBit i ≠ topBit j := fun e => hij (rowGate_top_injective h e)
    have he : topBit j=topBit i+1 := by
      generalize topBit i = a at ht ⊢
      generalize topBit j = b at ht ⊢
      fin_cases a <;> fin_cases b <;> simp_all
    rw [he,routeAngle_complement]
  · simp

lemma pathGate_last (i a : ButterflyMode (K+1)) :
    pathGate i a (Fin.last K) = lastIndex (rowGate i) := by
  unfold pathGate lastIndex rowGate
  congr 2
  funext b
  have h : b.val.val < K := by
    have hb := b.val.isLt
    have hn : b.val.val ≠ K := fun he => b.2 (Fin.ext he)
    omega
  exact ite_eq_left h

lemma pathGate_ne_last (i a : ButterflyMode (K+1)) (s : Fin K)
    (g : ButterflyPairLabel (Fin.last K)) :
    pathGate i a s.castSucc ≠ lastIndex g := by
  intro h
  have he := congrArg (fun v : Σ l : Fin (K+1), ButterflyPairLabel l => v.1) (Sum.inl.inj h)
  exact (Nat.ne_of_lt s.isLt) (congrArg Fin.val he)

lemma route_final_probability (x y a : Fin 2) :
    (if x=a then Real.cos (routeAngle x y)^2 else Real.sin (routeAngle x y)^2) =
      if a=y then 1 else 0 := by
  fin_cases x <;> fin_cases y <;> fin_cases a <;> simp [routeAngle]

def halfPathMass (angles : ButterflyAngles (K+1)) (i a : ButterflyMode (K+1)) : ℝ :=
  ∏ s : Fin K, pathProbability angles i a s.castSucc

lemma halfPathMass_nonnegative (angles : ButterflyAngles (K+1)) (i a : ButterflyMode (K+1)) :
    0 ≤ halfPathMass angles i a := by
  unfold halfPathMass
  apply Finset.prod_nonneg
  intro s _
  unfold pathProbability
  split <;> positivity

lemma halfPathMass_routed (angles : ButterflyAngles (K+1)) (i j p u a : ButterflyMode (K+1)) :
    halfPathMass (routedAngles angles i j p) u a = halfPathMass angles u a := by
  unfold halfPathMass
  apply Finset.prod_congr rfl
  intro s _
  unfold pathProbability
  have he : routedAngles angles i j p (pathGate u a s.castSucc) =
      angles (pathGate u a s.castSucc) := by
    unfold routedAngles
    split <;> rw [update_of_ne (pathGate_ne_last _ _ s _)]
    rw [update_of_ne (pathGate_ne_last _ _ s _)]
  rw [he]

lemma halfPathMass_front (angles : ButterflyAngles (K+1)) (θ : ButterflyMode (K+1) → ℝ)
    (i a : ButterflyMode (K+1)) :
    halfPathMass (setFrontPhase angles θ) i a = halfPathMass angles i a := by
  unfold halfPathMass
  apply Finset.prod_congr rfl
  intro s _
  unfold pathProbability setFrontPhase pathGate
  have h : ¬∃ p : ButterflyMode (K+1), (Sum.inl ⟨s.castSucc,
     fun b => pathMode i a s.castSucc.val b.val⟩ : ButterflyAngleIndex (K+1)) = Sum.inr (0,p) := by simp
  rw [dite_eq_right h]

lemma routed_mass_i (angles : ButterflyAngles (K+1)) (i j p a : ButterflyMode (K+1)) :
    Complex.normSq (butterflyCircuit (routedAngles angles i j p) i a) =
      if topBit a=topBit p then halfPathMass angles i a else 0 := by
  rw [circuit_probability_product,Fin.prod_univ_castSucc]
  change halfPathMass (routedAngles angles i j p) i a * _ = _
  rw [halfPathMass_routed]
  unfold pathProbability
  rw [pathGate_last,routedAngles_i]
  change halfPathMass angles i a * (if topBit i=topBit a then _ else _) = _
  rw [route_final_probability]
  split <;> simp

lemma routed_mass_j (angles : ButterflyAngles (K+1)) (i j p a : ButterflyMode (K+1)) (hij : i≠j) :
    Complex.normSq (butterflyCircuit (routedAngles angles i j p) j a) =
      if topBit a=topBit p+1 then halfPathMass angles j a else 0 := by
  rw [circuit_probability_product,Fin.prod_univ_castSucc]
  change halfPathMass (routedAngles angles i j p) j a * _ = _
  rw [halfPathMass_routed]
  unfold pathProbability
  rw [pathGate_last,routedAngles_j _ _ _ _ hij]
  change halfPathMass angles j a * (if topBit j=topBit a then _ else _) = _
  rw [route_final_probability]
  split <;> simp

end ButterflyVariance
