import CoordinateIndependence

open MeasureTheory ProbabilityTheory Matrix Finset Function
open scoped BigOperators
noncomputable section
namespace ButterflyVariance
open ButterflyWalsh
variable {K : ℕ}

lemma pathProbability_continuous (i a : ButterflyMode K) (s : Fin K) :
    Continuous (fun angles : ButterflyAngles K => pathProbability angles i a s) := by
  unfold pathProbability
  split <;> fun_prop

lemma halfPathMass_continuous (i a : ButterflyMode (K+1)) :
    Continuous (fun angles => halfPathMass angles i a) := by
  unfold halfPathMass
  exact continuous_finsetProd _ fun s _ => pathProbability_continuous _ _ _

def halfGates (i a : ButterflyMode (K+1)) : Finset (ButterflyAngleIndex (K+1)) :=
  univ.image fun s : Fin K => pathGate i a s.castSucc

lemma halfPathMass_congr (i a : ButterflyMode (K+1)) (x y : ButterflyAngles (K+1))
    (h : ∀ s ∈ halfGates i a, x s=y s) :
    halfPathMass x i a = halfPathMass y i a := by
  unfold halfPathMass
  apply Finset.prod_congr rfl
  intro s _
  unfold pathProbability
  rw [h _ (mem_image.mpr ⟨s,mem_univ _,rfl⟩)]

lemma halfGates_disjoint (i a j b : ButterflyMode (K+1)) (h : topBit a≠topBit b) :
    Disjoint (halfGates i a) (halfGates j b) := by
  refine Finset.disjoint_left.mpr ?_
  intro q hq hq'
  obtain ⟨s,_,hs⟩ := mem_image.mp hq
  obtain ⟨t,_,ht⟩ := mem_image.mp hq'
  have he := hs.trans ht.symm
  have hst : s=t := Fin.castSucc_injective _ (gate_same_level _ _ _ _ _ _ he)
  subst t
  exact h (((gate_overlap_iff _ _ _ _ _).mp he).2 (Fin.last K) s.isLt)

lemma halfGates_last_disjoint (i a j b : ButterflyMode (K+1)) :
    Disjoint (halfGates i a) {pathGate j b (Fin.last K)} := by
  refine Finset.disjoint_left.mpr ?_
  intro q hq hq'
  obtain ⟨s,_,hs⟩ := mem_image.mp hq
  rw [mem_singleton] at hq'
  exact pathGate_ne_last i a s (rowGate j) ((hs.trans hq').trans (pathGate_last j b))

lemma halfPathMass_mul_halfPathMass (i a b j c : ButterflyMode (K+1))
    (hac : topBit a≠topBit c) (hbc : topBit b≠topBit c) :
    (∫ angles, (halfPathMass angles i a*halfPathMass angles i b)*halfPathMass angles j c
      ∂butterflyInitialization (K+1)) =
      (∫ angles, halfPathMass angles i a*halfPathMass angles i b ∂butterflyInitialization (K+1)) *
      (∫ angles, halfPathMass angles j c ∂butterflyInitialization (K+1)) := by
  exact integral_mul_of_coord_disjoint (halfGates i a ∪ halfGates i b) (halfGates j c)
    (disjoint_union_left.mpr ⟨halfGates_disjoint _ _ _ _ hac,halfGates_disjoint _ _ _ _ hbc⟩)
    _ _ ((halfPathMass_continuous _ _).mul (halfPathMass_continuous _ _)) (halfPathMass_continuous _ _)
    (fun x y h => by rw [halfPathMass_congr i a x y (fun s hs => h s (mem_union_left _ hs)),
      halfPathMass_congr i b x y (fun s hs => h s (mem_union_right _ hs))])
    (halfPathMass_congr j c)

lemma halfSingleMoment (i a : ButterflyMode (K+1)) :
    (∫ angles, halfPathMass angles i a ∂butterflyInitialization (K+1)) = (1/2:ℝ)^K := by
  have h : (∫ angles, halfPathMass angles i a * pathProbability angles i a (Fin.last K)
      ∂butterflyInitialization (K+1)) =
      (∫ angles, halfPathMass angles i a ∂butterflyInitialization (K+1)) * (1/2:ℝ) := by
    have h1 := integral_mul_of_coord_disjoint (halfGates i a) {pathGate i a (Fin.last K)}
      (halfGates_last_disjoint i a i a)
      (fun angles => halfPathMass angles i a)
      (fun angles => pathProbability angles i a (Fin.last K))
      (halfPathMass_continuous i a) (pathProbability_continuous i a _)
      (halfPathMass_congr i a)
      (fun x y h => by unfold pathProbability; rw [h _ (mem_singleton_self _)])
    have h2 : (∫ angles, pathProbability angles i a (Fin.last K) ∂butterflyInitialization (K+1)) = 1/2 := by
      simp_rw [pathProbability_coord]
      change (∫ angles, coordProbability (decide (i (Fin.last K)=a (Fin.last K)))
        (angles (pathGate i a (Fin.last K))) ∂Measure.pi (fun _ => uniformAngle)) = _
      rw [← integral_map (measurable_pi_apply _).aemeasurable (by
        unfold coordProbability; split <;> exact (by fun_prop : Continuous _).aestronglyMeasurable)]
      rw [(measurePreserving_eval (fun _ : ButterflyAngleIndex (K+1) => uniformAngle)
        (pathGate i a (Fin.last K))).map_eq,coordProbability_integral]
    change (∫ angles, pathProbability angles i a (Fin.last K) ∂angleProduct (ButterflyAngleIndex (K+1))) = 1/2 at h2
    rw [h2] at h1
    exact h1
  have he (angles : ButterflyAngles (K+1)) :
      halfPathMass angles i a * pathProbability angles i a (Fin.last K) =
        Complex.normSq (butterflyCircuit angles i a) := by
    rw [circuit_probability_product,Fin.prod_univ_castSucc]
    rfl
  simp_rw [he] at h
  rw [path_single_moment,pow_succ] at h
  linarith

end ButterflyVariance
