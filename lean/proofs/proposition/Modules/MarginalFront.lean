import FrozenConditional
import MeanZeroProduct

open MeasureTheory Matrix Finset Function
open scoped BigOperators ENNReal
noncomputable section
namespace ButterflyVariance

variable {K : ℕ}

def frontIndex : ButterflyMode (K+1) ↪ ButterflyAngleIndex (K+1) :=
  ⟨fun p => Sum.inr (0,p), fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2⟩

def frontSet (K : ℕ) : Finset (ButterflyAngleIndex (K+1)) :=
  univ.map frontIndex

def frontEquiv (K : ℕ) : ButterflyMode (K+1) ≃ frontSet K :=
  Equiv.ofBijective (fun p => ⟨frontIndex p,mem_map.mpr ⟨p,mem_univ _,rfl⟩⟩)
    ⟨fun a b h => frontIndex.injective (congrArg Subtype.val h), fun x => by
      obtain ⟨p,_,hp⟩ := mem_map.mp x.2
      exact ⟨p,Subtype.ext hp⟩⟩

lemma frontSet_mem (x : ButterflyAngleIndex (K+1)) :
    x ∈ frontSet K ↔ ∃ p : ButterflyMode (K+1), x = Sum.inr (0,p) := by
  simp only [frontSet,mem_map,mem_univ,true_and]
  exact exists_congr fun _ => eq_comm

lemma frontEquiv_value (p : ButterflyMode (K+1)) :
    ((frontEquiv K p : frontSet K) : ButterflyAngleIndex (K+1)) = Sum.inr (0,p) := rfl

lemma front_update_eq (angles : ButterflyAngles (K+1)) (θ : frontSet K → ℝ) :
    updateFinset angles (frontSet K) θ =
      setFrontPhase angles (fun p => θ (frontEquiv K p)) := by
  funext x
  unfold updateFinset setFrontPhase
  by_cases h : x ∈ frontSet K
  · rw [dite_eq_left h,dite_eq_left ((frontSet_mem x).mp h)]
    congr 1
    apply Subtype.ext
    exact Classical.choose_spec ((frontSet_mem x).mp h)
  · rw [dite_eq_right h,dite_eq_right (fun h' => h ((frontSet_mem x).mpr h'))]

lemma setFrontPhase_idem (angles : ButterflyAngles (K+1)) (θ η : ButterflyMode (K+1) → ℝ) :
    setFrontPhase (setFrontPhase angles θ) η = setFrontPhase angles η := by
  funext x
  unfold setFrontPhase
  split <;> rfl

lemma setFrontPhase_continuous (θ : ButterflyMode (K+1) → ℝ) :
    Continuous (fun angles => setFrontPhase angles θ) := by
  apply continuous_pi
  intro x
  unfold setFrontPhase
  split
  · exact continuous_const
  · exact continuous_apply x

lemma setFrontPhase_continuous_phase (angles : ButterflyAngles (K+1)) :
    Continuous (setFrontPhase angles) := by
  apply continuous_pi
  intro x
  unfold setFrontPhase
  split
  · exact continuous_apply _
  · exact continuous_const

lemma front_lmarginal (g : ButterflyAngles (K+1) → ℝ≥0∞)
    (angles : ButterflyAngles (K+1)) :
    lmarginal (fun _ => uniformAngle) (frontSet K) g angles =
      ∫⁻ θ, g (setFrontPhase angles θ) ∂angleProduct (ButterflyMode (K+1)) := by
  unfold lmarginal angleProduct
  simp_rw [front_update_eq]
  have h := ((measurePreserving_piCongrLeft (fun _ : ButterflyMode (K+1) => uniformAngle)
    (frontEquiv K).symm).lintegral_map_equiv (fun θ => g (setFrontPhase angles θ))).symm
  rw [← h]
  apply lintegral_congr
  intro y
  have hy : (fun p => y (frontEquiv K p)) =
      (MeasurableEquiv.piCongrLeft (fun _ : ButterflyMode (K+1) => ℝ) (frontEquiv K).symm) y := by
    funext p
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    simp
  rw [hy]

end ButterflyVariance
