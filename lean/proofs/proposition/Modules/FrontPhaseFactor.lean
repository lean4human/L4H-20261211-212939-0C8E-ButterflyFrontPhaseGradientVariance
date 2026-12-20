import PhaseContraction
import MeanZero

open Matrix Function Finset
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

variable {K : ℕ}

def setFrontPhase (angles : ButterflyAngles (K+1)) (θ : ButterflyMode (K+1) → ℝ) :
    ButterflyAngles (K+1) :=
  fun x => if h : ∃ p, x=Sum.inr (0,p) then θ (Classical.choose h) else angles x

lemma setFrontPhase_front (angles : ButterflyAngles (K+1)) (θ : ButterflyMode (K+1) → ℝ)
    (p : ButterflyMode (K+1)) :
    setFrontPhase angles θ (Sum.inr (0,p)) = θ p := by
  unfold setFrontPhase
  split
  · rename_i h
    have hc : p = Classical.choose h :=
      congrArg Prod.snd (Sum.inr.inj (Classical.choose_spec h))
    exact congrArg θ hc.symm
  · rename_i h
    exact False.elim (h ⟨p,rfl⟩)

lemma setFrontPhase_rotation (angles : ButterflyAngles (K+1)) (θ : ButterflyMode (K+1) → ℝ)
    (l : Fin (K+1)) :
    butterflyRotation (setFrontPhase angles θ) l = butterflyRotation angles l := by
  apply Matrix.ext
  intro i j
  simp [butterflyRotation,setFrontPhase]

lemma setFrontPhase_other (angles : ButterflyAngles (K+1)) (θ : ButterflyMode (K+1) → ℝ)
    {l : Fin (K+1)} (hl : l≠0) (p : ButterflyMode (K+1)) :
    setFrontPhase angles θ (Sum.inr (l,p)) = angles (Sum.inr (l,p)) := by
  unfold setFrontPhase
  split
  · rename_i h
    obtain ⟨r,hr⟩ := h
    exact False.elim (hl (congrArg Prod.fst (Sum.inr.inj hr)))
  · rfl

lemma circuit_front_factor (angles : ButterflyAngles (K+1)) (θ : ButterflyMode (K+1) → ℝ) :
    butterflyCircuit (setFrontPhase angles θ) =
      butterflyCircuit (setFrontPhase angles 0) * butterflyDiagonal θ := by
  let L := ((List.finRange K).map (Fin.succ : Fin K → Fin (K+1))).reverse
  have hL : (List.finRange (K+1)).reverse = L ++ [0] := by simp [L,List.finRange_succ]
  unfold butterflyCircuit
  rw [hL]
  simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,setFrontPhase_rotation]
  have hp : (L.map fun l => butterflyRotation angles l *
      butterflyDiagonal (fun m => setFrontPhase angles θ (Sum.inr (l,m)))) =
      L.map fun l => butterflyRotation angles l *
      butterflyDiagonal (fun m => setFrontPhase angles 0 (Sum.inr (l,m))) := by
    apply List.map_congr_left
    intro l hl
    have hne : l≠0 := by
      simp only [L,List.mem_reverse,List.mem_map] at hl
      obtain ⟨i,_,rfl⟩ := hl
      exact Fin.succ_ne_zero _
    simp_rw [setFrontPhase_other _ _ hne]
  rw [hp]
  simp_rw [setFrontPhase_front]
  have h0 : butterflyDiagonal (0 : ButterflyMode (K+1) → ℝ) = 1 := by
    unfold butterflyDiagonal
    simp
  rw [h0]
  simp only [mul_assoc,mul_one]

lemma setFrontPhase_self (angles : ButterflyAngles (K+1)) :
    setFrontPhase angles (fun p => angles (Sum.inr (0,p))) = angles := by
  funext x
  unfold setFrontPhase
  split
  · rename_i h
    exact (congrArg angles (Classical.choose_spec h)).symm
  · rfl

end ButterflyVariance
