import SmoothCircuit

open Matrix MeasureTheory Set Function
open scoped BigOperators ENNReal
noncomputable section
namespace ButterflyVariance

variable {K blocks : ℕ}

def addFrontPhase (angles : ButterflyAngles (K+1)) (p : ButterflyMode (K+1)) (t : ℝ) :
    ButterflyAngles (K+1) :=
  update angles (Sum.inr (0,p)) (angles (Sum.inr (0,p)) + t)

lemma diagonal_add {levels : ℕ} (u v : ButterflyMode levels → ℝ) :
    butterflyDiagonal (fun x => u x + v x) = butterflyDiagonal u * butterflyDiagonal v := by
  unfold butterflyDiagonal
  rw [Matrix.diagonal_mul_diagonal]
  congr
  funext x
  rw [neg_add, Circle.exp_add, Circle.coe_mul]

def phaseShift {levels : ℕ} (p : ButterflyMode levels) (t : ℝ) :
    ButterflyMode levels → ℝ :=
  fun m => if m=p then t else 0

lemma frontPhase_mul (angles : ButterflyAngles (K+1)) (p : ButterflyMode (K+1))
    (t : ℝ) :
    butterflyCircuit (addFrontPhase angles p t) =
      butterflyCircuit angles * butterflyDiagonal (phaseShift p t) := by
  classical
  let L := ((List.finRange K).map (Fin.succ : Fin K → Fin (K+1))).reverse
  have hL : (List.finRange (K+1)).reverse = L ++ [0] := by
    simp [L, List.finRange_succ]
  unfold butterflyCircuit
  rw [hL, List.map_append, List.map_append, List.prod_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hprefix : (L.map fun l =>
      butterflyRotation (addFrontPhase angles p t) l *
        butterflyDiagonal (fun m => addFrontPhase angles p t (Sum.inr (l,m)))) =
      L.map fun l => butterflyRotation angles l *
        butterflyDiagonal (fun m => angles (Sum.inr (l,m))) := by
    apply List.map_congr_left
    intro l hl
    have hne : l ≠ 0 := by
      simp only [L, List.mem_reverse, List.mem_map] at hl
      obtain ⟨i,_,rfl⟩ := hl
      exact Fin.succ_ne_zero _
    have hrot : butterflyRotation (addFrontPhase angles p t) l = butterflyRotation angles l := by
      apply Matrix.ext
      intro r c
      simp [butterflyRotation, addFrontPhase, update_of_ne]
    have hd : (fun m => addFrontPhase angles p t (Sum.inr (l,m))) =
        (fun m => angles (Sum.inr (l,m))) := by
      funext m
      apply update_of_ne
      simp [hne]
    rw [hrot, hd]
  rw [hprefix]
  have hrot : butterflyRotation (addFrontPhase angles p t) 0 = butterflyRotation angles 0 := by
    apply Matrix.ext
    intro r c
    simp [butterflyRotation, addFrontPhase, update_of_ne]
  rw [hrot]
  have hd : (fun m => addFrontPhase angles p t (Sum.inr (0,m))) =
      (fun m => angles (Sum.inr (0,m)) + phaseShift p t m) := by
    funext m
    by_cases hm : m=p
    · subst m
      simp [addFrontPhase, phaseShift]
    · simp [addFrontPhase, phaseShift, update_of_ne, hm]
  rw [hd, diagonal_add]
  simp only [mul_assoc]

def unshiftedLoss (fit : 4*blocks ≤ 2^(K+1)) (data : ButterflyMode (K+1) → ℝ)
    (i j : ButterflyMode (K+1)) (angles : ButterflyAngles (K+1)) :=
  butterflyLoss fit (butterflyCircuit angles * butterflyDiagonal data *
    butterflyHadamard (K+1)) i j

lemma shiftedLoss_eq_addPhase (fit : 4*blocks ≤ 2^(K+1))
    (data : ButterflyMode (K+1) → ℝ) (i j p : ButterflyMode (K+1))
    (angles : ButterflyAngles (K+1)) (t : ℝ) :
    shiftedLoss fit data i j p (angles,t) =
      unshiftedLoss fit data i j (addFrontPhase angles p t) := by
  unfold shiftedLoss unshiftedLoss
  rw [frontPhase_mul]
  have h : (fun mode => data mode + (if mode=p then t else 0)) =
      (fun mode => phaseShift p t mode + data mode) := by
    funext m
    rw [add_comm]
    rfl
  rw [h, diagonal_add]
  simp only [mul_assoc]

lemma loss_update_periodic (fit : 4*blocks ≤ 2^(K+1))
    (data : ButterflyMode (K+1) → ℝ) (i j p : ButterflyMode (K+1))
    (angles : ButterflyAngles (K+1)) :
    Function.Periodic (fun s : ℝ => unshiftedLoss fit data i j
      (update angles (Sum.inr (0,p)) s)) (2*Real.pi) := by
  intro s
  unfold unshiftedLoss
  apply congrArg (fun U => butterflyLoss fit (U * butterflyDiagonal data * butterflyHadamard (K+1)) i j)
  unfold butterflyCircuit
  congr 1
  apply List.map_congr_left
  intro lev _
  have hrot : butterflyRotation (update angles (Sum.inr (0,p)) (s+2*Real.pi)) lev =
      butterflyRotation (update angles (Sum.inr (0,p)) s) lev := by
    apply Matrix.ext
    intro r c
    simp [butterflyRotation, update_of_ne]
  rw [hrot]
  congr 1
  unfold butterflyDiagonal
  congr
  funext m
  change (Circle.exp (-(update angles (Sum.inr (0,p)) (s+2*Real.pi) (Sum.inr (lev,m)))) : ℂ) = (Circle.exp (-(update angles (Sum.inr (0,p)) s (Sum.inr (lev,m)))) : ℂ)
  by_cases h : Sum.inr (lev,m) = (Sum.inr (0,p) : ButterflyAngleIndex (K+1))
  · rw [h, update_self, update_self, neg_add, ← sub_eq_add_neg, Circle.exp_sub_two_pi]
  · simp only [update_of_ne h]

lemma frontGradient_update_deriv (fit : 4*blocks ≤ 2^(K+1))
    (data : ButterflyMode (K+1) → ℝ) (i j p : ButterflyMode (K+1))
    (angles : ButterflyAngles (K+1)) (s : ℝ) :
    butterflyFrontGradient fit (update angles (Sum.inr (0,p)) s) data i j p =
      deriv (fun v => unshiftedLoss fit data i j (update angles (Sum.inr (0,p)) v)) s := by
  let f := fun v => unshiftedLoss fit data i j (update angles (Sum.inr (0,p)) v)
  have h : (fun t => shiftedLoss fit data i j p
      (update angles (Sum.inr (0,p)) s,t)) = fun t => f (s+t) := by
    funext t
    rw [shiftedLoss_eq_addPhase]
    simp [addFrontPhase, f]
  change deriv (fun t => shiftedLoss fit data i j p
      (update angles (Sum.inr (0,p)) s,t)) 0 = deriv f s
  rw [h]
  simpa using deriv_comp_const_add f s (0 : ℝ)

lemma loss_update_smooth (fit : 4*blocks ≤ 2^(K+1))
    (data : ButterflyMode (K+1) → ℝ) (i j p : ButterflyMode (K+1))
    (angles : ButterflyAngles (K+1)) :
    ContDiff ℝ 1 (fun s : ℝ => unshiftedLoss fit data i j
      (update angles (Sum.inr (0,p)) s)) := by
  unfold unshiftedLoss
  apply loss_smooth
  intro r c
  apply matrixMul_smooth
  · apply matrixMul_smooth
    · apply circuit_smooth
      apply contDiff_pi.mpr
      intro j
      by_cases h : j = Sum.inr (0,p)
      · subst j
        simp only [update_self]; exact contDiff_id
      · simp only [update_of_ne h]
        exact contDiff_const
    · intro _ _
      exact contDiff_const
  · intro _ _
    exact contDiff_const

lemma coordinate_gradient_zero (fit : 4*blocks ≤ 2^(K+1))
    (data : ButterflyMode (K+1) → ℝ) (i j p : ButterflyMode (K+1))
    (angles : ButterflyAngles (K+1)) :
    (∫ s, butterflyFrontGradient fit (update angles (Sum.inr (0,p)) s)
      data i j p ∂uniformAngle) = 0 := by
  simp_rw [frontGradient_update_deriv]
  rw [uniformAngle_integral]
  have hs := loss_update_smooth fit data i j p angles
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun _ _ => (hs.differentiable one_ne_zero).differentiableAt)
    (hs.continuous_deriv_one.intervalIntegrable _ _)]
  have hp := loss_update_periodic fit data i j p angles 0
  change unshiftedLoss fit data i j (update angles (Sum.inr (0,p)) (0+2*Real.pi)) = _ at hp
  rw [zero_add] at hp
  rw [hp, sub_self, mul_zero]

end ButterflyVariance
