import FrozenLastGate

open Matrix MeasureTheory Function
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

variable {K blocks : ℕ}

def lastIndex (g : ButterflyPairLabel (Fin.last K)) : ButterflyAngleIndex (K+1) :=
  Sum.inl ⟨Fin.last K,g⟩

lemma circuit_last_update_eq (angles : ButterflyAngles (K+1))
    (g : ButterflyPairLabel (Fin.last K)) (θ : ℝ)
    (T : Matrix (ButterflyMode (K+1)) (ButterflyMode (K+1)) ℂ) :
    butterflyCircuit (update angles (lastIndex g) θ) * T =
      rotateRows (butterflyCircuit (update angles (lastIndex g) 0) * T)
        (gateMode (Fin.last K) g 0) (gateMode (Fin.last K) g 1) θ := by
  classical
  let rest := ((List.finRange K).map (Fin.castSucc : Fin K → Fin (K+1))).reverse
  have hL : (List.finRange (K+1)).reverse = Fin.last K :: rest := by
    simp [rest, List.finRange_succ_last]
  have hD (l : Fin (K+1)) (t : ℝ) :
      (fun m => update angles (lastIndex g) t (Sum.inr (l,m))) =
        (fun m => angles (Sum.inr (l,m))) := by
    funext m
    apply update_of_ne
    simp [lastIndex]
  have hrest (t : ℝ) :
      (rest.map fun l => butterflyRotation (update angles (lastIndex g) t) l *
        butterflyDiagonal (fun m => update angles (lastIndex g) t (Sum.inr (l,m)))) =
      rest.map fun l => butterflyRotation angles l *
        butterflyDiagonal (fun m => angles (Sum.inr (l,m))) := by
    apply List.map_congr_left
    intro l hl
    have hne : l ≠ Fin.last K := by
      simp only [rest, List.mem_reverse, List.mem_map] at hl
      obtain ⟨i,_,rfl⟩ := hl
      exact Fin.castSucc_ne_last i
    rw [hD]
    congr 1
    apply Matrix.ext
    intro r c
    have hi : (Sum.inl ⟨l,fun b => c b.1⟩ : ButterflyAngleIndex (K+1)) ≠ lastIndex g := by
      intro hh
      apply hne
      exact congrArg (fun x : Σ l : Fin (K+1), ButterflyPairLabel l => x.1)
        (Sum.inl.inj hh)
    unfold butterflyRotation
    simp only [update_of_ne hi]
  unfold butterflyCircuit
  rw [hL]
  simp only [List.map_cons, List.prod_cons]
  rw [hD, hD, hrest, hrest]
  simp only [mul_assoc]
  exact update_rotation_rows (Fin.last K) g angles θ _

lemma shiftedLoss_last_samples (fit : 4*blocks ≤ 2^(K+1))
    (data : ButterflyMode (K+1) → ℝ) (i j p : ButterflyMode (K+1))
    (angles : ButterflyAngles (K+1)) (g : ButterflyPairLabel (Fin.last K))
    (θ t : ℝ) :
    let f := fun x => shiftedLoss fit data i j p (update angles (lastIndex g) x,t)
    f θ = sampleA θ*f 0 + sampleB θ*f (Real.pi/2) + sampleC θ*f (Real.pi/4) := by
  let T := butterflyDiagonal (fun mode => data mode + if mode = p then t else 0) *
    butterflyHadamard (K+1)
  let U := butterflyCircuit (update angles (lastIndex g) 0) * T
  have he (x : ℝ) :
      butterflyCircuit (update angles (lastIndex g) x) * T =
        rotateRows U (gateMode (Fin.last K) g 0) (gateMode (Fin.last K) g 1) x :=
    circuit_last_update_eq angles g x T
  have h (x : ℝ) : shiftedLoss fit data i j p (update angles (lastIndex g) x,t) =
      butterflyLoss fit (rotateRows U (gateMode (Fin.last K) g 0)
        (gateMode (Fin.last K) g 1) x) i j := by
    have hm := congrArg (fun A => butterflyLoss fit A i j) (he x)
    simpa only [shiftedLoss, mul_assoc, T] using hm
  dsimp only
  rw [h θ, h 0, h (Real.pi/2), h (Real.pi/4)]
  exact loss_rotation_samples fit U (gateMode_ne (Fin.last K) g) i j θ

lemma gradient_last_samples (fit : 4*blocks ≤ 2^(K+1))
    (data : ButterflyMode (K+1) → ℝ) (i j p : ButterflyMode (K+1))
    (angles : ButterflyAngles (K+1)) (g : ButterflyPairLabel (Fin.last K)) (θ : ℝ) :
    let f := fun x => butterflyFrontGradient fit (update angles (lastIndex g) x) data i j p
    f θ = sampleA θ*f 0 + sampleB θ*f (Real.pi/2) + sampleC θ*f (Real.pi/4) := by
  let F (x t : ℝ) := shiftedLoss fit data i j p (update angles (lastIndex g) x,t)
  have hF (x : ℝ) : HasDerivAt (F x) (deriv (F x) 0) 0 := by
    have h := (shiftedLoss_smooth fit data i j p).differentiable one_ne_zero
    have hm : Differentiable ℝ (fun t : ℝ => (update angles (lastIndex g) x,t)) :=
      Differentiable.prodMk (differentiable_const _) differentiable_id
    exact (h.comp hm).differentiableAt.hasDerivAt
  have he : F θ = fun t => sampleA θ*F 0 t + sampleB θ*F (Real.pi/2) t + sampleC θ*F (Real.pi/4) t :=
    funext (shiftedLoss_last_samples fit data i j p angles g θ)
  change deriv (F θ) 0 = sampleA θ*deriv (F 0) 0 +
    sampleB θ*deriv (F (Real.pi/2)) 0 + sampleC θ*deriv (F (Real.pi/4)) 0
  rw [he]
  exact ((((hF 0).const_mul (sampleA θ)).add ((hF (Real.pi/2)).const_mul (sampleB θ))).add
    ((hF (Real.pi/4)).const_mul (sampleC θ))).deriv

theorem frontGradient_last_harmonic (fit : 4*blocks ≤ 2^(K+1))
    (data : ButterflyMode (K+1) → ℝ) (i j p : ButterflyMode (K+1))
    (angles : ButterflyAngles (K+1)) (g : ButterflyPairLabel (Fin.last K)) :
    ∃ A B C : ℝ, ∀ θ, butterflyFrontGradient fit (update angles (lastIndex g) θ) data i j p =
      harmonic A B C θ := by
  let f (x : ℝ) := butterflyFrontGradient fit (update angles (lastIndex g) x) data i j p
  refine ⟨(f 0 + f (Real.pi/2))/2, (f 0 - f (Real.pi/2))/2,
    f (Real.pi/4) - (f 0 + f (Real.pi/2))/2, fun θ => ?_⟩
  change f θ = _
  have h : f θ = sampleA θ*f 0 + sampleB θ*f (Real.pi/2) + sampleC θ*f (Real.pi/4) :=
    gradient_last_samples fit data i j p angles g θ
  rw [h]
  unfold sampleA sampleB sampleC harmonic
  rw [Real.cos_two_mul, Real.sin_two_mul]
  linear_combination (f (Real.pi/2)) * Real.cos_sq_add_sin_sq θ

theorem frozen_fix_two_last_coordinates (fit : 4*blocks ≤ 2^(K+1))
    (data : ButterflyMode (K+1) → ℝ) (i j p : ButterflyMode (K+1))
    {g h : ButterflyPairLabel (Fin.last K)} (hgh : g ≠ h) (θ η : ℝ) :
    (∫ a, (butterflyFrontGradient fit (update (update a (lastIndex g) θ) (lastIndex h) η)
      data i j p)^2 ∂butterflyInitialization (K+1)) ≤
      9 * butterflyFrontVariance fit data i j p := by
  rw [frontVariance_eq_square]
  have he : lastIndex g ≠ lastIndex h := by
    intro hh
    apply hgh
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj hh)).2
  exact fix_two_rotation_coordinates _ (frontGradient_continuous fit data i j p) he θ η
    (fun a => frontGradient_last_harmonic fit data i j p a g)
    (fun a => frontGradient_last_harmonic fit data i j p a h)

end ButterflyVariance
