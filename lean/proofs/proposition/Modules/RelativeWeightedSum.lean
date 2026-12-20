import BlockTranslation

open MeasureTheory Finset
open scoped BigOperators

namespace ButterflyWalsh

def bitTranslate {K : ℕ} (p : ButterflyMode K) : ButterflyMode K ≃ ButterflyMode K where
  toFun a := fun i => a i+p i
  invFun a := fun i => a i+p i
  left_inv a := by
    funext i
    change a i + p i + p i = a i
    have h (x : Fin 2) : x+x=0 := by fin_cases x <;> decide
    rw [add_assoc,h,add_zero]
  right_inv a := by
    funext i
    change a i + p i + p i = a i
    have h (x : Fin 2) : x+x=0 := by fin_cases x <;> decide
    rw [add_assoc,h,add_zero]

noncomputable def relativeWeight {d : ℕ} (B : ℕ) (p a : ButterflyMode (2+d)) : ℝ :=
  highWeight B (bitTranslate p a)

theorem relativeWeight_translate {d : ℕ} (B : ℕ) (p a : ButterflyMode (2+d)) :
    relativeWeight B p (bitTranslate p a) = highWeight B a := by
  unfold relativeWeight
  exact congrArg (highWeight B) ((bitTranslate p).left_inv a)

theorem translate_highest {K : ℕ} (p a : ButterflyMode K) (t : Fin K)
    (ht : (0 : ButterflyMode K) t≠a t)
    (hmore : ∀ k : Fin K, t.val<k.val → (0 : ButterflyMode K) k=a k) :
    p t≠(bitTranslate p a) t ∧
      ∀ k : Fin K, t.val<k.val → p k=(bitTranslate p a) k := by
  constructor
  · intro h
    change p t=a t+p t at h
    apply ht
    exact add_right_cancel (show 0+p t=a t+p t by simpa only [zero_add] using h)
  · intro k hk
    change p k=a k+p k
    rw [← hmore k hk]
    exact (zero_add _).symm

theorem relativeWeight_nonneg {d : ℕ} (B : ℕ) (p a : ButterflyMode (2+d)) :
    0 ≤ relativeWeight B p a := by
  unfold relativeWeight highWeight
  dsimp only
  split <;> positivity

theorem relativeWeight_integrated_bound (d B : ℕ) (i j p : ButterflyMode (2+(d+1))) (hij : i≠j) :
    (∫ ω, circuitMass i j ω p * ∑ a, relativeWeight B p a * circuitMass i j ω a
      ∂butterflyInitialization (2+(d+1))) ≤ 2*(B:ℝ)/2^(2+(d+1)) := by
  classical
  let e := Equiv.ofBijective (joinMode (j:=d+1)) ⟨joinMode_injective,joinMode_surjective⟩
  let I (a : ButterflyMode (2+(d+1))) :=
    ∫ ω, circuitMass i j ω p * circuitMass i j ω (bitTranslate p a) ∂butterflyInitialization (2+(d+1))
  have hInt (a : ButterflyMode (2+(d+1))) : Integrable (fun ω => circuitMass i j ω p * circuitMass i j ω a)
      (butterflyInitialization (2+(d+1))) :=
    ButterflyVariance.continuous_integrable_angleProduct ((circuitMass_continuous i j p).mul (circuitMass_continuous i j a))
  calc
    _ ≤ ∑ a, relativeWeight B p a *
        (∫ ω, circuitMass i j ω p * circuitMass i j ω a ∂butterflyInitialization (2+(d+1))) :=
      integral_weighted_moment _ _ p _ _ (relativeWeight_nonneg B p) hInt (fun _ => le_rfl)
    _ = ∑ a, highWeight B a * I a := by
      rw [← (bitTranslate p).sum_comp]
      simp only [relativeWeight_translate,I]
    _ = ∑ h : {x : Bits (d+1) // x≠0}, (prefixTransform B h.val)^2 * I (joinMode (0,h.val)) := by
      rw [← e.sum_comp (fun a => highWeight B a * I a), Fintype.sum_prod_type]
      change (∑ a : Fin 4, ∑ b : Bits (d+1), highWeight B (joinMode (a,b)) * I (joinMode (a,b))) = _
      simp_rw [highWeight_join]
      rw [Finset.sum_eq_single (0:Fin 4)]
      · simp only [true_and, ite_mul, zero_mul]
        rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
        simp
      · intro a ha hn
        simp [hn]
      · simp
    _ = ∑ t : Fin (d+1), ∑ h : Bits t.val,
         (prefixTransform B (embeddedShell t h))^2 * I (joinMode (0,embeddedShell t h)) := by
      exact nonzero_shell_sum (fun h => (prefixTransform B h)^2 * I (joinMode (0,h)))
    _ ≤ ∑ t : Fin (d+1), ∑ h : Bits t.val,
        (prefixTransform B (embeddedShell t h))^2 * (8 * rowMoment (d+3) (t.val+2)) := by
      apply Finset.sum_le_sum
      intro t ht
      apply Finset.sum_le_sum
      intro h hh
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      obtain ⟨hbit,higher⟩ := join_zero_highest t h
      obtain ⟨hbit',higher'⟩ := translate_highest p _ _ hbit higher
      have hb := circuitMass_joint_bound i j p _ hij (Fin.natAdd 2 t) hbit' higher'
      simpa only [I,Fin.val_natAdd,show 2+(d+1)=d+3 by omega,Nat.add_comm 2 t.val] using hb
    _ = 8 * ∑ t : Fin (d+1), rowMoment (d+3) (t.val+2) *
        ∑ h : Bits t.val, (prefixTransform B (embeddedShell t h))^2 := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.sum_congr rfl
      intro h hh
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (highShell_weighted_moment d B) (by norm_num : (0:ℝ) ≤ 8)
      convert h using 1
      ring

end ButterflyWalsh
