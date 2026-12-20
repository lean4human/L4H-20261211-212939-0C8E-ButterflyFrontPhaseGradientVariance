import ActualWeightedMoment

open MeasureTheory Finset
open scoped BigOperators

namespace ButterflyWalsh

theorem highWeight_integrated_bound (d B : ℕ) (i j : ButterflyMode (2+(d+1))) (hij : i≠j) :
    (∫ ω, circuitMass i j ω 0 * ∑ a, highWeight B a * circuitMass i j ω a
      ∂butterflyInitialization (2+(d+1))) ≤ 2*(B:ℝ)/2^(2+(d+1)) := by
  classical
  let e := Equiv.ofBijective (joinMode (j:=d+1)) ⟨joinMode_injective,joinMode_surjective⟩
  let I (a : ButterflyMode (2+(d+1))) :=
    ∫ ω, circuitMass i j ω 0 * circuitMass i j ω a ∂butterflyInitialization (2+(d+1))
  have hInt (a : ButterflyMode (2+(d+1))) : Integrable (fun ω => circuitMass i j ω 0 * circuitMass i j ω a)
      (butterflyInitialization (2+(d+1))) :=
    ButterflyVariance.continuous_integrable_angleProduct ((circuitMass_continuous i j 0).mul (circuitMass_continuous i j a))
  have hW (a : ButterflyMode (2+(d+1))) : 0 ≤ highWeight B a := by
    unfold highWeight
    dsimp only
    split <;> positivity
  calc
    _ ≤ ∑ a, highWeight B a * I a :=
      integral_weighted_moment _ _ 0 _ I hW hInt (fun _ => le_rfl)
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
      have hh := circuitMass_joint_bound i j 0 _ hij (Fin.natAdd 2 t) hbit higher
      simpa only [I,Fin.val_natAdd,show 2+(d+1)=d+3 by omega,Nat.add_comm 2 t.val] using hh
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
