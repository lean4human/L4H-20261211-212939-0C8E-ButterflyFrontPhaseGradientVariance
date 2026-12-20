import CircuitUnitary

open Matrix Finset
open scoped BigOperators

namespace ButterflyWalsh

variable {K : ℕ}

theorem circuit_unitary (angles : ButterflyAngles K) :
    butterflyCircuit angles ∈ Matrix.unitaryGroup (ButterflyMode K) ℂ := by
  unfold butterflyCircuit
  apply Submonoid.list_prod_mem
  intro a ha
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
  exact mul_mem (rotation_unitary angles s) (diagonal_unitary _)

theorem character_symm {j : ℕ} (x y : Bits j) : character x y=character y x := by
  unfold character
  apply Finset.prod_congr rfl
  intro b hb
  rw [mul_comm]

theorem hadamard_unitary (K : ℕ) :
    butterflyHadamard K ∈ Matrix.unitaryGroup (ButterflyMode K) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff]
  change butterflyHadamard K * (butterflyHadamard K)ᴴ = 1
  apply Matrix.ext
  intro x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have he (a b : ButterflyMode K) : butterflyHadamard K a b =
      (character a b : ℂ) / (Real.sqrt ((2:ℝ)^K) : ℂ) := by
    unfold butterflyHadamard character
    rw [Finset.prod_pow_eq_pow_sum]
    push_cast
    rfl
  simp only [Matrix.conjTranspose_apply,he,star_div₀,Complex.star_def,Complex.conj_ofReal]
  simp_rw [div_mul_div_comm, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity : 0 ≤ (2:ℝ)^K)]
  rw [← Finset.sum_div]
  simp_rw [← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum, character_orthogonal]
  by_cases h : x=y
  · rw [ite_eq_left h,ite_eq_left h]
    apply div_self
    exact_mod_cast (pow_ne_zero K (by norm_num : (2:ℝ) ≠ 0))
  · rw [ite_eq_right h,ite_eq_right h,Complex.ofReal_zero,zero_div]

theorem evolved_unitary (angles : ButterflyAngles K) (f : ButterflyMode K→ℝ) :
    butterflyCircuit angles * butterflyDiagonal f * butterflyHadamard K ∈
      Matrix.unitaryGroup (ButterflyMode K) ℂ :=
  mul_mem (mul_mem (circuit_unitary angles) (diagonal_unitary f)) (hadamard_unitary K)

end ButterflyWalsh
