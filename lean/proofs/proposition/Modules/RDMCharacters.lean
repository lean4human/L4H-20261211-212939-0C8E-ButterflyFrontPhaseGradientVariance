import SpreadFormula

open scoped BigOperators
open Finset

namespace ButterflyWalsh

private theorem sign_add (r x y : Fin 2) :
    (-1 : ℤ)^ (r.val*(x+y).val) = (-1 : ℤ)^(r.val*x.val) * (-1 : ℤ)^(r.val*y.val) := by
  fin_cases r <;> fin_cases x <;> fin_cases y <;> decide

theorem character_add {j : ℕ} (r x y : Bits j) :
    character r (fun i => x i + y i) = character r x * character r y := by
  simp only [character, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  exact_mod_cast sign_add (r i) (x i) (y i)

theorem character_zero {j : ℕ} (r : Bits j) : character r (fun _ => 0) = 1 := by
  apply character_eq_one_of_disjoint
  intro i
  exact Or.inr rfl

theorem lowCharacter_orthogonal (x y : Fin 4) :
    (∑ s : Fin 4, lowCharacter x s * lowCharacter y s) =
      if x=y then 4 else 0 := by
  fin_cases x <;> fin_cases y <;> decide

theorem lowCharacter_orthogonal_real (x y : Fin 4) :
    (∑ s : Fin 4, (lowCharacter x s : ℝ) * (lowCharacter y s : ℝ)) =
      if x=y then 4 else 0 := by
  exact_mod_cast lowCharacter_orthogonal x y

variable {j : ℕ}

abbrev Mode (j : ℕ) := Fin 4 × Bits j

noncomputable def walshEntry (x s : Mode j) : ℝ :=
  (lowCharacter x.1 s.1 : ℝ) * character s.2 x.2

def blockDigits (b : ℕ) (j : ℕ) : Bits j :=
  finFunctionFinEquiv.symm ⟨b % 2^j, Nat.mod_lt _ (by positivity)⟩

noncomputable def walshBlockGram (B : ℕ) (x y : Mode j) : ℝ :=
  ∑ b ∈ Finset.range B, ∑ s : Fin 4,
    walshEntry x (s,blockDigits b j) * walshEntry y (s,blockDigits b j)

theorem walshBlockGram_eq (B : ℕ) (x y : Mode j) :
    walshBlockGram B x y =
      if x.1=y.1 then 4*prefixTransform B (fun i => x.2 i+y.2 i) else 0 := by
  unfold walshBlockGram
  have h (b : ℕ) :
      (∑ s : Fin 4, walshEntry x (s,blockDigits b j) * walshEntry y (s,blockDigits b j)) =
        (∑ s : Fin 4, (lowCharacter x.1 s : ℝ)*(lowCharacter y.1 s : ℝ)) *
          character (blockDigits b j) (fun i => x.2 i+y.2 i) := by
    rw [Finset.sum_mul, character_add]
    apply Finset.sum_congr rfl
    intro s hs
    unfold walshEntry
    ring
  simp_rw [h, lowCharacter_orthogonal_real]
  split <;> simp [prefixTransform, blockDigits, Finset.mul_sum]

end ButterflyWalsh
