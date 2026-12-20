import DisjointWeighted

open scoped BigOperators
open Finset

namespace ButterflyWalsh

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem wedge_total (Z : ι → ι → ℂ) (M : ι → ℝ)
    (hr : ∀ a, ∑ b, Complex.normSq (Z a b) = M a)
    (hsym : ∀ a b, Complex.normSq (Z a b) = Complex.normSq (Z b a))
    (hdiag : ∀ a, Z a a=0) (hM : ∑ a, M a=2) :
    wedgeMassTotal Z = 1 := by
  let f : ι → ι → ℝ := fun a b => if a < b then Complex.normSq (Z a b) else 0
  have hpair (a b : ι) : Complex.normSq (Z a b) = f a b + f b a := by
    rcases lt_trichotomy a b with hab|hab|hab
    · simp [f, hab, not_lt_of_ge hab.le]
    · subst b
      simp [f,hdiag]
    · simp [f, hab, not_lt_of_ge hab.le, hsym a b]
  have hh : (∑ a, ∑ b, Complex.normSq (Z a b)) = 2 := by simp_rw [hr,hM]
  simp_rw [hpair, Finset.sum_add_distrib] at hh
  rw [Finset.sum_comm (f := fun a b => f b a)] at hh
  change wedgeMassTotal Z + wedgeMassTotal Z = 2 at hh
  linarith

end ButterflyWalsh
