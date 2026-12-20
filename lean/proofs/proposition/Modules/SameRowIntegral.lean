import GateOverlap
import RowMomentBounds

open MeasureTheory Finset
open scoped BigOperators

namespace ButterflyWalsh

variable {K : ℕ}

theorem same_row_joint (i a b : ButterflyMode K) (t : Fin K)
    (hdef : a t ≠ b t) (htop : ∀ k : Fin K, t.val < k.val → a k=b k) :
    (∫ angles, Complex.normSq (butterflyCircuit angles i a) *
      Complex.normSq (butterflyCircuit angles i b) ∂butterflyInitialization K) =
      (1/4 : ℝ)^t.val * (1/8) * (3/8)^(K-1-t.val) := by
  rw [joint_path_integral]
  simp_rw [moment_same_row i a b t hdef htop]
  let f : Fin K → ℝ := fun s => if s.val<t.val then 1/4 else if s=t then 1/8 else 3/8
  change (∏ s : Fin K, f s) = _
  have he (s : Fin K) : f s =
      (if s < t then (1/4:ℝ) else 1) * (if s = t then 1/8 else 1) *
      (if t < s then 3/8 else 1) := by
    rcases lt_trichotomy s t with hs|hs|hs
    · have hv : s.val<t.val := hs
      simp [f,hs,hs.ne,not_lt_of_ge hs.le]
    · subst s
      simp [f]
    · have hv : ¬ s.val<t.val := not_lt_of_ge hs.le
      simp [f,hs,hs.ne.symm,not_lt_of_ge hs.le]
  simp_rw [he, Finset.prod_mul_distrib, ← Finset.prod_filter]
  have eqLt : Finset.univ.filter (fun s : Fin K => s < t) = Finset.Iio t := by ext s; simp
  have eqGt : Finset.univ.filter (fun s : Fin K => t < s) = Finset.Ioi t := by ext s; simp
  have eqEq : Finset.univ.filter (fun s : Fin K => s = t) = {t} := by ext s; simp
  rw [eqLt,eqGt,eqEq]
  simp [Fin.card_Iio, Fin.card_Ioi, div_pow]

end ButterflyWalsh
