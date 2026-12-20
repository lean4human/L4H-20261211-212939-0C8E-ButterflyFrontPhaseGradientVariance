import CrossMomentProduct

open MeasureTheory Finset
open scoped BigOperators
namespace ButterflyWalsh
variable {K : ℕ}

/-- The two exact forms of the same-row fourth moment coincide. -/
theorem rowMoment_eq (K t : ℕ) (ht : t < K) :
    (1/4:ℝ)^t * (1/8) * (3/8)^(K-1-t) = rowMoment K t := by
  unfold rowMoment
  have he : K = t+1+(K-1-t) := by omega
  conv_rhs => rw [he, pow_add, pow_add]
  rw [show (3/8:ℝ) = (4:ℝ)⁻¹*(3/2) by norm_num, mul_pow]
  norm_num [one_div]
  ring

theorem same_row_moment (i a b : ButterflyMode K) (t : Fin K)
    (hdef : a t ≠ b t) (htop : ∀ k : Fin K, t.val < k.val → a k=b k) :
    (∫ angles, Complex.normSq (butterflyCircuit angles i a) *
      Complex.normSq (butterflyCircuit angles i b) ∂butterflyInitialization K) =
      rowMoment K t.val := by
  rw [same_row_joint i a b t hdef htop, rowMoment_eq K t.val t.isLt]

theorem cross_row_bound (i a j b : ButterflyMode K) (t r : Fin K)
    (hdef : a t ≠ b t) (htop : ∀ k : Fin K, t.val < k.val → a k=b k)
    (hrow : i r ≠ j r) (hbot : ∀ k : Fin K, k.val < r.val → i k=j k) :
    (∫ angles, Complex.normSq (butterflyCircuit angles i a) *
      Complex.normSq (butterflyCircuit angles j b) ∂butterflyInitialization K) ≤
      3 * rowMoment K t.val := by
  rw [cross_row_joint i a j b t r hdef htop hrow hbot]
  exact crossRowMoment_le K t.val r.val r.isLt

end ButterflyWalsh
