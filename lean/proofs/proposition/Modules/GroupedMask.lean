import FrozenVarianceIntegral

open MeasureTheory Matrix Finset Function
open scoped BigOperators
noncomputable section
namespace ButterflyVariance
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def disjointMask (p d a b : ι) : Prop :=
  d≠p ∧ a≠p ∧ b≠p ∧ d≠a ∧ d≠b ∧ a<b

instance (p d a b : ι) : Decidable (disjointMask p d a b) := by
  unfold disjointMask
  infer_instance

def disjointSquare (p : ι) (F : ι × ι → ι × ι → ℂ) : ℝ :=
  ∑ d, ∑ a, ∑ b, if disjointMask p d a b then Complex.normSq (F (p,d) (a,b)) else 0

def sharedSquare (p : ι) (F : ι × ι → ι × ι → ℂ) : ℝ :=
  ∑ a, if a≠p then Complex.normSq (sharedCoeff p F a) else 0

lemma groupedSquare_eq_mask (p : ι) (z : ι × ι → ℂ) (r : ι × ι → ι × ι → ℂ) :
    groupedSquare p z r =
      2*(disjointSquare p (wedgeTerm z r) + sharedSquare p (wedgeTerm z r)) := by
  unfold groupedSquare
  rw [Fintype.sum_sum_type]
  congr 1
  congr 1
  · change (∑ v : DisjointTriple p, Complex.normSq (wedgeTerm z r
      (p,v.1.1) (v.1.2.1,v.1.2.2))) = _
    unfold DisjointTriple disjointSquare
    rw [subtype_sum_indicator _ (fun v : ι × ι × ι =>
      Complex.normSq (wedgeTerm z r (p,v.1) (v.2.1,v.2.2))),Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rfl
  · change (∑ v : SharedIndex p, Complex.normSq (sharedCoeff p (wedgeTerm z r) v.1)) = _
    unfold SharedIndex sharedSquare
    exact subtype_sum_indicator (fun a : ι => a≠p) (fun a => Complex.normSq (sharedCoeff p (wedgeTerm z r) a))

end ButterflyVariance
