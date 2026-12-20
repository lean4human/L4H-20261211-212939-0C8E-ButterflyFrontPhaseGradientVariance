import RouteEndpoint

open MeasureTheory ProbabilityTheory Function Finset
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def fillCoordinates (s : Finset ι) (a : s → ℝ) : ι → ℝ :=
  fun i => if h : i∈s then a ⟨i,h⟩ else 0

omit [Fintype ι] in
lemma fillCoordinates_continuous (s : Finset ι) : Continuous (fillCoordinates s) := by
  apply continuous_pi
  intro i
  unfold fillCoordinates
  split
  · exact continuous_apply _
  · exact continuous_const

/-- Functions depending on disjoint finite sets of independent angle coordinates
have factorized integrals against their common product measure. -/
theorem integral_mul_of_coord_disjoint (s t : Finset ι) (h : Disjoint s t)
    (f g : (ι → ℝ) → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hs : ∀ x y, (∀ i ∈ s, x i=y i) → f x=f y)
    (ht : ∀ x y, (∀ i ∈ t, x i=y i) → g x=g y) :
    (∫ a, f a*g a ∂angleProduct ι) =
      (∫ a, f a ∂angleProduct ι)*(∫ a, g a ∂angleProduct ι) := by
  have hi : iIndepFun (fun i (a : ι → ℝ) => a i) (angleProduct ι) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hj := hi.indepFun_finset s t h (fun i => measurable_pi_apply i)
  have hk := hj.comp (φ := f ∘ fillCoordinates s) (ψ := g ∘ fillCoordinates t)
    (hf.comp (fillCoordinates_continuous s)).measurable
    (hg.comp (fillCoordinates_continuous t)).measurable
  have he (a : ι → ℝ) : f (fillCoordinates s (fun i : s => a i)) = f a := by
    apply hs
    intro i hi
    simp [fillCoordinates,hi]
  have he' (a : ι → ℝ) : g (fillCoordinates t (fun i : t => a i)) = g a := by
    apply ht
    intro i hi
    simp [fillCoordinates,hi]
  have hf' : (f ∘ fillCoordinates s) ∘ (fun a (i : s) => a i) = f :=
    funext he
  have hg' : (g ∘ fillCoordinates t) ∘ (fun a (i : t) => a i) = g :=
    funext he'
  rw [hf',hg'] at hk
  exact hk.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable

end ButterflyVariance
