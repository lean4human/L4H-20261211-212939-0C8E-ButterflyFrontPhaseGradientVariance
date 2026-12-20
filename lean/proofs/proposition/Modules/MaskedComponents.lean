import ComponentBounds
import FrozenWedgeMass
import GroupedMask
import ActualRDM

open MeasureTheory Matrix Finset
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

variable {ι : Type*} [LinearOrder ι]

def threeMask (p d a b : ι) : Prop :=
  d≠p ∧ a≠p ∧ b≠p ∧ d≠a ∧ d≠b

instance (p d a b : ι) : Decidable (threeMask p d a b) := by
  unfold threeMask
  infer_instance

def maskedDisjoint (f : ι → ι → ι → ℂ) (p : ι) (a b d : ι) : ℂ :=
  if threeMask p d a b then f d a b else 0

def maskedShared (f : ι → ι → ι → ℂ) (p : ι) (a d : ι) : ℂ :=
  if a≠p ∧ d≠p then f d a d else 0

theorem maskedDisjoint_const (f : ι → ι → ι → ℂ) (p : ι) (c : ℝ) (hc : 0≤c)
    (hf : ∀ d a b, Complex.normSq (f d a b)≤c) :
    ∀ a b d, Complex.normSq (maskedDisjoint f p a b d)≤c := by
  intro a b d
  unfold maskedDisjoint
  split
  · exact hf _ _ _
  · simpa

theorem maskedShared_const (f : ι → ι → ι → ℂ) (p : ι) (c : ℝ) (hc : 0≤c)
    (hf : ∀ d a b, Complex.normSq (f d a b)≤c) :
    ∀ a d, Complex.normSq (maskedShared f p a d)≤c := by
  intro a d
  unfold maskedShared
  split
  · exact hf _ _ _
  · simpa

theorem maskedDisjoint_first (f : ι → ι → ι → ℂ) (p : ι) (w : ι → ℝ)
    (c : ℝ) (hc : 0≤c) (hw : ∀ a, 0≤w a)
    (hf : ∀ d a b, a≠p → Complex.normSq (f d a b)≤c*w a) :
    ∀ a b d, Complex.normSq (maskedDisjoint f p a b d)≤c*w a := by
  intro a b d
  unfold maskedDisjoint
  split
  · rename_i h
    exact hf _ _ _ h.2.1
  · simpa using mul_nonneg hc (hw a)

theorem maskedDisjoint_second (f : ι → ι → ι → ℂ) (p : ι) (w : ι → ℝ)
    (c : ℝ) (hc : 0≤c) (hw : ∀ a, 0≤w a)
    (hf : ∀ d a b, b≠p → Complex.normSq (f d a b)≤c*w b) :
    ∀ a b d, Complex.normSq (maskedDisjoint f p a b d)≤c*w b := by
  intro a b d
  unfold maskedDisjoint
  split
  · rename_i h
    exact hf _ _ _ h.2.2.1
  · simpa using mul_nonneg hc (hw b)

theorem maskedShared_first (f : ι → ι → ι → ℂ) (p : ι) (w : ι → ℝ)
    (c : ℝ) (hc : 0≤c) (hw : ∀ a, 0≤w a)
    (hf : ∀ d a b, a≠p → Complex.normSq (f d a b)≤c*w a) :
    ∀ a d, Complex.normSq (maskedShared f p a d)≤c*w a := by
  intro a d
  unfold maskedShared
  split
  · rename_i h
    exact hf _ _ _ h.1
  · simpa using mul_nonneg hc (hw a)

theorem maskedShared_second (f : ι → ι → ι → ℂ) (p : ι) (w : ι → ℝ)
    (c : ℝ) (hc : 0≤c) (hw : ∀ a, 0≤w a)
    (hf : ∀ d a b, b≠p → Complex.normSq (f d a b)≤c*w b) :
    ∀ a d, Complex.normSq (maskedShared f p a d)≤c*w d := by
  intro a d
  unfold maskedShared
  split
  · rename_i h
    exact hf _ _ _ h.2
  · simpa using mul_nonneg hc (hw d)

end ButterflyWalsh
