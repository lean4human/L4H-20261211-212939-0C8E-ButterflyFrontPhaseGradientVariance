import ComponentBounds
import RouteEndpoint

open Finset
open scoped BigOperators
open ButterflyVariance

namespace ButterflyWalsh

variable {e r : ℕ}

def selectedHigh (hr : r≤e) (u : Bits (e-r)) : Bits (e+2) :=
  Fin.snoc (lowerSupport hr u) 0

theorem selectedHigh_low (hr : r≤e) (u : Bits (e-r))
    (s : Fin (e+2)) (hs : s.val<r) : selectedHigh hr u s=0 := by
  have he : s≠Fin.last (e+1) := by
    intro h
    rw [h] at hs
    simp at hs
    omega
  obtain ⟨t,rfl⟩ := Fin.eq_castSucc_of_ne_last he
  rw [selectedHigh,Fin.snoc_castSucc]
  exact lowerSupport_low hr u t hs

theorem selectedHigh_injective (hr : r≤e) : Function.Injective (selectedHigh hr) := by
  intro u v h
  apply lowerSupport_injective hr
  funext s
  have eq := congrFun h s.castSucc
  simpa only [selectedHigh,Fin.snoc_castSucc] using eq

noncomputable def selectedMode (hr : r≤e) (p : ButterflyMode (2+(e+2)))
    (u : Bits (e-r)) : ButterflyMode (2+(e+2)) :=
  bitTranslate p (joinMode (0,selectedHigh hr u))

theorem selectedMode_injective (hr : r≤e) (p : ButterflyMode (2+(e+2))) :
    Function.Injective (selectedMode hr p) := by
  intro u v h
  apply selectedHigh_injective hr
  exact congrArg Prod.snd (joinMode_injective ((bitTranslate p).injective h))

theorem selectedMode_relative (hr : r≤e) (p : ButterflyMode (2+(e+2))) (u : Bits (e-r)) :
    relativeMode p (selectedMode hr p u) = (0,selectedHigh hr u) := by
  unfold relativeMode selectedMode
  have h := (bitTranslate p).left_inv (joinMode (0,selectedHigh hr u))
  change bitTranslate p (bitTranslate p (joinMode (0,selectedHigh hr u))) = _ at h
  rw [h,split_joinMode]

theorem selectedMode_top (hr : r≤e) (p : ButterflyMode (2+(e+2))) (u : Bits (e-r)) :
    topBit (selectedMode hr p u) = topBit p := by
  unfold topBit selectedMode
  change joinMode (0,selectedHigh hr u) (Fin.last (2+e+1)) + p (Fin.last (2+e+1)) =
    p (Fin.last (2+e+1))
  have h : (Fin.last (2+e+1) : Fin (2+(e+2))) = Fin.natAdd 2 (Fin.last (e+1)) := by
    apply Fin.ext
    simp; omega
  rw [h]
  change Fin.append (lowDigits 0) (selectedHigh hr u) (Fin.natAdd 2 (Fin.last (e+1))) + _ = _
  rw [Fin.append_right,selectedHigh,Fin.snoc_last,zero_add]

theorem selectedMode_secondLast (hr : r≤e) (p : ButterflyMode (2+(e+2))) (u : Bits (e-r)) :
    p (Fin.last (2+e)).castSucc ≠ selectedMode hr p u (Fin.last (2+e)).castSucc := by
  let t : Fin (2+(e+2)) := (Fin.last (2+e)).castSucc
  have h : t = Fin.natAdd 2 (Fin.last e).castSucc := by
    apply Fin.ext
    simp [t]
  have hbit : joinMode (0,selectedHigh hr u) t = 1 := by
    rw [h]
    change Fin.append (lowDigits 0) (selectedHigh hr u) (Fin.natAdd 2 (Fin.last e).castSucc) = 1
    rw [Fin.append_right,selectedHigh,Fin.snoc_castSucc,lowerSupport_last]
  change p t ≠ joinMode (0,selectedHigh hr u) t + p t
  rw [hbit]
  generalize p t = x
  fin_cases x <;> decide

theorem selectedMode_ne (hr : r≤e) (p : ButterflyMode (2+(e+2))) (u : Bits (e-r)) :
    selectedMode hr p u≠p := by
  intro h
  exact selectedMode_secondLast hr p u (congrFun h.symm _)

end ButterflyWalsh
