import CompoundMatrix
import Target

open Matrix Function
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

variable {n m : ℕ}

abbrev IncreasingOccupation (n m : ℕ) := {s : Fin m → Fin n // StrictMono s}

def occupationEquiv (n m : ℕ) :
    IncreasingOccupation n m ≃ OrderedSubset (Fin n) m :=
  (Equiv.ofBijective (fun o : IncreasingOccupation n m => OrderEmbedding.ofStrictMono o.1 o.2)
    ⟨fun _a _b h => Subtype.ext (congrArg DFunLike.coe h), fun e => ⟨⟨e,e.strictMono⟩,rfl⟩⟩).trans
    Set.powersetCard.ofFinEmbEquiv

lemma orderedList_occupation (s : IncreasingOccupation n m) :
    orderedList (occupationEquiv n m s) = s.1 := by
  unfold orderedList occupationEquiv
  simp
  rfl

lemma occupationEquiv_mem (s : IncreasingOccupation n m) (i : Fin n) :
    i ∈ occupationEquiv n m s ↔ i ∈ Set.range s.1 := by
  unfold occupationEquiv
  simp
  rfl

def colMinor (A : Matrix (Fin n) (Fin m) ℂ) (s : OrderedSubset (Fin n) m) : ℂ :=
  (A.submatrix (orderedList s) id).det

lemma weighted_gram_det (A B : Matrix (Fin n) (Fin m) ℂ) (w : Fin n → ℂ) :
    ((Aᴴ * Matrix.diagonal w) * B).det =
      ∑ s : OrderedSubset (Fin n) m, star (colMinor A s) *
        (∏ i, w (orderedList s i)) * colMinor B s := by
  classical
  let t : OrderedSubset (Fin m) m := ⟨Finset.univ, by simp⟩
  have ht : orderedList t = id := by
    have h : t = occupationEquiv m m ⟨id, strictMono_id⟩ := by
      apply Subtype.ext
      ext x
      change x ∈ t ↔ x ∈ occupationEquiv m m ⟨id, strictMono_id⟩
      rw [occupationEquiv_mem]
      simp [t]
    rw [h, orderedList_occupation]
  have he : compound m ((Aᴴ * Matrix.diagonal w) * B) =
      ((compound m A)ᴴ * Matrix.diagonal
       (fun s : OrderedSubset (Fin n) m => ∏ i, w (orderedList s i))) * compound m B := by
    rw [compound_mul, compound_mul m Aᴴ, compound_conjTranspose, compound_diagonal]
  have h := congrArg (fun U : Matrix (OrderedSubset (Fin m) m)
    (OrderedSubset (Fin m) m) ℂ => U t t) he
  have hdiag : ((compound m A)ᴴ * Matrix.diagonal
      (fun s : OrderedSubset (Fin n) m => ∏ i, w (orderedList s i))) t =
      fun s => star (compound m A s t) * (∏ i, w (orderedList s i)) := by
    funext s
    exact Matrix.mul_diagonal _ _ _ _
  rw [Matrix.mul_apply, hdiag] at h
  have hleft (M : Matrix (Fin m) (Fin m) ℂ) : compound m M t t = M.det := by
    unfold compound
    rw [ht, Matrix.submatrix_id_id]
  have hcol (M : Matrix (Fin n) (Fin m) ℂ) (s : OrderedSubset (Fin n) m) :
      compound m M s t = colMinor M s := by
    unfold compound colMinor
    rw [ht]
  rw [hleft] at h
  simp only [hcol] at h
  exact h

def weight (i : Fin n) (e : Bool) (x : Fin n) : ℂ :=
  if e ∧ x=i then 2 else 1

lemma prod_weight (s : OrderedSubset (Fin n) m) (i : Fin n) (e : Bool) :
    (∏ r, weight i e (orderedList s r)) = if e ∧ i ∈ s.val then 2 else 1 := by
  classical
  cases e
  · simp [weight]
  · by_cases hi : i ∈ s
    · change i ∈ s.val at hi
      obtain ⟨r,hr⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr hi
      have h r' : orderedList s r' = i ↔ r'=r := by
        rw [← hr]
        exact (Set.powersetCard.ofFinEmbEquiv.symm s).injective.eq_iff
      simp [weight, h, hi, Finset.prod_ite_eq']
    · change i ∉ s.val at hi
      have h r : orderedList s r ≠ i := fun hr =>
        hi ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mp ⟨r,hr⟩)
      simp [weight, h, hi]

def doubleWeight (i j : Fin n) (e f : Bool) (x : Fin n) : ℂ :=
  weight i e x * weight j f x

lemma doubleWeight_inclusion_exclusion (A B : Matrix (Fin n) (Fin m) ℂ)
    (i j : Fin n) :
    let g := fun e f => ((Aᴴ * Matrix.diagonal (doubleWeight i j e f)) * B).det
    g true true - g true false - g false true + g false false =
       ∑ s : OrderedSubset (Fin n) m, if i ∈ s.val ∧ j ∈ s.val then
          star (colMinor A s) * colMinor B s else 0 := by
  classical
  dsimp only
  simp only [weighted_gram_det, doubleWeight, Finset.prod_mul_distrib, prod_weight,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hi : i ∈ s.val
  · by_cases hj : j ∈ s.val
    · simp [hi,hj]
      ring
    · simp [hi,hj]
  · by_cases hj : j ∈ s.val
    · simp [hi,hj]
    · simp [hi,hj]

end ButterflyVariance
