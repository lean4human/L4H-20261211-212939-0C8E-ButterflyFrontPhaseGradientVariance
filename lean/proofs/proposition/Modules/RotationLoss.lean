import MinorRotation

open Matrix Function MeasureTheory
open scoped BigOperators
noncomputable section
namespace ButterflyVariance

lemma occupation_modes_injective {levels blocks : ℕ} (o : ButterflyOccupation levels blocks) :
    Function.Injective (fun s => finFunctionFinEquiv.symm (o.1 s)) :=
  finFunctionFinEquiv.symm.injective.comp o.2.injective

def minorReplacement {levels blocks : ℕ} (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (o : ButterflyOccupation levels blocks) (r : Fin (2*blocks)) (v : ButterflyMode levels) : ℂ :=
  (∑ choices : Fin blocks → Fin 2,
    let col := fun c => finFunctionFinEquiv.symm (butterflyBlockMode fit choices c)
    ((U.submatrix (fun s => finFunctionFinEquiv.symm (o.1 s)) col).updateRow r
      (fun c => U v (col c))).det) / (Real.sqrt ((2:ℝ)^blocks) : ℂ)

lemma rotationAmplitude_cases {levels blocks : ℕ} (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    {u v : ButterflyMode levels} (huv : u ≠ v) (o : ButterflyOccupation levels blocks) :
    (∀ θ, butterflyAmplitude fit (rotateRows U u v θ) o = butterflyAmplitude fit U o) ∨
      ∃ a b : ℂ, ∀ θ, butterflyAmplitude fit (rotateRows U u v θ) o =
        (Real.cos θ : ℂ)*a + (Real.sin θ : ℂ)*b := by
  classical
  let row := fun s : Fin (2*blocks) => finFunctionFinEquiv.symm (o.1 s)
  have hr : Function.Injective row := occupation_modes_injective o
  by_cases hu : u ∈ Set.range row
  · obtain ⟨r,hr'⟩ := hu
    by_cases hv : v ∈ Set.range row
    · obtain ⟨s,hs'⟩ := hv
      left
      intro θ
      unfold butterflyAmplitude
      congr 1
      apply Finset.sum_congr rfl
      intro choices _
      exact rotateMinor_both U huv row _ r s hr' hs' hr θ
    · right
      refine ⟨butterflyAmplitude fit U o, - minorReplacement fit U o r v, fun θ => ?_⟩
      unfold butterflyAmplitude minorReplacement
      have h (choices : Fin blocks → Fin 2) := rotateMinor_left U huv row
        (fun c => finFunctionFinEquiv.symm (butterflyBlockMode fit choices c)) r hr' hv hr θ
      dsimp only
      have hsum : (∑ choices : Fin blocks → Fin 2, Matrix.det (fun r c =>
          rotateRows U u v θ (row r) (finFunctionFinEquiv.symm (butterflyBlockMode fit choices c)))) =
          ∑ choices : Fin blocks → Fin 2, ((Real.cos θ : ℂ) *
            (U.submatrix row (fun c => finFunctionFinEquiv.symm (butterflyBlockMode fit choices c))).det -
            (Real.sin θ : ℂ) * ((U.submatrix row (fun c => finFunctionFinEquiv.symm (butterflyBlockMode fit choices c))).updateRow r
            (fun c => U v (finFunctionFinEquiv.symm (butterflyBlockMode fit choices c)))).det) := by
        apply Finset.sum_congr rfl
        intro choices _
        exact h choices
      rw [hsum]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      let a := ∑ choices : Fin blocks → Fin 2,
        (U.submatrix row (fun c => finFunctionFinEquiv.symm
          (butterflyBlockMode fit choices c))).det
      let b := ∑ choices : Fin blocks → Fin 2,
        ((U.submatrix row (fun c => finFunctionFinEquiv.symm
          (butterflyBlockMode fit choices c))).updateRow r
          (fun c => U v (finFunctionFinEquiv.symm (butterflyBlockMode fit choices c)))).det
      let q := (Real.sqrt ((2:ℝ)^blocks) : ℂ)
      change ((Real.cos θ : ℂ)*a - (Real.sin θ : ℂ)*b)/q =
        (Real.cos θ : ℂ)*(a/q) + (Real.sin θ : ℂ)*(-(b/q))
      ring
  · by_cases hv : v ∈ Set.range row
    · obtain ⟨s,hs'⟩ := hv
      right
      refine ⟨butterflyAmplitude fit U o, minorReplacement fit U o s u, fun θ => ?_⟩
      unfold butterflyAmplitude minorReplacement
      have h (choices : Fin blocks → Fin 2) := rotateMinor_right U huv row
        (fun c => finFunctionFinEquiv.symm (butterflyBlockMode fit choices c)) s hs' hu hr θ
      dsimp only
      have hsum : (∑ choices : Fin blocks → Fin 2, Matrix.det (fun r c =>
          rotateRows U u v θ (row r) (finFunctionFinEquiv.symm (butterflyBlockMode fit choices c)))) =
          ∑ choices : Fin blocks → Fin 2, ((Real.cos θ : ℂ) *
            (U.submatrix row (fun c => finFunctionFinEquiv.symm (butterflyBlockMode fit choices c))).det +
            (Real.sin θ : ℂ) * ((U.submatrix row (fun c => finFunctionFinEquiv.symm (butterflyBlockMode fit choices c))).updateRow s
            (fun c => U u (finFunctionFinEquiv.symm (butterflyBlockMode fit choices c)))).det) := by
        apply Finset.sum_congr rfl
        intro choices _
        exact h choices
      rw [hsum]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      let a := ∑ choices : Fin blocks → Fin 2,
        (U.submatrix row (fun c => finFunctionFinEquiv.symm
          (butterflyBlockMode fit choices c))).det
      let b := ∑ choices : Fin blocks → Fin 2,
        ((U.submatrix row (fun c => finFunctionFinEquiv.symm
          (butterflyBlockMode fit choices c))).updateRow s
          (fun c => U u (finFunctionFinEquiv.symm (butterflyBlockMode fit choices c)))).det
      let q := (Real.sqrt ((2:ℝ)^blocks) : ℂ)
      change ((Real.cos θ : ℂ)*a + (Real.sin θ : ℂ)*b)/q =
        (Real.cos θ : ℂ)*(a/q) + (Real.sin θ : ℂ)*(b/q)
      ring
    · left
      intro θ
      unfold butterflyAmplitude
      congr 1
      apply Finset.sum_congr rfl
      intro choices _
      change ((rotateRows U u v θ).submatrix row _).det = (U.submatrix row _).det
      rw [rotateMinor_neither U row _ hu hv θ]

/-- A trigonometric quadratic is exactly interpolated by its values at
0, π/2 and π/4. -/
lemma quadratic_samples (a b c θ : ℝ) :
    a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2 + c * Real.cos θ * Real.sin θ =
      (Real.cos θ ^ 2 - Real.cos θ * Real.sin θ) * a +
      (Real.sin θ ^ 2 - Real.cos θ * Real.sin θ) * b +
      (2 * Real.cos θ * Real.sin θ) * ((a+b+c)/2) := by ring

def sampleA (θ : ℝ) : ℝ := Real.cos θ ^ 2 - Real.cos θ * Real.sin θ
def sampleB (θ : ℝ) : ℝ := Real.sin θ ^ 2 - Real.cos θ * Real.sin θ
def sampleC (θ : ℝ) : ℝ := 2 * Real.cos θ * Real.sin θ

lemma sample_sum (θ : ℝ) : sampleA θ + sampleB θ + sampleC θ = 1 := by
  unfold sampleA sampleB sampleC
  linear_combination Real.cos_sq_add_sin_sq θ

lemma quadratic_at_samples (a b c θ : ℝ) :
    let f := fun z => a * Real.cos z ^ 2 + b * Real.sin z ^ 2 +
      c * Real.cos z * Real.sin z
    f θ = sampleA θ * f 0 + sampleB θ * f (Real.pi/2) + sampleC θ * f (Real.pi/4) := by
  dsimp only
  have h₁ : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = (1/2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_pi_div_four, Real.sin_pi_div_four, one_pow, zero_pow (by decide : 2 ≠ 0),
    mul_one, mul_zero, add_zero, zero_add]
  rw [show (Real.sqrt 2 / 2)^2 = (1/2:ℝ) by rw [pow_two]; exact h₁]
  have hh (x : ℝ) : x * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = x/2 := by
    rw [mul_assoc, h₁]
    ring
  rw [hh]
  unfold sampleA sampleB sampleC
  ring

lemma amplitude_square_samples {levels blocks : ℕ} (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    {u v : ButterflyMode levels} (huv : u ≠ v) (o : ButterflyOccupation levels blocks)
    (θ : ℝ) :
    let f := fun z => Complex.normSq (butterflyAmplitude fit (rotateRows U u v z) o)
    f θ = sampleA θ * f 0 + sampleB θ * f (Real.pi/2) + sampleC θ * f (Real.pi/4) := by
  dsimp only
  rcases rotationAmplitude_cases fit U huv o with h | ⟨a,b,h⟩
  · simp_rw [h, ← add_mul, sample_sum, one_mul]
  · simp_rw [h]
    have hquad (z : ℝ) : Complex.normSq ((Real.cos z : ℂ)*a + (Real.sin z : ℂ)*b) =
        Complex.normSq a * Real.cos z^2 + Complex.normSq b * Real.sin z^2 +
          (2*(a.re*b.re + a.im*b.im))*Real.cos z*Real.sin z := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
      ring
    simp_rw [hquad]
    exact quadratic_at_samples _ _ _ _

theorem loss_rotation_samples {levels blocks : ℕ} (fit : 4*blocks ≤ 2^levels)
    (U : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    {u v : ButterflyMode levels} (huv : u ≠ v) (i j : ButterflyMode levels)
    (θ : ℝ) :
    let f := fun z => butterflyLoss fit (rotateRows U u v z) i j
    f θ = sampleA θ * f 0 + sampleB θ * f (Real.pi/2) + sampleC θ * f (Real.pi/4) := by
  classical
  dsimp only
  unfold butterflyLoss
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro o _
  split
  · exact amplitude_square_samples fit U huv o θ
  · simp

end ButterflyVariance
