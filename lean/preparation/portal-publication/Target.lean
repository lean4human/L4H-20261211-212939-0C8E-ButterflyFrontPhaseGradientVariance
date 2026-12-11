import Mathlib

open Matrix MeasureTheory Set
open scoped BigOperators

abbrev ButterflyMode (levels : ℕ) := Fin levels → Fin 2

abbrev ButterflyPairLabel {levels : ℕ} (level : Fin levels) :=
  {bit : Fin levels // bit ≠ level} → Fin 2

abbrev ButterflyAngleIndex (levels : ℕ) :=
  (Σ level : Fin levels, ButterflyPairLabel level) ⊕ (Fin levels × ButterflyMode levels)

abbrev ButterflyAngles (levels : ℕ) := ButterflyAngleIndex levels → ℝ

/-- Bit zero is the first stride. Each pair uses its own angle. -/
noncomputable def butterflyRotation {levels : ℕ}
    (angles : ButterflyAngles levels) (level : Fin levels) :
    Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ := by
  classical
  exact fun row col =>
    if ∀ bit : Fin levels, bit ≠ level → row bit = col bit then
      let angle := angles (Sum.inl ⟨level, fun bit => col bit.1⟩)
      if row level = col level then (Real.cos angle : ℂ)
      else if row level = 0 then -(Real.sin angle : ℂ) else (Real.sin angle : ℂ)
    else 0

/-- The one-particle phase matrix with the common vacuum scalar removed. -/
noncomputable def butterflyDiagonal {levels : ℕ} (phase : ButterflyMode levels → ℝ) :
    Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ :=
  Matrix.diagonal fun mode => (Circle.exp (-phase mode) : ℂ)

noncomputable def butterflyCircuit {levels : ℕ} (angles : ButterflyAngles levels) :
    Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ :=
  ((List.finRange levels).reverse.map fun level =>
    butterflyRotation angles level * butterflyDiagonal (fun mode => angles (Sum.inr (level, mode)))).prod

noncomputable def butterflyInitialization (levels : ℕ) : Measure (ButterflyAngles levels) :=
  Measure.pi fun _ => ProbabilityTheory.cond volume (Ico 0 (2 * Real.pi))

noncomputable def butterflyHadamard (levels : ℕ) :
    Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ :=
  fun row col =>
    (-1 : ℂ) ^ (∑ bit : Fin levels, (row bit).val * (col bit).val) /
      (Real.sqrt ((2 : ℝ) ^ levels) : ℂ)

/-- Each choice uses either the first or the last two modes of its four-mode block. -/
def butterflyBlockMode {levels blocks : ℕ} (fit : 4 * blocks ≤ 2 ^ levels)
    (choices : Fin blocks → Fin 2) (slot : Fin (2 * blocks)) : Fin (2 ^ levels) := by
  have slotLt : slot.val < 2 * blocks := slot.isLt
  have blockLt : slot.val / 2 < blocks := by omega
  let choice := choices ⟨slot.val / 2, blockLt⟩
  have choiceLt : choice.val < 2 := choice.isLt
  exact ⟨4 * (slot.val / 2) + 2 * choice.val + slot.val % 2, by omega⟩

abbrev ButterflyOccupation (levels blocks : ℕ) :=
  {modes : Fin (2 * blocks) → Fin (2 ^ levels) // StrictMono modes}

/-- The amplitude in the ordered exterior-power basis from the block product. -/
noncomputable def butterflyAmplitude {levels blocks : ℕ} (fit : 4 * blocks ≤ 2 ^ levels)
    (evolved : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (occupation : ButterflyOccupation levels blocks) : ℂ :=
  (∑ choices : Fin blocks → Fin 2,
    let inputMode : Fin (2 * blocks) → ButterflyMode levels := fun col =>
      finFunctionFinEquiv.symm (butterflyBlockMode fit choices col)
    let outputMode : Fin (2 * blocks) → ButterflyMode levels := fun row =>
      finFunctionFinEquiv.symm (occupation.1 row)
    Matrix.det (fun row col => evolved (outputMode row) (inputMode col))) /
    (Real.sqrt ((2 : ℝ) ^ blocks) : ℂ)

noncomputable def butterflyLoss {levels blocks : ℕ} (fit : 4 * blocks ≤ 2 ^ levels)
    (evolved : Matrix (ButterflyMode levels) (ButterflyMode levels) ℂ)
    (i j : ButterflyMode levels) : ℝ := by
  classical
  exact ∑ occupation : ButterflyOccupation levels blocks,
    if finFunctionFinEquiv i ∈ Set.range occupation.1 ∧
        finFunctionFinEquiv j ∈ Set.range occupation.1 then
      Complex.normSq (butterflyAmplitude fit evolved occupation)
    else 0

/-- Shifting the first trainable phase is equivalent to shifting the corresponding
    data phase by the same amount, since their diagonal matrices are adjacent. -/
noncomputable def butterflyFrontGradient {levels blocks : ℕ} (fit : 4 * blocks ≤ 2 ^ levels)
    (angles : ButterflyAngles levels) (dataPhase : ButterflyMode levels → ℝ)
    (i j phaseMode : ButterflyMode levels) : ℝ :=
  deriv (fun shift : ℝ =>
    let shiftedPhase := fun mode => dataPhase mode + (if mode = phaseMode then shift else 0)
    let evolved := butterflyCircuit angles * butterflyDiagonal shiftedPhase * butterflyHadamard levels
    butterflyLoss fit evolved i j) 0

noncomputable def butterflyFrontVariance {levels blocks : ℕ} (fit : 4 * blocks ≤ 2 ^ levels)
    (dataPhase : ButterflyMode levels → ℝ) (i j phaseMode : ButterflyMode levels) : ℝ :=
  let gradient := fun angles => butterflyFrontGradient fit angles dataPhase i j phaseMode
  let mean := ∫ angles, gradient angles ∂(butterflyInitialization levels)
  ∫ angles, (gradient angles - mean) ^ 2 ∂(butterflyInitialization levels)

def wishpool_target_prop : Prop :=
  ∃ (gamma lower upper : ℝ) (threshold : ℕ), 0 < gamma ∧ gamma ≤ 1 / 4 ∧
    0 < lower ∧ 0 < upper ∧
    ∀ (levels : ℕ), threshold ≤ 2 ^ levels →
      ∀ (blocks : ℕ) (fit : 4 * blocks ≤ 2 ^ levels), 0 < blocks →
        2 * (blocks : ℝ) ≤ gamma * 2 ^ levels →
        ∀ (dataPhase : ButterflyMode levels → ℝ) (i j phaseMode : ButterflyMode levels),
          i ≠ j →
          let scale : ℝ := (2 * (blocks : ℝ)) ^ 3 / (2 : ℝ) ^ (5 * levels)
          lower * scale ≤ butterflyFrontVariance fit dataPhase i j phaseMode ∧
          butterflyFrontVariance fit dataPhase i j phaseMode ≤ upper * scale
