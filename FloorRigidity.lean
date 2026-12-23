module

public import FloorRigidity.Certificate
public import FloorRigidity.Reduction
public import FloorRigidity.ThreeStage
public import FloorRigidity.Separation
public import FloorRigidity.LocalSize
public import FloorRigidity.FixedBridge
public import FloorRigidity.RelationsEstimate
public import FloorRigidity.Independent
public import FloorRigidity.GeneralEvaluation
public import FloorRigidity.MixedGrowth

@[expose] public section

namespace FloorRigidity

open Filter

/-- Mixed nonvanishing for moving coefficients, with a uniform degree bound. -/
theorem Base.fixedNonvanishing (A : Base) {r : ℕ} (d : Fin r → ℕ) :
    FixedNonvanishing A d :=
  ScaleBoxes.fixedNonvanishing A.scaleBoxes d

theorem Base.form_nonvanishing (A : Base) {J : ℕ} [Weights J] (p : Form J) (hp : p ≠ 0) :
    ∀ᶠ m in atTop, evalZ (original J (A.X m)) p ≠ 0 :=
  (A.fixedNonvanishing (floorWeights J)).form p hp

theorem transfers_of_weights {A : Base} {J t : ℕ} [Weights J]
    (hw : RelationWeightEstimate A J) (hi : IndependentExclusion A J)
    (F : Fin t → Form J) : Transfers A F :=
  transfers_of_inputs (coefficientReduction_of_weightEstimate A.form_nonvanishing hw) hi F

/-- Three stages, assuming the two independent Diophantine inputs at J = 2. -/
theorem three_stage_of_inputs {A : Base} (hr : CoefficientReduction A 2 3)
    (hi : IndependentExclusion A 2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ c d : ℤ, A.P m ∣ U A m - d * Q A m - c →
      (A.P m : ℝ) ^ (1 - ε) < ((max 1 |c| * max 1 |d| : ℤ) : ℝ) :=
  three_stage (transfers_of_inputs hr hi threeForms) he

/-- Theorem 1.1 for every fixed family of distinct positive weights starting at 1. -/
theorem Base.transfer (A : Base) {J t : ℕ} [Weights J] (F : Fin t → Form J) : Transfers A F :=
  transfers_of_inputs (A.coefficientReduction J t) (independentExclusion A J) F

/-- Corollary 1.3 with no transfer or valuation hypothesis. -/
theorem Base.three_stage (A : Base) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ c d : ℤ, A.P m ∣ U A m - d * Q A m - c →
      (A.P m : ℝ) ^ (1 - ε) < ((max 1 |c| * max 1 |d| : ℤ) : ℝ) :=
  FloorRigidity.three_stage (A.transfer threeForms) he

/-- Transfer with the exponents and the admissibility conditions explicit.
The same threshold works for every allowed vector of integer multipliers. -/
theorem transfer (A : Base) {J t : ℕ} (w : Fin (J + 1) → ℕ)
    (hw : w 0 = 1) (hp : ∀ j, 0 < w j) (hi : Function.Injective w)
    (F : Fin t → Form J) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ u : Fin t → ℤ, Small A ε m u →
      let x := A.X m
      let y := fun j ↦ (⌊x ^ w j⌋ : ℚ)
      LocalMultiple A.b (A.P m) (weighted F u (point x y)) ↔
        weighted F u (shifted w x (A.P m) y) = 0 := by
  let _ : Weights J := ⟨w, hw, hp, hi⟩
  exact A.transfer F ε he

end FloorRigidity
