module

public import FloorRigidity.Certificate
public import FloorRigidity.Reduction
public import FloorRigidity.ThreeStage
public import FloorRigidity.Separation
public import FloorRigidity.LocalSize
public import FloorRigidity.FixedBridge
public import FloorRigidity.RelationsWeights

@[expose] public section

namespace FloorRigidity

open Filter

/-- Mixed nonvanishing for moving coefficients, with a uniform degree bound. -/
theorem Base.fixedNonvanishing (A : Base) {r : ℕ} (d : Fin r → ℕ) :
    FixedNonvanishing A d :=
  ScaleBoxes.fixedNonvanishing A.scaleBoxes d

theorem Base.form_nonvanishing (A : Base) {J : ℕ} (p : Form J) (hp : p ≠ 0) :
    ∀ᶠ m in atTop, evalZ (original J (A.X m)) p ≠ 0 :=
  (A.fixedNonvanishing (fun j : Fin (J + 1) ↦ 3 ^ j.val)).form p hp

theorem transfers_of_weights {A : Base} {J t : ℕ}
    (hw : RelationWeightEstimate A J) (hi : IndependentExclusion A J)
    (F : Fin t → Form J) : Transfers A F :=
  transfers_of_inputs (coefficientReduction_of_weightEstimate A.form_nonvanishing hw) hi F

/-- Three stages, assuming the two independent Diophantine inputs at J = 2. -/
theorem three_stage_of_inputs {A : Base} (hr : CoefficientReduction A 2 3)
    (hi : IndependentExclusion A 2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ c d : ℤ, A.P m ∣ U A m - d * Q A m - c →
      (A.P m : ℝ) ^ (1 - ε) < ((max 1 |c| * max 1 |d| : ℤ) : ℝ) :=
  three_stage (transfers_of_inputs hr hi threeForms) he

end FloorRigidity
