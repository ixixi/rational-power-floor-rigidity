module

public import FloorRigidity.Certificate
public import FloorRigidity.Reduction
public import FloorRigidity.ThreeStage
public import FloorRigidity.ScaleBasis

@[expose] public section

namespace FloorRigidity

open Filter

/-- Three stages, assuming the two independent Diophantine inputs at J = 2. -/
theorem three_stage_of_inputs {A : Base} (hr : CoefficientReduction A 2 3)
    (hi : IndependentExclusion A 2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ c d : ℤ, A.P m ∣ U A m - d * Q A m - c →
      (A.P m : ℝ) ^ (1 - ε) < ((max 1 |c| * max 1 |d| : ℤ) : ℝ) :=
  three_stage (transfers_of_inputs hr hi threeForms) he

end FloorRigidity
