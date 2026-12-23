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
public import FloorRigidity.CommonDivisors
public import FloorRigidity.AlgebraicSeparation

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

namespace FloorCertificate

open Filter

/-- The transfer equivalence in the vocabulary of mathlib alone.
The equation involving k and n expresses membership in P ℤ[1/b]. -/
theorem transfer {J t : ℕ} (a b : ℕ) (hb : 1 < b) (ha : b < a) (hc : a.Coprime b)
    (w : Fin (J + 1) → ℕ) (hw : w 0 = 1) (hp : ∀ j, 0 < w j) (hi : Function.Injective w)
    (F : Fin t → MvPolynomial (Option (Fin (J + 1))) ℤ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ u : Fin t → ℤ,
      let x := ((a : ℚ) / b) ^ m
      let p := ⌊x⌋
      let y := fun j ↦ (⌊x ^ w j⌋ : ℚ)
      let z : Option (Fin (J + 1)) → ℚ := fun i ↦ i.elim x y
      let z' : Option (Fin (J + 1)) → ℚ := fun i ↦ i.elim (x - p)
        (fun j ↦ y j - x ^ w j + (x - p) ^ w j)
      let f := fun v ↦ ∑ i, (u i : ℚ) *
        MvPolynomial.eval₂Hom (Int.castRingHom ℚ) v (F i)
      ((∏ i, max 1 |u i| : ℤ) : ℝ) ≤ (p : ℝ) ^ (1 - ε) →
        ((∃ (k : ℕ) (n : ℤ), (b : ℚ) ^ k * f z = p * (n : ℚ)) ↔ f z' = 0) := by
  let A : FloorRigidity.Base := ⟨a, b, hb, ha, hc⟩
  filter_upwards [FloorRigidity.transfer A w hw hp hi F he] with m hm
  intro u x p y z z' f hu
  have hz : z = FloorRigidity.point x y := by funext i; cases i <;> rfl
  have hz' : z' = FloorRigidity.shifted w x p y := by funext i; cases i <;> rfl
  have hr : FloorRigidity.LocalMultiple b p (f z) ↔ f z' = 0 := by
    rw [hz, hz']
    exact hm u hu
  rw [← hr]
  constructor
  · rintro ⟨k, n, hn⟩
    have h : (b : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast A.b_pos.ne')
    refine ⟨n / (b : ℚ) ^ k, ⟨k, n, mul_div_cancel₀ _ h⟩, ?_⟩
    rw [← mul_div_assoc, eq_div_iff h, mul_comm, hn]
  · rintro ⟨q, ⟨k, n, hn⟩, hq⟩
    exact ⟨k, n, by rw [hq, ← hn]; ring⟩

/-- The ordinary integer congruence for three consecutive cubic stages. -/
theorem three_stage (a b : ℕ) (hb : 1 < b) (ha : b < a) (hc : a.Coprime b)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ c d : ℤ,
      let x := ((a : ℚ) / b) ^ m
      ⌊x⌋ ∣ ⌊x ^ 9⌋ - d * ⌊x ^ 3⌋ - c →
        (⌊x⌋ : ℝ) ^ (1 - ε) < ((max 1 |c| * max 1 |d| : ℤ) : ℝ) := by
  exact FloorRigidity.Base.three_stage ⟨a, b, hb, ha, hc⟩ he

end FloorCertificate
