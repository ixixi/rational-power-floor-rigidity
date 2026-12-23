module

public import FloorRigidity.Transfer

/-! Separate the two Diophantine inputs from the algebraic final step.
All polynomials in the hypotheses are fixed across an infinite set of indices. -/

@[expose] public section

namespace FloorRigidity

open Filter MvPolynomial

variable {J t s : ℕ} [Weights J]

abbrev ErrorForm (J : ℕ) := MvPolynomial (Fin (J + 1)) ℤ

/-- Substitute Y_j - X^wⱼ for the j-th variable. -/
noncomputable def expandErrors (g : ErrorForm J) : Form J :=
  evalZ (fun j ↦ (X (some j) : Form J) - X none ^ (floorWeights J j)) g

theorem errors_invariant (x : ℚ) (g : ErrorForm J) :
    evalZ (rounded J x) (expandErrors g) = evalZ (original J x) (expandErrors g) := by
  unfold expandErrors
  rw [map_evalZ, map_evalZ]
  simp only [map_sub, map_pow, evalZ_X]
  congr 2
  funext j
  exact delta_sub_pow _ _ _ _

theorem original_mem {b : ℕ} {x : ℚ} (hx : x ∈ away b) (f : Form J) :
    evalZ (original J x) f ∈ away b := by
  let v : Option (Fin (J + 1)) → away b :=
    point ⟨x, hx⟩ (fun j ↦ (floors x j : away b))
  have he : (fun i ↦ (away b).subtype (v i)) = original J x := by
    funext i
    cases i <;> simp [v, point, original]
  rw [← he, ← map_evalZ]
  exact (evalZ v f).property

theorem LocalMultiple.mul {b : ℕ} {P : ℤ} {z w : ℚ} (h : LocalMultiple b P z)
    (hw : w ∈ away b) : LocalMultiple b P (w * z) := by
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨w * q, (away b).mul_mem hw hq, by ring⟩

omit [Weights J] in
/-- A matrix identity at one point. The coefficients need not be independent. -/
theorem recombine (F : Fin t → Form J) (M : Fin t → Fin s → Form J)
    (u : Fin t → ℤ) (v : Fin s → ℤ) (z : Option (Fin (J + 1)) → ℚ) (H : ℚ)
    (h : ∀ j, H * u j = ∑ i, (v i : ℚ) * evalZ z (M j i)) :
    H * weighted F u z = weighted (fun i ↦ ∑ j, M j i * F j) v z := by
  simp only [weighted, Finset.mul_sum, ← mul_assoc, h, Finset.sum_mul, map_sum, map_mul]
  rw [Finset.sum_comm]

/-- Independence along the sequence, stable on every infinite subsequence.
No assertion of independence at a single rational point is made. -/
def IndependentOn (A : Base) (J : ℕ) [Weights J] (S : Set ℕ) (v : ℕ → Fin s → ℤ) : Prop :=
  ∀ G : Fin s → Form J, G ≠ 0 →
    {m ∈ S | weighted G (v m) (original J (A.X m)) = 0}.Finite

/-- First input. On a further infinite set, the moving vector can be expressed
in an independent family with a common denominator and numerators in the errors. -/
def CoefficientReduction (A : Base) (J t : ℕ) [Weights J] : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (S : Set ℕ), S.Infinite → ∀ u : ℕ → Fin t → ℤ,
    (∀ m ∈ S, Small A ε m (u m)) →
    ∃ (T : Set ℕ) (s : ℕ) (v : ℕ → Fin s → ℤ)
      (H : ErrorForm J) (M : Fin t → Fin s → ErrorForm J),
      T ⊆ S ∧ T.Infinite ∧ IndependentOn A J T v ∧ (∀ m ∈ T, Small A ε m (v m)) ∧
      ∀ m ∈ T, let z := original J (A.X m)
               evalZ z (expandErrors H) ≠ 0 ∧
               ∀ j, evalZ z (expandErrors H) * u m j =
                 ∑ i, (v m i : ℚ) * evalZ z (expandErrors (M j i))

/-- Second input. With independent moving coefficients a fixed polynomial
congruence on the infinite set must be termwise divisible by the variable Y₀. -/
def IndependentExclusion (A : Base) (J : ℕ) [Weights J] : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (T : Set ℕ), T.Infinite → ∀ (s : ℕ) (v : ℕ → Fin s → ℤ),
    IndependentOn A J T v → (∀ m ∈ T, Small A ε m (v m)) → ∀ G : Fin s → Form J,
    (∀ m ∈ T, LocalMultiple A.b (A.P m) (weighted G (v m) (original J (A.X m)))) →
    ∀ i, X (some 0) ∣ G i

/-- The two inputs imply the uniform theorem. The common denominator is
cancelled only in ℚ after evaluating the resulting polynomial identities. -/
theorem transfers_of_inputs {A : Base} (hred : CoefficientReduction A J t)
    (hex : IndependentExclusion A J) (F : Fin t → Form J) : Transfers A F := by
  classical
  intro ε he
  suffices h : ∀ᶠ m in atTop, ∀ u : Fin t → ℤ, Small A ε m u →
      LocalMultiple A.b (A.P m) (weighted F u (original J (A.X m))) →
      weighted F u (rounded J (A.X m)) = 0 by
    filter_upwards [h] with m hm
    exact fun u hu ↦ ⟨hm u hu, equality_to_congruence (A.X_mem m) F u⟩
  by_contra h
  rw [not_eventually, Nat.frequently_atTop_iff_infinite] at h
  push Not at h
  let bad (m : ℕ) (u : Fin t → ℤ) := Small A ε m u ∧
    LocalMultiple A.b (A.P m) (weighted F u (original J (A.X m))) ∧
    weighted F u (rounded J (A.X m)) ≠ 0
  let S := {m | ∃ u, bad m u}
  have hS : S.Infinite := h
  have hw : ∀ m, ∃ u, m ∈ S → bad m u := by
    intro m
    by_cases hm : m ∈ S
    · obtain ⟨u, hu⟩ := hm
      exact ⟨u, fun _ ↦ hu⟩
    · exact ⟨0, fun hh ↦ (hm hh).elim⟩
  choose u hu using hw
  obtain ⟨T, s, v, H, M, hTS, hT, hv, hvsmall, hm⟩ :=
    hred ε he S hS u (fun m hms ↦ (hu m hms).1)
  let B := fun j i ↦ expandErrors (M j i)
  let G : Fin s → Form J := fun i ↦ ∑ j, B j i * F j
  have hd : ∀ i, X (some 0) ∣ G i := by
    apply hex ε he T hT s v hv hvsmall G
    intro m hmt
    have hh := recombine F B (u m) (v m) _ _ (hm m hmt).2
    rw [show weighted G (v m) (original J (A.X m)) = _ from hh.symm]
    exact (hu m (hTS hmt)).2.1.mul (original_mem (A.X_mem m) _)
  obtain ⟨m, hmt⟩ := hT.nonempty
  have hz : weighted G (v m) (rounded J (A.X m)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨f, hf⟩ := hd i
    rw [hf, map_mul, evalZ_X, rounded_zero, zero_mul, mul_zero]
  obtain ⟨hH, hM⟩ := hm m hmt
  apply (hu m (hTS hmt)).2.2
  apply (mul_eq_zero.mp (show evalZ (original J (A.X m)) (expandErrors H) *
    weighted F (u m) (rounded J (A.X m)) = 0 from ?_)).resolve_left hH
  refine (recombine F B (u m) (v m) _ _ ?_).trans hz
  intro j
  simpa only [B, errors_invariant] using hM j

end FloorRigidity
