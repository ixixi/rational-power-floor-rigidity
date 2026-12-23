module

public import FloorRigidity.Denominator

/-! Standalone statements in the vocabulary of mathlib. -/

public section

namespace FloorCertificate

theorem local_specialization {t J : ℕ} (a b m : ℕ) (hb : b ≠ 0)
    (F : Fin t → MvPolynomial (Option (Fin (J + 1))) ℤ) (u : Fin t → ℤ) :
    let x := ((a : ℚ) / b) ^ m
    let p := ⌊x⌋
    let y := fun j : Fin (J + 1) ↦ (⌊x ^ (3 ^ j.val)⌋ : ℚ)
    let v : Option (Fin (J + 1)) → ℚ := fun i ↦ i.elim x y
    let w : Option (Fin (J + 1)) → ℚ := fun i ↦ i.elim (x - p)
      (fun j ↦ y j - x ^ (3 ^ j.val) + (x - p) ^ (3 ^ j.val))
    let f := fun z ↦ ∑ i, (u i : ℚ) *
      MvPolynomial.eval₂Hom (Int.castRingHom ℚ) z (F i)
    f w = 0 → ∃ (k : ℕ) (n : ℤ), (b : ℚ) ^ k * f v = p * (n : ℚ) := by
  intro x p y v w f h
  let _ : FloorRigidity.Weights J := FloorRigidity.cubicWeights J
  have hv : v = FloorRigidity.original J x := by funext i; cases i <;> rfl
  have hw : w = FloorRigidity.rounded J x := by funext i; cases i <;> rfl
  rw [hw] at h
  obtain ⟨q, ⟨k, n, hn⟩, hq⟩ :=
    FloorRigidity.power_equality_to_congruence a hb m F u h
  refine ⟨k, n, ?_⟩
  rw [hv, ← hn]
  change (b : ℚ) ^ k * FloorRigidity.weighted F u (FloorRigidity.original J x) = _
  change FloorRigidity.weighted F u (FloorRigidity.original J x) = (p : ℚ) * q at hq
  rw [hq]
  ring

theorem three_stage_denominator (a b p q r c d : ℤ) (hb : b ≠ 0) (hc : IsCoprime b a) :
    let x := (a : ℚ) / b
    r - x ^ 9 + (x - p) ^ 9 = d * (q - x ^ 3 + (x - p) ^ 3) + c →
      b ^ 8 ∣ 9 ^ 8 * p := by
  exact FloorRigidity.denominator_obstruction hb hc p q r c d

end FloorCertificate
