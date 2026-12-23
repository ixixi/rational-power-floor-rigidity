module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Rat.Floor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- Statement for Comparator only. See FloorRigidity for the proof. -/
public section
namespace FloorCertificate
open Filter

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
        ((∃ (k : ℕ) (n : ℤ), (b : ℚ) ^ k * f z = p * (n : ℚ)) ↔ f z' = 0) :=
  by sorry

end FloorCertificate
