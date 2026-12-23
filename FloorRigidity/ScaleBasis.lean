module

public import FloorRigidity.Transfer
public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.SpecificLimits.Basic

/-! Representing dependent scales and bounding the height of the correction.
The decomposition works for a supplied integral coordinate row, even with
negative entries. Independence of the basis is needed only for the next step. -/

@[expose] public section

namespace FloorRigidity

open Filter Topology Height

variable {r : ℕ}

noncomputable def exponentError (n : ℕ → ℕ) (ρ : Fin r → ℝ) (w : Fin r → ℤ)
    (N : ℕ) : ℤ :=
  (n N : ℤ) - ∑ j, w j * (⌊ρ j * N⌋₊ : ℤ)

theorem exponentError_sublinear {n : ℕ → ℕ} {ρ : Fin r → ℝ} {w : Fin r → ℤ}
    (hρ : ∀ j, 0 ≤ ρ j)
    (hn : Tendsto (fun N ↦ (n N : ℝ) / N) atTop (𝓝 (∑ j, (w j : ℝ) * ρ j))) :
    Tendsto (fun N ↦ (exponentError n ρ w N : ℝ) / N) atTop (𝓝 0) := by
  have ht (j : Fin r) : Tendsto (fun N : ℕ ↦ (w j : ℝ) * (⌊ρ j * N⌋₊ / (N : ℝ)))
      atTop (𝓝 ((w j : ℝ) * ρ j)) :=
    ((tendsto_nat_floor_mul_div_atTop (hρ j)).comp tendsto_natCast_atTop_atTop).const_mul _
  have he := hn.sub (tendsto_finsetSum Finset.univ (fun j _ ↦ ht j))
  simpa only [exponentError, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    sub_div, Finset.sum_div, mul_div_assoc, sub_self] using he

/-- The logarithmic height is exactly log max(|num|, den) in lowest terms. -/
theorem correction_small (a : ℚ) {n : ℕ → ℕ} {ρ : Fin r → ℝ} {w : Fin r → ℤ}
    (hρ : ∀ j, 0 ≤ ρ j)
    (hn : Tendsto (fun N ↦ (n N : ℝ) / N) atTop (𝓝 (∑ j, (w j : ℝ) * ρ j))) :
    Tendsto (fun N ↦ logHeight₁ (a ^ exponentError n ρ w N) / N) atTop (𝓝 0) := by
  have he := (exponentError_sublinear hρ hn).abs.mul_const (logHeight₁ a)
  simp only [abs_zero, zero_mul] at he
  refine he.congr fun N ↦ ?_
  rw [logHeight₁_zpow, abs_div, Nat.abs_cast, div_mul_eq_mul_div]
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem scale_decomposition {a : ℚ} (ha : a ≠ 0)
    (n : ℕ → ℕ) (ρ : Fin r → ℝ) (w : Fin r → ℤ) (N : ℕ) :
    a ^ n N = a ^ exponentError n ρ w N *
      ∏ j, (a ^ (-(⌊ρ j * N⌋₊ : ℤ))) ^ (-w j) := by
  have hprod (s : Finset (Fin r)) :
      ∏ j ∈ s, (a ^ (-(⌊ρ j * N⌋₊ : ℤ))) ^ (-w j) =
        a ^ (∑ j ∈ s, w j * (⌊ρ j * N⌋₊ : ℤ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s h ih =>
      rw [Finset.sum_insert h, Finset.prod_insert h, ih, zpow_add₀ ha, ← zpow_mul,
        neg_mul_neg, mul_comm _ (w j)]
  rw [hprod, exponentError, ← zpow_add₀ ha, sub_add_cancel, zpow_natCast]

/-- The fixed-scale nonvanishing target, including moving rational coefficients.
With bounded degree and a finite index type there are only finitely many
possible monomials, so the coefficientwise limits are uniform. -/
def FixedNonvanishing (A : Base) (d : Fin r → ℕ) : Prop :=
  Function.Injective d → (∀ j, 0 < d j) →
    ∀ (D : ℕ) (F : ℕ → MvPolynomial (Option (Fin r)) ℚ),
      (∀ m, F m ≠ 0) → (∀ m, (F m).totalDegree ≤ D) →
      (∀ ν, Tendsto (fun m ↦ logHeight₁ ((F m).coeff ν) / (m : ℝ)) atTop (𝓝 0)) →
      ∀ᶠ m in atTop, MvPolynomial.eval
        (point (A.X m) (fun j ↦ (⌊A.X m ^ d j⌋ : ℚ))) (F m) ≠ 0

end FloorRigidity
