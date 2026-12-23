module

public import FloorRigidity.Evaluation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A finite obstruction to a three-stage identity, without valuation estimates. -/

@[expose] public section

namespace FloorRigidity

/-- A congruence modulo B lifts to the n-th power at the cost of an n-th power
of the leading coefficient. The factor P need not be a unit modulo B. -/
theorem lift_dvd {A B P r k : ℤ} {n : ℕ} (hc : IsCoprime B A)
    (h : B ^ n ∣ P * (r * A + B * k)) : B ^ n ∣ r ^ n * P := by
  have he : r * A + B * k ∣ (r * A) ^ n - (-(B * k)) ^ n := by
    simpa only [sub_neg_eq_add] using sub_dvd_pow_sub_pow (r * A) (-(B * k)) n
  have hd := dvd_trans h (mul_dvd_mul_left P he)
  rw [mul_sub] at hd
  have hh : B ^ n ∣ P * (-(B * k)) ^ n := by
    rw [← mul_neg, mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hu := (dvd_sub_left hh).mp hd
  rw [mul_pow, mul_comm P, mul_assoc, mul_comm (A ^ n), ← mul_assoc] at hu
  exact hc.pow.dvd_of_dvd_mul_right hu

/-- Clearing the eighth power of the denominator leaves a single term mod B. -/
theorem denominator_obstruction {A B : ℤ} (hb : B ≠ 0) (hc : IsCoprime B A)
    (P Q U c d : ℤ)
    (h : delta ((A : ℚ) / B) P U 9 = d * delta ((A : ℚ) / B) P Q 3 + c) :
    B ^ 8 ∣ 9 ^ 8 * P := by
  let k : ℤ := -36 * P * A ^ 7 + 84 * B * P ^ 2 * A ^ 6 - 126 * B ^ 2 * P ^ 3 * A ^ 5
    + 126 * B ^ 3 * P ^ 4 * A ^ 4 - 84 * B ^ 4 * P ^ 5 * A ^ 3
    + 36 * B ^ 5 * P ^ 6 * A ^ 2 - 9 * B ^ 6 * P ^ 7 * A + B ^ 7 * P ^ 8
    - d * B ^ 5 * (3 * A ^ 2 - 3 * B * P * A + B ^ 2 * P ^ 2)
  apply lift_dvd (A := A ^ 8) (k := k) hc.pow_right
  refine ⟨U - d * Q - c, ?_⟩
  apply Int.cast_injective (α := ℚ)
  dsimp [k]
  push_cast
  unfold delta at h
  have hb' : (B : ℚ) ≠ 0 := by exact_mod_cast hb
  apply mul_left_cancel₀ hb'
  field_simp at h
  linear_combination -h

end FloorRigidity
