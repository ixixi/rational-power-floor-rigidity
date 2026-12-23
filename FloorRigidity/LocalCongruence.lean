module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Ring

/-! Integer divisibility and the principal ideal in ℤ[1/b]. -/

@[expose] public section

namespace FloorRigidity

/-- The subring of rationals with a denominator dividing some power of b.
Use with b ≠ 0 for the localization interpretation. -/
def away (b : ℕ) : Subring ℚ where
  carrier := {x | ∃ (k : ℕ) (n : ℤ), (b : ℚ) ^ k * x = n}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨0, 1, by simp⟩
  neg_mem' := by
    rintro x ⟨k, n, hn⟩
    exact ⟨k, -n, by simp [hn]⟩
  add_mem' := by
    rintro x y ⟨k, n, hn⟩ ⟨l, m, hm⟩
    refine ⟨k + l, b ^ l * n + b ^ k * m, ?_⟩
    push_cast
    rw [← hn, ← hm, pow_add]
    ring
  mul_mem' := by
    rintro x y ⟨k, n, hn⟩ ⟨l, m, hm⟩
    refine ⟨k + l, n * m, ?_⟩
    push_cast
    rw [← hn, ← hm, pow_add]
    ring

/-- Membership of z in P ℤ[1/b], with the equality taken in ℚ. -/
def LocalMultiple (b : ℕ) (P : ℤ) (z : ℚ) : Prop :=
  ∃ q ∈ away b, z = P * q

variable {b : ℕ} {P N : ℤ}

theorem rationalPower_mem (a : ℕ) (hb : b ≠ 0) (m : ℕ) :
    ((a : ℚ) / b) ^ m ∈ away b := by
  refine ⟨m, (a : ℤ) ^ m, ?_⟩
  rw [← mul_pow, mul_div_cancel₀ _ (by exact_mod_cast hb : (b : ℚ) ≠ 0)]
  push_cast
  rfl

theorem localMultiple_int_iff (hb : b ≠ 0) :
    LocalMultiple b P N ↔ ∃ k : ℕ, P ∣ (b : ℤ) ^ k * N := by
  constructor
  · rintro ⟨q, ⟨k, n, hn⟩, hq⟩
    refine ⟨k, n, ?_⟩
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hq, ← hn]
    ring
  · rintro ⟨k, n, hn⟩
    have h : (b : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb)
    refine ⟨n / (b : ℚ) ^ k, ⟨k, n, mul_div_cancel₀ _ h⟩, ?_⟩
    rw [← mul_div_assoc, eq_div_iff h, mul_comm]
    exact_mod_cast hn

theorem localMultiple_of_dvd (h : P ∣ N) : LocalMultiple b P N := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n, ⟨0, n, by simp⟩, by simp⟩

theorem localMultiple_iff_dvd_of_coprime (hb : b ≠ 0) (hp : IsCoprime P (b : ℤ)) :
    LocalMultiple b P N ↔ P ∣ N := by
  refine ⟨fun h ↦ ?_, localMultiple_of_dvd⟩
  obtain ⟨k, hk⟩ := (localMultiple_int_iff hb).mp h
  exact hp.pow_right.dvd_of_dvd_mul_left hk

/-- Exact integer division, including at m = 0. -/
theorem floor_rationalPower (a b m : ℕ) :
    ⌊((a : ℚ) / b) ^ m⌋ = (a : ℤ) ^ m / (b : ℤ) ^ m := by
  rw [div_pow, ← Nat.cast_pow, ← Nat.cast_pow, Rat.floor_natCast_div_natCast]
  simp

end FloorRigidity
