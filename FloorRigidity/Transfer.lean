module

public import FloorRigidity.Evaluation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation

/-! Quantifiers for the uniform transfer statement. -/

@[expose] public section

namespace FloorRigidity

open Filter

structure Base where
  a : ℕ
  b : ℕ
  nonintegral : 1 < b
  larger : b < a
  reduced : a.Coprime b

namespace Base

variable (A : Base)

theorem b_pos : 0 < A.b := lt_trans Nat.zero_lt_one A.nonintegral

def X (m : ℕ) : ℚ := ((A.a : ℚ) / A.b) ^ m

def P (m : ℕ) : ℤ := ⌊A.X m⌋

theorem X_mem (m : ℕ) : A.X m ∈ away A.b := rationalPower_mem _ A.b_pos.ne' _

theorem P_pos (m : ℕ) : 0 < A.P m := by
  apply Int.floor_pos.mpr
  exact one_le_pow₀ ((one_le_div (by exact_mod_cast A.b_pos : (0 : ℚ) < A.b)).mpr
    (by exact_mod_cast A.larger.le))

end Base

variable {J t : ℕ} [Weights J]

def cost (u : Fin t → ℤ) : ℤ := ∏ i, max 1 |u i|

def Small (A : Base) (ε : ℝ) (m : ℕ) (u : Fin t → ℤ) : Prop :=
  (cost u : ℝ) ≤ (A.P m : ℝ) ^ (1 - ε)

/-- The forms and the exponent saving are fixed before the threshold.
All integer vectors satisfying the product bound are tested at every later index. -/
def Transfers (A : Base) (F : Fin t → Form J) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ u : Fin t → ℤ, Small A ε m u →
    (LocalMultiple A.b (A.P m) (weighted F u (original J (A.X m))) ↔
      weighted F u (rounded J (A.X m)) = 0)

noncomputable def constantForm : Fin 1 → Form 2 := fun _ ↦ 1

noncomputable def threeForms : Fin 3 → Form 2 :=
  ![MvPolynomial.X (some 2), MvPolynomial.X (some 1), 1]

theorem cost_three (c d : ℤ) : cost ![1, -d, -c] = max 1 |c| * max 1 |d| := by
  simp [cost, Fin.prod_univ_succ, mul_comm]

theorem weighted_three (c d : ℤ) (v : Option (Fin 3) → ℚ) :
    weighted threeForms ![1, -d, -c] v = v (some 2) - d * v (some 1) - c := by
  simp [weighted, threeForms, Fin.sum_univ_succ]
  ring

/-- The constant case rules out short nonzero integers in the localized ideal. -/
theorem no_small_multiple {A : Base} (h : Transfers A constantForm) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ N : ℤ, 0 < N → (N : ℝ) ≤ (A.P m : ℝ) ^ (1 - ε) →
      ¬ LocalMultiple A.b (A.P m) N := by
  filter_upwards [h ε he] with m hm
  intro N hN hsize hd
  have hs : Small A ε m ![N] := by
    simpa [Small, cost, Fin.prod_univ_succ, abs_of_pos hN, max_eq_right (show 1 ≤ N by omega)]
      using hsize
  have hw (v : Option (Fin 3) → ℚ) : weighted constantForm ![N] v = N := by
    simp [weighted, constantForm]
  have heq := hm ![N] hs
  rw [hw, hw] at heq
  exact (by exact_mod_cast hN.ne' : (N : ℚ) ≠ 0) (heq.mp hd)

end FloorRigidity
