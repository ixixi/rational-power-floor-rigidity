module

import FloorRigidity

open FloorRigidity MvPolynomial

local instance testWeights : Weights 1 := cubicWeights 1

@[simp] lemma test_weight_value (j : Fin 2) : floorWeights 1 j = 3 ^ j.val := rfl

example : LocalMultiple 2 6 3 ∧ ¬ (6 : ℤ) ∣ 3 := by
  refine ⟨(localMultiple_int_iff (by decide)).mpr ⟨1, ?_⟩, ?_⟩ <;> decide

example : cost ![(0 : ℤ), -5, 0] = 5 := by simp [cost, Fin.prod_univ_succ]

example : ⌊((↑(3 : ℕ) : ℚ) / ↑(2 : ℕ)) ^ 3⌋ = 3 ∧ ⌊((↑(3 : ℕ) : ℚ) / ↑(2 : ℕ)) ^ 9⌋ = 38 ∧
    ⌊((↑(3 : ℕ) : ℚ) / ↑(2 : ℕ)) ^ 27⌋ = 56815 := by
  rw [floor_rationalPower 3 2, floor_rationalPower 3 2, floor_rationalPower 3 2]
  decide

-- At x = 13/2 the polynomial 2Y₁+1 vanishes after the shift.
-- Its original value 549 is divisible by 6 in ℤ[1/2] but not in ℤ.
example : let x := (13 : ℚ) / 2
    let F : Fin 2 → Form 1 := ![X (some 1), 1]
    let u : Fin 2 → ℤ := ![2, 1]
    weighted F u (rounded 1 x) = 0 ∧ weighted F u (original 1 x) = 549 ∧
    LocalMultiple 2 ⌊x⌋ 549 ∧ ¬ ⌊x⌋ ∣ (549 : ℤ) := by
  dsimp only
  have he : weighted ![(X (some 1) : Form 1), 1] ![2, 1] (rounded 1 (13 / 2)) = 0 := by
    simp only [weighted, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, evalZ_X, map_one]
    norm_num [rounded, shifted, original, point, floors, delta, Rat.floor_def']
  have ho : weighted ![(X (some 1) : Form 1), 1] ![2, 1] (original 1 (13 / 2)) = 549 := by
    simp only [weighted, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, evalZ_X, map_one]
    norm_num [rounded, shifted, original, point, floors, delta, Rat.floor_def']
  refine ⟨he, ho, ?_, by norm_num [Rat.floor_def']⟩
  rw [← ho]
  apply equality_to_congruence _ _ _ he
  exact ⟨1, 13, by norm_num⟩

-- The explicit transfer statement also accepts non-cubic, unordered weights.
example (A : Base) (F : Fin 2 → Form 2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in Filter.atTop, ∀ u : Fin 2 → ℤ, FloorRigidity.Small A ε m u →
      let w : Fin 3 → ℕ := ![1, 5, 2]
      let x := A.X m
      let y := fun j ↦ (⌊x ^ w j⌋ : ℚ)
      LocalMultiple A.b (A.P m) (weighted F u (point x y)) ↔
        weighted F u (shifted w x (A.P m) y) = 0 := by
  exact FloorRigidity.transfer A ![1, 5, 2] rfl (by decide)
    (by intro i j; fin_cases i <;> fin_cases j <;> decide) F he
