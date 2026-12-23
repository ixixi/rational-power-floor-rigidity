module

public import FloorRigidity.Filtration
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rational translation of a box of monomials in the floor variables.
The index `i` packages the coefficient function and the monomial in the
independent scales. Only the remaining exponents vary under translation. -/

@[expose] public section

namespace FloorRigidity.Filtration

open Finset Submodule

variable {I σ A : Type*} [CommRing A] [Fintype σ]
variable {N : ℕ} {G : I → A} {V W : σ → A} {d : I → ℝ} {r : σ → ℝ} {k : ℚ}

/-- The box of exponents of the floor variables, including its boundary. -/
abbrev Box (σ : Type*) (N : ℕ) := σ → Fin (N + 1)

/-- The columns indexed by coefficient-scale pairs and floor monomials. -/
def columns (N : ℕ) (G : I → A) (V : σ → A) (p : I × Box σ N) : A :=
  G p.1 * ∏ j, V j ^ (p.2 j : ℕ)

/-- The combined weight of a column. -/
noncomputable def weight (N : ℕ) (d : I → ℝ) (r : σ → ℝ) (p : I × Box σ N) : ℝ :=
  d p.1 + ∑ j, (p.2 j : ℕ) * r j

@[simp] theorem columns_zero (N : ℕ) (G : I → A) (V : σ → A) (i : I) :
    columns N G V (i, 0) = G i := by
  simp [columns]

/-- Binomial coefficient for changing coordinates from `V` to `V - k`. -/
def translateEntry (k : ℚ) (α β : Box σ N) : ℚ :=
  ∏ j, k ^ ((α j : ℕ) - (β j : ℕ)) * ((α j : ℕ).choose (β j : ℕ) : ℚ)

theorem translateEntry_ne_zero (hk : k ≠ 0) {α β : Box σ N} :
    translateEntry k α β ≠ 0 ↔ β ≤ α := by
  rw [translateEntry, Finset.prod_ne_zero_iff]
  constructor
  · intro h j
    by_contra! hj
    have h' := h j (mem_univ _)
    simp only [Nat.choose_eq_zero_of_lt (show (α j : ℕ) < (β j : ℕ) from hj),
      Nat.cast_zero, mul_zero, ne_eq, not_true_eq_false] at h'
  · intro h j _
    exact mul_ne_zero (pow_ne_zero _ hk) (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (h j)))

private theorem binomial_in_box (x y : A) (a : Fin (N + 1)) :
    (x + y) ^ (a : ℕ) = ∑ b : Fin (N + 1),
      x ^ (b : ℕ) * y ^ ((a : ℕ) - (b : ℕ)) * ((a : ℕ).choose (b : ℕ) : A) := by
  rw [add_pow, ← Finset.sum_range (n := N + 1)
    (fun b ↦ x ^ b * y ^ ((a : ℕ) - b) * ((a : ℕ).choose b : A))]
  apply sum_subset (range_mono a.isLt)
  intro b _ hb
  rw [Nat.choose_eq_zero_of_lt (Nat.le_of_not_gt (mt mem_range.mpr hb)),
    Nat.cast_zero, mul_zero]

variable [Algebra ℚ A] [DecidableEq σ]

/-- Multivariate binomial expansion, including rational translations of either sign. -/
theorem columns_translate (G : I → A) (hVW : ∀ j, V j = W j + algebraMap ℚ A k)
    (i : I) (α : Box σ N) :
    columns N G V (i, α) =
      ∑ β : Box σ N, translateEntry k α β • columns N G W (i, β) := by
  simp only [columns, hVW, binomial_in_box]
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  simp only [translateEntry, Algebra.smul_def, map_prod, map_mul, map_pow, map_natCast,
    Finset.prod_mul_distrib]
  ring

omit [DecidableEq σ] in
theorem weight_mono (hr : ∀ j, 0 < r j) (d : I → ℝ) (i : I)
    {α β : Box σ N} (h : β ≤ α) : weight N d r (i, β) ≤ weight N d r (i, α) := by
  apply add_le_add_right
  exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (h j)) (hr j).le

/-- A rational translation can only decrease the weight. -/
theorem lowerSpan_translate_le (hr : ∀ j, 0 < r j) (hk : k ≠ 0)
    (hVW : ∀ j, V j = W j + algebraMap ℚ A k)
    (G : I → A) (d : I → ℝ) (N : ℕ) (t : ℝ) :
    lowerSpan (columns N G V) (weight N d r) t ≤
      lowerSpan (columns N G W) (weight N d r) t := by
  apply span_le.mpr
  rintro _ ⟨⟨i, α⟩, hi, rfl⟩
  rw [columns_translate G hVW]
  apply Submodule.sum_mem
  intro β _
  by_cases h : translateEntry k α β = 0
  · rw [h, zero_smul]
    exact zero_mem _
  · apply Submodule.smul_mem
    exact subset_span (Set.mem_image_of_mem (columns N G W)
      ((weight_mono hr d i ((translateEntry_ne_zero hk).mp h)).trans hi))

/-- The unshifted and shifted columns induce the same filtration. -/
theorem lowerSpan_shift (hr : ∀ j, 0 < r j) (G : I → A) (V : σ → A)
    (d : I → ℝ) (N : ℕ) (t : ℝ) :
    lowerSpan (columns N G V) (weight N d r) t =
      lowerSpan (columns N G (fun j ↦ V j - 1)) (weight N d r) t := by
  apply le_antisymm
  · exact lowerSpan_translate_le hr one_ne_zero (by intro j; simp) G d N t
  · exact lowerSpan_translate_le hr (neg_ne_zero.mpr one_ne_zero)
      (by intro j; simp [sub_eq_add_neg]) G d N t

/-- Coefficient vector in the translated coordinates. -/
def translate (k : ℚ) (c : I × Box σ N → ℚ) (p : I × Box σ N) : ℚ :=
  ∑ α, c (p.1, α) * translateEntry k α p.2

theorem sum_translate [Fintype I] (G : I → A) (hVW : ∀ j, V j = W j + algebraMap ℚ A k)
    (c : I × Box σ N → ℚ) :
    (∑ p, translate k c p • columns N G W p) = ∑ p, c p • columns N G V p := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [translate, Finset.sum_smul, columns_translate G hVW, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

end FloorRigidity.Filtration
