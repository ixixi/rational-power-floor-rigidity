module

public import FloorRigidity.GcdDimensionCount
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Choosing the degree in the moving coefficients

The degree in the ambient variables is held fixed while choosing the
degree in the coefficients. Polynomial growth guarantees an adjacent pair
of coefficient spaces whose dimensions have the required ratio. -/

@[expose] public section

noncomputable section
namespace FloorRigidity.GcdDimension

open Finset MvPolynomial Module Filter Submodule
open scoped Classical

variable {σ τ K : Type*} [Finite σ] [Finite τ] [Field K] [Algebra ℚ K] {D L : ℕ}

/-- A coefficient monomial of degree at most L. -/
def coefficientMonomial (c : τ → K) (L : ℕ) (a : exponents τ L) : K :=
  a.val.prod fun j n ↦ c j ^ n

def coefficients (c : τ → K) (L : ℕ) : Submodule ℚ K :=
  span ℚ (Set.range (coefficientMonomial c L))

instance coefficients_finite (c : τ → K) (L : ℕ) : FiniteDimensional ℚ (coefficients c L) := by
  unfold coefficients
  exact FiniteDimensional.span_of_finite ℚ (Set.finite_range _)

def size (c : τ → K) (L : ℕ) : ℕ := finrank ℚ (coefficients c L)

theorem one_mem_coefficients (c : τ → K) (L : ℕ) : 1 ∈ coefficients c L := by
  apply subset_span
  exact ⟨⟨0, mem_exponents.mpr (by simp)⟩, by simp [coefficientMonomial]⟩

theorem size_pos (c : τ → K) (L : ℕ) : 0 < size c L := by
  apply Module.finrank_pos_iff.mpr
  rw [Submodule.nontrivial_iff_ne_bot]
  intro h
  have := one_mem_coefficients c L
  rw [h, Submodule.mem_bot] at this
  exact one_ne_zero this

theorem size_le (c : τ → K) (L : ℕ) : size c L ≤ (L + 1) ^ Nat.card τ := by
  apply le_trans _ (count_le_pow τ L)
  refine (finrank_span_le_card (R := ℚ) (Set.range (coefficientMonomial c L))).trans ?_
  rw [Set.toFinset_card, count, ← Fintype.card_coe]
  exact Fintype.card_range_le _

theorem coefficients_mono (c : τ → K) : Monotone (coefficients c) := by
  intro M N h
  apply span_mono
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨a.val, mem_exponents.mpr ((mem_exponents.mp a.property).trans h)⟩, rfl⟩

theorem size_mono (c : τ → K) : Monotone (size c) :=
  fun _ _ h ↦ Submodule.finrank_mono (coefficients_mono c h)

/-- Multiplying by any listed coefficient increases the cutoff by at most one. -/
theorem mul_mem_coefficients {c : τ → K} {x : K} (hx : x ∈ coefficients c L) (i : τ) :
    x * c i ∈ coefficients c (L + 1) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    apply subset_span
    have ha : a.val + Finsupp.single i 1 ∈ exponents τ (L+1) := by
      rw [mem_exponents, map_add, Finsupp.degree_single]
      exact Nat.add_le_add_right (mem_exponents.mp a.property) _
    refine ⟨⟨_, ha⟩, ?_⟩
    unfold coefficientMonomial
    rw [Finsupp.prod_add_index (by simp) (by intros; rw [pow_add]),
      Finsupp.prod_single_index (by simp), pow_one]
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

/-- Polynomially bounded positive dimensions cannot grow by a fixed
geometric factor at every consecutive pair. -/
theorem exists_slow_step (b : ℕ → ℕ) (n R : ℕ) (hR : 0 < R)
    (hb : 0 < b 0) (hpoly : ∀ k, b k ≤ (k + 1) ^ n) :
    ∃ L, R * b (L + 1) ≤ R * b L + b (L + 1) := by
  by_contra! h
  let r := ((R : ℝ) - 1) / R
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hr : 0 ≤ r :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ R from hR))) hR'.le
  have hr' : r < 1 := (div_lt_one hR').mpr (sub_lt_self _ zero_lt_one)
  have step (k : ℕ) : (b k : ℝ) < r * b (k+1) := by
    have h' : (R : ℝ) * b k + b (k + 1) < R * b (k + 1) := by exact_mod_cast h k
    unfold r
    rw [div_mul_eq_mul_div, lt_div_iff₀ hR']
    linarith
  have hlow (k : ℕ) : (1 : ℝ) ≤ b k * r ^ k := by
    induction k with
    | zero => simpa using (show (1 : ℝ) ≤ b 0 by exact_mod_cast (show 1 ≤ b 0 from hb))
    | succ k ih =>
      refine ih.trans ((mul_le_mul_of_nonneg_right (step k).le (pow_nonneg hr k)).trans_eq ?_)
      rw [pow_succ]
      ring
  have hlim := tendsto_pow_const_mul_const_pow_of_lt_one n hr hr'
  obtain ⟨k, hk, hk0⟩ := ((hlim.eventually_lt_const (by positivity : (0 : ℝ) < 1 / 2 ^ n)).and
    (eventually_ge_atTop 1)).exists
  have hk' : (b k : ℝ) ≤ 2 ^ n * (k : ℝ) ^ n := by
    rw [← mul_pow]
    exact_mod_cast (hpoly k).trans (Nat.pow_le_pow_left (show k + 1 ≤ 2 * k by omega) n)
  have hcontr := (hlow k).trans (mul_le_mul_of_nonneg_right hk' (pow_nonneg hr k))
  rw [mul_assoc] at hcontr
  exact (lt_div_iff₀' (by positivity : (0 : ℝ) < 2 ^ n) |>.mp hk).not_ge hcontr

theorem exists_coefficient_cutoff (c : τ → K) (hD : 0 < D) :
    ∃ L, D ^ 2 * size c (L + 1) ≤ D ^ 2 * size c L + size c (L + 1) :=
  exists_slow_step (size c) (Nat.card τ) (D ^ 2) (by positivity) (size_pos c 0) (size_le c)

variable {f g : MvPolynomial σ K}

/-- After choosing the coefficient cutoff, the missing fraction of the
ambient space is bounded by (1 + d e n (n-1)) / D². -/
theorem exists_space_relative_bound (c : τ → K) (hn : 2 ≤ Nat.card σ)
    (hg : g ≠ 0) (hfg : IsRelPrime f g) (hD : f.totalDegree + g.totalDegree ≤ D)
    (hpos : 0 < D) :
    ∃ L : ℕ, D ^ 2 * (size c (L+1) * count σ D) ≤
      D ^ 2 * finrank ℚ (space (coefficients c L) f g D) +
      (1 + f.totalDegree * g.totalDegree * (Nat.card σ * (Nat.card σ - 1))) *
        (size c (L+1) * count σ D) := by
  obtain ⟨L, hL⟩ := exists_coefficient_cutoff c hpos
  refine ⟨L, ?_⟩
  have hx := Nat.mul_le_mul_right (count σ D) hL
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at hx
  have hy := space_relative_deficit_le (coefficients c L) hn hg hfg hD
  have hz := Nat.mul_le_mul_left (f.totalDegree * g.totalDegree * (Nat.card σ * (Nat.card σ - 1)))
    (Nat.mul_le_mul_right (count σ D) (size_mono c (show L ≤ L + 1 from Nat.le_succ L)))
  rw [Nat.add_mul 1, Nat.one_mul]
  unfold size at *
  omega

end FloorRigidity.GcdDimension
