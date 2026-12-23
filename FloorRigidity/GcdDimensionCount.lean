module

public import FloorRigidity.GcdDimension
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Counting multivariate monomials and bounding the GCD codimension

A slack variable identifies total degree ≤ D with homogeneous degree D
in one more variable. Two applications of Pascal's identity control the
second finite difference, both absolutely and relative to the full count. -/

@[expose] public section

noncomputable section
namespace FloorRigidity.GcdDimension

open Finset MvPolynomial Module
open scoped Classical

variable {σ K : Type*}

private def homogenize [Fintype σ] (D : ℕ) :
    exponents σ D ≃ {a : Option σ → ℕ // ∑ i, a i = D} where
  toFun a := ⟨fun i ↦ Option.elim i (D - a.val.degree) a.val, by
    have h := mem_exponents.mp a.property
    rw [Fintype.sum_option]
    change D - a.val.degree + (∑ i, a.val i) = D
    rw [← Finsupp.degree_eq_sum, Nat.sub_add_cancel h]⟩
  invFun a := ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ a.val (some i)), by
    have h := a.property
    rw [Fintype.sum_option] at h
    rw [mem_exponents, Finsupp.degree_eq_sum]
    change ∑ i, a.val (some i) ≤ D
    omega⟩
  left_inv a := by
    apply Subtype.ext
    exact Finsupp.equivFunOnFinite.symm_apply_apply _
  right_inv a := by
    apply Subtype.ext
    funext i
    cases i with
    | none =>
      have h := a.property
      rw [Fintype.sum_option] at h
      change D - (Finsupp.equivFunOnFinite.symm (fun i ↦ a.val (some i))).degree = _
      rw [Finsupp.degree_eq_sum]
      change D - (∑ i, a.val (some i)) = _
      omega
    | some j => rfl

theorem count_eq_choose (σ : Type*) [Finite σ] (D : ℕ) :
    count σ D = (D + Nat.card σ).choose (Nat.card σ) := by
  let _ := Fintype.ofFinite σ
  have he := (homogenize (σ := σ) D).trans (Sym.equivNatSumOfFintype (Option σ) D).symm
  rw [count, ← Fintype.card_coe, Fintype.card_congr he, Sym.card_sym_eq_choose,
    Fintype.card_option, Nat.card_eq_fintype_card, ← Nat.choose_symm_add]
  congr 1
  omega

theorem count_le_pow (σ : Type*) [Finite σ] (D : ℕ) :
    count σ D ≤ (D + 1) ^ Nat.card σ := by
  rw [count_eq_choose]
  exact Nat.choose_add_le_add_one_pow _ _

theorem count_pos (σ : Type*) [Finite σ] (D : ℕ) : 0 < count σ D :=
  card_pos.mpr ⟨0, mem_exponents.mpr (by simp)⟩

private theorem choose_diff {p e b : ℕ} (h : p + e ≤ b + 1) (k : ℕ) :
    (p + e).choose (k + 1) ≤ p.choose (k + 1) + e * b.choose k := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h₁ := ih (by omega)
    have h₂ := Nat.choose_le_choose k (show p + e ≤ b by omega)
    rw [← Nat.add_assoc, Nat.choose_succ_succ', Nat.succ_mul]
    omega

private theorem choose_second {p d e b : ℕ} (h : p + d + e ≤ b + 2) (k : ℕ) :
    (p + d + e).choose (k + 2) + p.choose (k + 2) ≤
      (p + d).choose (k + 2) + (p + e).choose (k + 2) + d * e * b.choose k := by
  induction d with
  | zero => simp [add_comm]
  | succ d ih =>
    have h₁ := ih (by omega)
    have h₂ := choose_diff (show p + d + e ≤ b + 1 by omega) k
    rw [show p + d.succ + e = p + d + e + 1 by omega, Nat.choose_succ_succ',
      show p + d.succ = p + d + 1 by omega, Nat.choose_succ_succ', Nat.succ_mul, Nat.add_mul]
    rw [show k + 1 + 1 = k + 2 by omega]
    omega

/-- The second finite difference costs at most d e times a monomial
count in two fewer dimensions. -/
theorem count_second (σ : Type*) [Finite σ] (hn : 2 ≤ Nat.card σ)
    {D d e : ℕ} (hD : d + e ≤ D) :
    count σ D ≤ count σ (D - d) + count σ (D - e) - count σ (D - d - e) +
      d * e * (D + (Nat.card σ - 2)).choose (Nat.card σ - 2) := by
  let n := Nat.card σ
  have h := choose_second (p := D - d - e + n) (d := d) (e := e)
    (b := D + (n - 2)) (by unfold n; omega) (n - 2)
  rw [show n - 2 + 2 = n by unfold n; omega,
    show D - d - e + n + d + e = D + n by omega,
    show D - d - e + n + d = D - e + n by omega,
    show D - d - e + n + e = D - d + n by omega] at h
  simp only [count_eq_choose]
  unfold n at h
  omega

private theorem choose_two_step (D n : ℕ) (hn : 2 ≤ n) :
    D ^ 2 * (D + (n - 2)).choose (n - 2) ≤ n * (n - 1) * (D + n).choose n := by
  have hpos : D ^ 2 ≤ (D + n - 1) * (D + n) := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine (Nat.mul_le_mul_right _ hpos).trans_eq ?_
  have h₁ := Nat.add_one_mul_choose_eq (D + (n - 2)) (n - 2)
  have h₂ := Nat.add_one_mul_choose_eq (D + (n - 1)) (n - 1)
  rw [show D + (n - 2) + 1 = D + n - 1 by omega, show n - 2 + 1 = n - 1 by omega] at h₁
  rw [show D + (n - 1) + 1 = D + n by omega, show n - 1 + 1 = n by omega,
    show D + (n - 1) = D + n - 1 by omega] at h₂
  calc
    _ = (D + n) * ((D + n - 1) * (D + (n - 2)).choose (n - 2)) := by ring
    _ = _ := by rw [h₁, ← Nat.mul_assoc, h₂]; ring

variable [Finite σ] [Field K] [Algebra ℚ K] {f g : MvPolynomial σ K} {D : ℕ}

/-- Explicit form of the O(b D^(n-2)) error in the dimension lower bound. -/
theorem space_deficit_le (B : Submodule ℚ K) [FiniteDimensional ℚ B]
    (hn : 2 ≤ Nat.card σ) (hg : g ≠ 0) (hfg : IsRelPrime f g)
    (hD : f.totalDegree + g.totalDegree ≤ D) :
    finrank ℚ B * count σ D ≤ finrank ℚ (space B f g D) +
      finrank ℚ B * (f.totalDegree * g.totalDegree * (D + 1) ^ (Nat.card σ - 2)) := by
  have h := Nat.mul_le_mul_left (finrank ℚ B) (count_second σ hn hD)
  rw [Nat.mul_add] at h
  exact h.trans (Nat.add_le_add (finrank_space_ge B hg hfg hD)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_add_le_add_one_pow _ _))))

/-- Relative form of the error, without an implicit constant or division. -/
theorem space_relative_deficit_le (B : Submodule ℚ K) [FiniteDimensional ℚ B]
    (hn : 2 ≤ Nat.card σ) (hg : g ≠ 0) (hfg : IsRelPrime f g)
    (hD : f.totalDegree + g.totalDegree ≤ D) :
    D ^ 2 * (finrank ℚ B * count σ D) ≤ D ^ 2 * finrank ℚ (space B f g D) +
      f.totalDegree * g.totalDegree * (Nat.card σ * (Nat.card σ - 1)) *
        (finrank ℚ B * count σ D) := by
  have h := Nat.mul_le_mul_left (finrank ℚ B) (count_second σ hn hD)
  rw [Nat.mul_add] at h
  have h' := Nat.mul_le_mul_left (D ^ 2) h
  rw [Nat.mul_add] at h'
  refine h'.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (finrank_space_ge B hg hfg hD)) ?_)
  rw [count_eq_choose]
  have ht := Nat.mul_le_mul_left (finrank ℚ B * (f.totalDegree * g.totalDegree))
    (choose_two_step D (Nat.card σ) hn)
  convert ht using 1 <;> ring

end FloorRigidity.GcdDimension
