module

public import FloorRigidity.Separation
import Mathlib.Analysis.SpecificLimits.Basic

/-! Reduction of polynomial evaluations in the general floors to one
weight component of the normalized box. Coincident limiting exponents
are grouped before applying separation, and the resulting correction is
absorbed into a coefficient of sublinear height. -/

@[expose] public section

noncomputable section
namespace FloorRigidity.General

open Filter Topology Height Finset Filtration
open scoped Classical

variable {σ : Type} [Fintype σ] {D : ℕ} {A : Base} {F : Ultrafilter ℕ}
  {r : σ → ℝ} {n : σ → ℕ → ℕ}

def exponent (α : Box σ D) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j ↦ (α j : ℕ))

@[simp] theorem exponent_apply (α : Box σ D) (j : σ) : exponent α j = (α j : ℕ) := rfl

omit [Fintype σ] in
private theorem val_le (α : Box σ D) (j : σ) : (α j : ℕ) ≤ D :=
  Nat.le_of_lt_succ (α j).isLt

theorem exponent_injective : Function.Injective (exponent (σ := σ) (D := D)) := by
  intro α β h
  funext j
  exact Fin.ext (DFunLike.congr_fun h j)

variable [DecidableEq σ]

theorem support_in_box {P : MvPolynomial σ ℚ} (h : P.totalDegree ≤ D) :
    P.support ⊆ univ.image (exponent (σ := σ) (D := D)) := by
  intro ν hν
  have hle (j : σ) : ν j ≤ D :=
    (MvPolynomial.le_degreeOf_of_mem_support j hν).trans ((P.degreeOf_le_totalDegree j).trans h)
  refine mem_image.mpr ⟨fun j ↦ ⟨ν j, Nat.lt_succ_of_le (hle j)⟩, mem_univ _, ?_⟩
  ext j
  rfl

theorem eval_in_box (x : σ → ℚ) {P : MvPolynomial σ ℚ} (h : P.totalDegree ≤ D) :
    MvPolynomial.eval x P =
      ∑ α : Box σ D, P.coeff (exponent α) * ∏ j, x j ^ (α j : ℕ) := by
  rw [MvPolynomial.eval_eq', sum_subset (support_in_box h) ?_,
    sum_image (Set.injOn_of_injective exponent_injective)]
  · rfl
  · intro ν _ hν
    rw [not_not.mp (mt MvPolynomial.mem_support_iff.mpr hν), zero_mul]

/-- A common exponent dominating every monomial's exponent after writing
the floor as a power times its normalized floor. -/
def common (n : σ → ℕ → ℕ) (D m : ℕ) : ℕ := ∑ j, D * n j m

def commonRate (r : σ → ℝ) (D : ℕ) : ℝ := ∑ j, (D : ℝ) * r j

def rest (n : σ → ℕ → ℕ) (α : Box σ D) (m : ℕ) : ℕ :=
  ∑ j, (D - (α j : ℕ)) * n j m

def restRate (r : σ → ℝ) (α : Box σ D) : ℝ :=
  ∑ j, ((D - (α j : ℕ) : ℕ) : ℝ) * r j

omit [DecidableEq σ] in
theorem rest_add (n : σ → ℕ → ℕ) (α : Box σ D) (m : ℕ) :
    rest n α m + ∑ j, (α j : ℕ) * n j m = common n D m := by
  rw [rest, common, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by rw [← add_mul, Nat.sub_add_cancel (val_le α j)]

omit [DecidableEq σ] in
theorem restRate_add (r : σ → ℝ) (α : Box σ D) :
    restRate r α + ∑ j, (α j : ℕ) * r j = commonRate r D := by
  rw [restRate, commonRate, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by rw [← add_mul, ← Nat.cast_add,
    Nat.sub_add_cancel (val_le α j)]

omit [DecidableEq σ] in
private theorem tendsto_sum_mul
    (hn : ∀ j, Tendsto (fun m ↦ (n j m : ℝ) / m) F.toFilter (𝓝 (r j))) (e : σ → ℕ) :
    Tendsto (fun m ↦ ((∑ j, e j * n j m : ℕ) : ℝ) / m) F.toFilter
      (𝓝 (∑ j, (e j : ℝ) * r j)) := by
  simpa only [Nat.cast_sum, Nat.cast_mul, sum_div, mul_div_assoc] using
    tendsto_finsetSum univ (fun j _ ↦ (hn j).const_mul (e j : ℝ))

omit [DecidableEq σ] in
theorem common_tendsto
    (hn : ∀ j, Tendsto (fun m ↦ (n j m : ℝ) / m) F.toFilter (𝓝 (r j))) (D : ℕ) :
    Tendsto (fun m ↦ (common n D m : ℝ) / m) F.toFilter (𝓝 (commonRate r D)) :=
  tendsto_sum_mul hn (fun _ ↦ D)

/-- Use a single exponent sequence for each distinct remaining rate. -/
def rates (r : σ → ℝ) (D : ℕ) : Finset ℝ :=
  univ.image (restRate (D := D) r)

def groupIndex (r : σ → ℝ) (α : Box σ D) : rates r D :=
  ⟨restRate r α, mem_image_of_mem _ (mem_univ _)⟩

def representative (u : rates r D) (m : ℕ) : ℕ := ⌊u.val * m⌋₊

theorem representative_tendsto (hF : F.toFilter ≤ atTop) (hr : ∀ j, 0 < r j)
    (u : rates r D) :
    Tendsto (fun m ↦ (representative u m : ℝ) / m) F.toFilter (𝓝 u.val) := by
  have hu : 0 ≤ u.val := by
    obtain ⟨α, _, hα⟩ := mem_image.mp u.property
    rw [← hα, restRate]
    exact sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hr j).le
  exact ((tendsto_nat_floor_mul_div_atTop hu).comp tendsto_natCast_atTop_atTop).mono_left hF

/-- Ratio accounting for the replacement of an actual remaining exponent
by the representative of its rate. -/
def correction (A : Base) (n : σ → ℕ → ℕ) (r : σ → ℝ) (α : Box σ D) (m : ℕ) : ℚ :=
  A.X (representative (groupIndex r α) m) / A.X (rest n α m)

theorem correction_ne_zero (A : Base) (n : σ → ℕ → ℕ) (r : σ → ℝ) (α : Box σ D) (m : ℕ) :
    correction A n r α m ≠ 0 :=
  div_ne_zero (A.X_pos _).ne' (A.X_pos _).ne'

theorem correction_tendsto (A : Base) (hF : F.toFilter ≤ atTop)
    (hn : ∀ j, Tendsto (fun m ↦ (n j m : ℝ) / m) F.toFilter (𝓝 (r j)))
    (hr : ∀ j, 0 < r j) (α : Box σ D) :
    Tendsto (fun m ↦ logHeight₁ (correction A n r α m) / (m : ℝ)) F.toFilter (𝓝 0) := by
  let u := representative (groupIndex r α)
  have hu : Tendsto (fun m ↦ (u m : ℝ) / m) F.toFilter (𝓝 (restRate r α)) :=
    representative_tendsto hF hr _
  have ht : Tendsto (fun m ↦ (rest n α m : ℝ) / m) F.toFilter (𝓝 (restRate r α)) :=
    tendsto_sum_mul hn (fun j ↦ D - (α j : ℕ))
  let a : ℚ := (A.a : ℚ) / A.b
  have ha : a ≠ 0 := by simpa [a, Base.X] using (A.X_pos 1).ne'
  have h := (hu.sub ht).abs.mul_const (logHeight₁ a)
  simp only [sub_self, abs_zero, zero_mul] at h
  refine h.congr fun m ↦ ?_
  change _ = logHeight₁ (a ^ u m / a ^ rest n α m) / (m : ℝ)
  rw [← zpow_natCast, ← zpow_natCast a (rest n α m), ← zpow_sub₀ ha, logHeight₁_zpow]
  rw [← sub_div, abs_div, Nat.abs_cast, div_mul_eq_mul_div, ← Int.cast_natCast (n := Int.natAbs _),
    Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

def coefficient (A : Base) (n : σ → ℕ → ℕ) (r : σ → ℝ)
    (P : ℕ → MvPolynomial σ ℚ) (α : Box σ D) (m : ℕ) : ℚ :=
  (P m).coeff (exponent α) * correction A n r α m

theorem coefficient_tendsto (A : Base) (hF : F.toFilter ≤ atTop)
    (hn : ∀ j, Tendsto (fun m ↦ (n j m : ℝ) / m) F.toFilter (𝓝 (r j)))
    (hr : ∀ j, 0 < r j) {P : ℕ → MvPolynomial σ ℚ}
    (hh : ∀ ν, Tendsto (fun m ↦ logHeight₁ ((P m).coeff ν) / (m : ℝ)) F.toFilter (𝓝 0))
    (α : Box σ D) :
    Tendsto (fun m ↦ logHeight₁ (coefficient A n r P α m) / (m : ℝ)) F.toFilter (𝓝 0) := by
  have h := (hh (exponent α)).add (correction_tendsto A hF hn hr α)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun m ↦ div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg m)) fun m ↦ ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le _ _) (Nat.cast_nonneg _)

/-- Pointwise unshifted coordinates. -/
def normalized (A : Base) (n : σ → ℕ → ℕ) (j : σ) (m : ℕ) : ℚ :=
  (A.P (n j m) : ℚ) / A.X (n j m)

def value (A : Base) (n : σ → ℕ → ℕ) (P : ℕ → MvPolynomial σ ℚ) (m : ℕ) : ℚ :=
  MvPolynomial.eval (fun j ↦ (A.P (n j m) : ℚ)) (P m)

def unitMonomial (A : Base) (n : σ → ℕ → ℕ) (r : σ → ℝ) (α : Box σ D) (m : ℕ) : ℚ :=
  (A.X (representative (groupIndex r α) m))⁻¹ * ∏ j, normalized A n j m ^ (α j : ℕ)

private theorem normalization (A : Base) (n : σ → ℕ → ℕ) (r : σ → ℝ)
    (α : Box σ D) (m : ℕ) :
    correction A n r α m * unitMonomial A n r α m =
      (A.X (common n D m))⁻¹ * ∏ j, (A.P (n j m) : ℚ) ^ (α j : ℕ) := by
  have he : A.X (common n D m) = A.X (rest n α m) * ∏ j, A.X (n j m) ^ (α j : ℕ) := by
    rw [← rest_add n α m]
    simp only [Base.X, pow_add, ← pow_mul, ← prod_pow_eq_pow_sum, mul_comm (n _ m)]
  simp only [unitMonomial, normalized, correction, div_pow, prod_div_distrib, he]
  rw [← mul_assoc, div_eq_mul_inv, mul_right_comm (A.X _),
    mul_inv_cancel₀ (A.X_pos _).ne', one_mul, mul_inv, div_eq_mul_inv]
  ring

theorem normalized_eval (A : Base) (n : σ → ℕ → ℕ) (r : σ → ℝ)
    {P : ℕ → MvPolynomial σ ℚ} (hdeg : ∀ m, (P m).totalDegree ≤ D) (m : ℕ) :
    (A.X (common n D m))⁻¹ * value A n P m =
      ∑ α : Box σ D, coefficient A n r P α m * unitMonomial A n r α m := by
  rw [value, eval_in_box _ (hdeg m), mul_sum]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [coefficient, mul_assoc, normalization, mul_left_comm]

theorem coefficient_nonzero (A : Base) (n : σ → ℕ → ℕ) (r : σ → ℝ)
    {P : ℕ → MvPolynomial σ ℚ} (hne : ∀ m, P m ≠ 0)
    (hdeg : ∀ m, (P m).totalDegree ≤ D) (m : ℕ) :
    ∃ α : Box σ D, coefficient A n r P α m ≠ 0 := by
  obtain ⟨ν, hν⟩ := MvPolynomial.support_nonempty.mpr (hne m)
  obtain ⟨α, _, rfl⟩ := mem_image.mp (support_in_box (hdeg m) hν)
  exact ⟨α, mul_ne_zero (MvPolynomial.mem_support_iff.mp hν) (correction_ne_zero A n r α m)⟩

end FloorRigidity.General
