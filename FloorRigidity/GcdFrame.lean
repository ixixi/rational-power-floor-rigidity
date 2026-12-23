module

public import FloorRigidity.ScaleBasis
public import FloorRigidity.GcdColumns
public import FloorRigidity.CoefficientSpace

/-! # Independent scales for the gcd estimate

Select a rational basis from the positive limiting rates. Dividing each
basis vector by a common denominator of its coordinate column makes the
coordinates integral. Rounding the resulting rates contributes a nonzero
coefficient of sublinear logarithmic height to each floor variable. -/

@[expose] public section
noncomputable section

namespace FloorRigidity.GcdFrame

open Filter Topology Submodule Finset Adelic
open scoped Classical
attribute [local instance] Base.germAlgebra

variable {σ : Type} [Fintype σ] {r : σ → ℝ}

private theorem clear_den (q : σ → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ w : σ → ℤ, ∀ i, (w i : ℚ) = q i * D := by
  let D := ∏ i, (q i).den
  have h (i : σ) : (q i).den ∣ D := dvd_prod_of_mem (fun j ↦ (q j).den) (mem_univ i)
  choose m hm using h
  refine ⟨D, prod_pos (fun _ _ ↦ Rat.den_pos _), fun i ↦ (q i).num * m i, fun i ↦ ?_⟩
  rw [hm i, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]

private theorem rational_basis (hr : ∀ i, 0 < r i) :
    ∃ (l : ℕ) (b : Fin l → ℝ) (q : σ → Fin l → ℚ),
      LinearIndependent ℚ b ∧ (∀ j, 0 < b j) ∧ ∀ i, ∑ j, q i j • b j = r i := by
  obtain ⟨ι, a, ha, hspan, hi⟩ := exists_linearIndependent' ℚ r
  let _ := Fintype.ofInjective a ha
  let e := (Fintype.equivFin ι).symm
  let b := (r ∘ a) ∘ e
  have h (i : σ) : r i ∈ span ℚ (Set.range b) := by
    rw [show b = (r ∘ a) ∘ e from rfl, e.surjective.range_comp, hspan]
    exact subset_span ⟨i, rfl⟩
  choose q hq using fun i ↦ (mem_span_range_iff_exists_fun ℚ).mp (h i)
  exact ⟨_, b, q, hi.comp e e.injective, fun j ↦ hr (a (e j)), hq⟩

/-- Positive independent scales with integral coordinates for every rate. -/
theorem integral_basis [Nonempty σ] (hr : ∀ i, 0 < r i) :
    ∃ l : ℕ, 0 < l ∧ ∃ (ρ : Fin l → ℝ) (w : σ → Fin l → ℤ),
      LinearIndependent ℚ ρ ∧ (∀ j, 0 < ρ j) ∧ ∀ i, ∑ j, (w i j : ℝ) * ρ j = r i := by
  obtain ⟨l, b, q, hi, hb, hq⟩ := rational_basis hr
  have hl : 0 < l := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    obtain ⟨i⟩ := ‹Nonempty σ›
    exact (hr i).ne (by simpa using hq i)
  choose D hD t ht using fun j ↦ clear_den (fun i ↦ q i j)
  let u : Fin l → ℚˣ := fun j ↦ Units.mk0 (D j : ℚ)⁻¹
    (inv_ne_zero (by exact_mod_cast (hD j).ne'))
  let ρ := u • b
  have he (j) : ρ j = (D j : ℝ)⁻¹ * b j := by
    change u j • b j = _
    rw [Units.smul_def, Rat.smul_def]
    change (((D j : ℚ)⁻¹ : ℚ) : ℝ) * b j = _
    rw [Rat.cast_inv, Rat.cast_natCast]
  refine ⟨l, hl, ρ, fun i j ↦ t j i, hi.units_smul u, fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [he]
    exact mul_pos (inv_pos.mpr (by exact_mod_cast hD j)) (hb j)
  refine (sum_congr rfl fun j _ ↦ ?_).trans (hq i)
  have h : (t j i : ℝ) = (q i j : ℝ) * (D j : ℝ) := by exact_mod_cast ht j i
  rw [h, he, ← mul_assoc, mul_inv_cancel_right₀ (by exact_mod_cast (hD j).ne'), Rat.smul_def]

variable (A : Base) {F : Ultrafilter ℕ} {l : ℕ}

/-- Every inverse power is a nonzero germ. -/
theorem U_ne_zero {τ : Type} (F : Ultrafilter ℕ) (n : τ → ℕ → ℕ) (j : τ) :
    columns F (GcdColumns.U A n) j ≠ 0 := by
  intro hz
  have h : ∀ᶠ m in F.toFilter, GcdColumns.U A n j m = 0 := Germ.coe_eq.mp hz
  obtain ⟨m, hm⟩ := h.exists
  exact inv_ne_zero (A.X_pos (n j m)).ne' hm

private theorem ratio_ne_zero : (A.a : ℚ) / A.b ≠ 0 := by
  simpa only [Base.X, pow_one] using (A.X_pos 1).ne'

def rounded (ρ : Fin l → ℝ) (j : Fin l) (m : ℕ) : ℕ := ⌊ρ j * m⌋₊

def correction (k : ℕ → ℕ) (ρ : Fin l → ℝ) (w : Fin l → ℤ) (m : ℕ) : ℚ :=
  ((A.a : ℚ) / A.b) ^ exponentError k ρ w m

omit [Fintype σ] in
theorem germ_decomposition (F : Ultrafilter ℕ) (k : σ → ℕ → ℕ) (ρ : Fin l → ℝ)
    (i : σ) (w : Fin l → ℤ) :
    (correction A (k i) ρ w : Germ F.toFilter ℚ) *
      (∏ j, columns F (GcdColumns.U A (rounded ρ)) j ^ (-w j)) * columns F (GcdColumns.V A k) i =
        ((fun m ↦ (A.P (k i m) : ℚ)) : Germ F.toFilter ℚ) := by
  have hprod : (∏ j, columns F (GcdColumns.U A (rounded ρ)) j ^ (-w j)) =
      Germ.coeRingHom F.toFilter (∏ j, GcdColumns.U A (rounded ρ) j ^ (-w j)) := by
    rw [map_prod]
    exact prod_congr rfl fun j _ ↦ (Germ.coe_pow _ _).symm
  rw [hprod]
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun m ↦ ?_
  change ((correction A (k i) ρ w) m * (∏ j, GcdColumns.U A (rounded ρ) j ^ (-w j)) m) *
    GcdColumns.V A k i m = _
  rw [prod_apply]
  have h := scale_decomposition (ratio_ne_zero A) (k i) ρ w m
  simp only [zpow_neg, zpow_natCast] at h
  simp only [correction, GcdColumns.U, rounded, Base.X, Pi.pow_apply, zpow_neg, ← h]
  exact mul_div_cancel₀ _ (A.X_pos (k i m)).ne'

/-- Express the integer floors by independent inverse powers, scaled floor
ratios and small coefficients, in the order used by Laurent substitution. -/
theorem exists_frame [Nonempty σ] (hF : F.toFilter ≤ atTop)
    {k : σ → ℕ → ℕ} (hk : ∀ i, Tendsto (fun m ↦ (k i m : ℝ) / m) atTop (𝓝 (r i)))
    (hr : ∀ i, 0 < r i) :
    ∃ l : ℕ, 0 < l ∧ ∃ (n : Fin l → ℕ → ℕ) (ρ : Fin l → ℝ)
      (w : σ → Fin l → ℤ) (c : σ → Germ F.toFilter ℚ),
      LinearIndependent ℚ ρ ∧ (∀ j, 0 < ρ j) ∧
      (∀ j, Tendsto (fun m ↦ (n j m : ℝ) / m) F.toFilter (𝓝 (ρ j))) ∧
      (∀ i, c i ≠ 0) ∧ (∀ i, Coefficient.Low F (c i)) ∧
      ∀ i, c i * (∏ j, columns F (GcdColumns.U A n) j ^ (-w i j)) * columns F (GcdColumns.V A k) i =
        ((fun m ↦ (A.P (k i m) : ℚ)) : Germ F.toFilter ℚ) := by
  obtain ⟨l, hl, ρ, w, hi, hρ, hw⟩ := integral_basis hr
  refine ⟨l, hl, rounded ρ, ρ, w, fun i ↦ correction A (k i) ρ (w i), hi, hρ,
    fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ germ_decomposition A F k ρ i (w i)⟩
  · exact ((tendsto_nat_floor_mul_div_atTop (hρ j).le).comp
      tendsto_natCast_atTop_atTop).mono_left hF
  · intro hz
    have h : ∀ᶠ m in F.toFilter, correction A (k i) ρ (w i) m = 0 := Germ.coe_eq.mp hz
    obtain ⟨m, hm⟩ := h.exists
    exact zpow_ne_zero _ (ratio_ne_zero A) hm
  · refine ⟨_, rfl, (correction_small ((A.a : ℚ) / A.b) (n := k i) (w := w i)
      (fun j ↦ (hρ j).le) ?_).mono_left hF⟩
    rw [hw]
    exact hk i

end FloorRigidity.GcdFrame
