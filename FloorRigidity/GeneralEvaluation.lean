module

public import FloorRigidity.GeneralBox
public import FloorRigidity.LocalSize

/-! Uniform nonvanishing and the lower bound at a fixed finite place for
moving polynomials in floors with distinct limiting exponents. -/

@[expose] public section

noncomputable section

namespace FloorRigidity.General

open Filter Topology Height Finset Filtration Adelic Real
open scoped Classical

variable {σ : Type} [Fintype σ] [DecidableEq σ] {D : ℕ} {F : Ultrafilter ℕ}
  {r : σ → ℝ} {n : σ → ℕ → ℕ} {P : ℕ → MvPolynomial σ ℚ}

/-- A basis of coefficient germs provides fixed rational coefficients valid
simultaneously for all the monomials on a set in the ultrafilter. -/
private theorem representation {ι : Type} [Fintype ι] {B : Finset ι} {c : ι → ℕ → ℚ}
    (hB : Extracted (Adelic.columns F c) B) :
    ∃ b : ι → B → ℚ, ∀ᶠ m in F.toFilter, ∀ α, ∑ i, b α i * c i.val m = c α m := by
  have hrep (α : ι) : ∃ b : B → ℚ,
      ∑ i, b i • Adelic.columns F (fun i : B ↦ c i.val) i = Adelic.columns F c α := by
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    have h := hB.mem_span α
    rw [Set.image_eq_range] at h
    exact h
  choose b hb using hrep
  refine ⟨b, eventually_all.mpr fun α ↦ ?_⟩
  have h := hb α
  rw [← Adelic.combination_germ] at h
  exact Germ.coe_eq.mp h

abbrev Index (I : Type) (r : σ → ℝ) (D : ℕ) :=
  (I × rates r D) × Box σ D

def regular (A : Base) (n : σ → ℕ → ℕ) (r : σ → ℝ) (D : ℕ)
    {I : Type} (g : I → ℕ → ℚ) : Index I r D → ℕ → ℚ :=
  Base.box D (fun i : I × rates r D ↦ fun m ↦ g i.1 m * (A.X (representative i.2 m))⁻¹)
    (normalized A n)

variable (A : Base)

/-- The combination realizing the normalized evaluation has a nonzero
coefficient exactly at the common weight. The basis indices may vary with
the ultrafilter, but they are fixed along it. -/
theorem expansion (n : σ → ℕ → ℕ) (r : σ → ℝ) (hne : ∀ m, P m ≠ 0)
    (hdeg : ∀ m, (P m).totalDegree ≤ D) {B : Finset (Box σ D)}
    (hB : Extracted (Adelic.columns F (coefficient A n r P)) B) :
    ∃ c : Index B r D → ℚ, (∃ i, c i ≠ 0 ∧
      weight D (fun j : B × rates r D ↦ j.2.val) r i = commonRate r D) ∧
      ∀ᶠ m in F.toFilter, (A.X (common n D m))⁻¹ * value A n P m =
        ∑ i, c i * regular A n r D (fun j : B ↦ coefficient A n r P j.val) i m := by
  obtain ⟨b, hb⟩ := representation hB
  let c : Index B r D → ℚ := fun i ↦
    if i.1.2 = groupIndex r i.2 then b i.2 i.1.1 else 0
  refine ⟨c, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hb.exists
    obtain ⟨α, hα⟩ := coefficient_nonzero A n r hne hdeg m
    rw [← hm α] at hα
    obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hα
    exact ⟨((i, groupIndex r α), α), by simpa [c] using left_ne_zero_of_mul hi,
      restRate_add r α⟩
  · filter_upwards [hb] with m hm
    rw [normalized_eval A n r hdeg m, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun α _ ↦ ?_
    rw [← hm α, sum_mul, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_eq_single (groupIndex r α)]
    · simp [c, regular, Base.box, unitMonomial, mul_assoc]
    · intro u hu
      simp [c, hu]

private theorem nonzero_combination {ι : Type} [Fintype ι] {z : ι → ℕ → ℚ}
    (hz : LinearIndependent ℚ (Adelic.columns F z)) {c : ι → ℚ} {i : ι} (hi : c i ≠ 0) :
    ∀ᶠ m in F.toFilter, ∑ j, c j * z j m ≠ 0 := by
  apply Ultrafilter.frequently_iff_eventually.mp
  intro h
  have he : ((fun m ↦ ∑ j, c j * z j m : ℕ → ℚ) : Germ F.toFilter ℚ) = 0 :=
    Germ.coe_eq.mpr (h.mono fun _ hm ↦ not_not.mp hm)
  rw [Adelic.combination_germ] at he
  exact hi (Fintype.linearIndependent_iff.mp hz c he i)

/-- The same expansion supplies nonvanishing and the local lower bound.
No integrality is needed for the latter. -/
theorem on_filter (hF : F.toFilter ≤ atTop)
    (hn : ∀ j, Tendsto (fun m ↦ (n j m : ℝ) / m) F.toFilter (𝓝 (r j)))
    (hinj : Function.Injective r) (hr : ∀ j, 0 < r j)
    (hne : ∀ m, P m ≠ 0) (hdeg : ∀ m, (P m).totalDegree ≤ D)
    (hh : ∀ ν, Tendsto (fun m ↦ logHeight₁ ((P m).coeff ν) / (m : ℝ)) F.toFilter (𝓝 0)) :
    (∀ᶠ m in F.toFilter, value A n P m ≠ 0) ∧
    ∀ p : Nat.Primes, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m in F.toFilter, -ε * m ≤ log (av (some p) (value A n P m)) := by
  obtain ⟨B, hB⟩ := exists_extracted
    (Adelic.columns F (coefficient (D := D) A n r P))
  let g : B → ℕ → ℚ := fun i ↦ coefficient A n r P i.val
  have hg (i : B) : Tendsto (fun m ↦ logHeight₁ (g i m) / (m : ℝ)) F.toFilter (𝓝 0) :=
    coefficient_tendsto A hF hn hr hh i.val
  have hi : LinearIndependent ℚ (Adelic.columns F g) := hB.indep
  have hrep := representative_tendsto (D := D) hF hr
  have hli : LinearIndependent ℚ (Adelic.columns F (regular A n r D g)) := by
    rw [regular, Base.box_columns]
    exact A.scaleBoxes F hF g representative n Subtype.val r hg hi hrep Subtype.val_injective
      hn hinj hr D
  obtain ⟨c, ⟨i, hci, hiw⟩, he⟩ := expansion A n r hne hdeg hB
  have hval : ∀ᶠ m in F.toFilter, value A n P m ≠ 0 := by
    filter_upwards [he, nonzero_combination hli hci] with m hm hsum
    exact right_ne_zero_of_mul (hm ▸ hsum : (A.X (common n D m))⁻¹ * value A n P m ≠ 0)
  refine ⟨hval, ?_⟩
  intro p ε hε
  have hlo := A.localBox_lower hF hg hi hrep Subtype.val_injective hn hinj hr D
    (some p) hci (half_pos hε)
  have hx := A.invX_bound (some p) hF (common_tendsto hn D) _ (half_pos hε)
  have heq : A.localBox D g (representative (D := D) (r := r)) n (some p) =
      regular A n r D g := by
    simp [Base.localBox, regular]
    rfl
  rw [heq, hiw] at hlo
  filter_upwards [he, hval, hlo, hx] with m hm hv h₁ h₂
  have hx0 := inv_ne_zero (A.X_pos (common n D m)).ne'
  change (A.X (common n D m))⁻¹ * value A n P m = ∑ j, c j * regular A n r D g j m at hm
  rw [← hm, map_mul, log_mul ((av _).ne_zero hx0) ((av _).ne_zero hv)] at h₁
  linarith only [h₁, h₂ hx0]

/-- Corollary 3.1 for rational polynomials in the general integer parts.
The variables have distinct positive growth rates. No independence of
those rates over the rationals is required. -/
theorem eventual_nonvanishing
    (hn : ∀ j, Tendsto (fun m ↦ (n j m : ℝ) / m) atTop (𝓝 (r j)))
    (hinj : Function.Injective r) (hr : ∀ j, 0 < r j)
    (hne : ∀ m, P m ≠ 0) (hdeg : ∀ m, (P m).totalDegree ≤ D)
    (hh : ∀ ν, Tendsto (fun m ↦ logHeight₁ ((P m).coeff ν) / (m : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ m in atTop, MvPolynomial.eval (fun j ↦ (A.P (n j m) : ℚ)) (P m) ≠ 0 := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro F hF
  exact (on_filter A hF (fun j ↦ (hn j).mono_left hF) hinj hr hne hdeg
    (fun ν ↦ (hh ν).mono_left hF)).1

theorem finite_lower
    (hn : ∀ j, Tendsto (fun m ↦ (n j m : ℝ) / m) atTop (𝓝 (r j)))
    (hinj : Function.Injective r) (hr : ∀ j, 0 < r j)
    (hne : ∀ m, P m ≠ 0) (hdeg : ∀ m, (P m).totalDegree ≤ D)
    (hh : ∀ ν, Tendsto (fun m ↦ logHeight₁ ((P m).coeff ν) / (m : ℝ)) atTop (𝓝 0))
    (p : Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, -ε * m ≤ log (av (some p) (value A n P m)) := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro F hF
  exact (on_filter A hF (fun j ↦ (hn j).mono_left hF) hinj hr hne hdeg
    (fun ν ↦ (hh ν).mono_left hF)).2 p ε hε

/-- Convert the integer polynomial to the rational one used in the
nonvanishing and local size estimates. -/
def rationalize (Q : ℕ → MvPolynomial σ ℤ) (m : ℕ) : MvPolynomial σ ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ) (Q m)

omit [Fintype σ] [DecidableEq σ] in
private theorem rationalize_value (n : σ → ℕ → ℕ) (Q : ℕ → MvPolynomial σ ℤ) (m : ℕ) :
    value A n (rationalize Q) m = (MvPolynomial.eval (fun j ↦ A.P (n j m)) (Q m) : ℤ) := by
  rw [value, rationalize, MvPolynomial.eval_map]
  exact (MvPolynomial.eval₂_comp (Int.castRingHom ℚ) (fun j ↦ A.P (n j m)) (Q m)).symm

private theorem log_av_int (p : Nat.Primes) {z : ℤ} (hz : z ≠ 0) :
    log (av (some p) (z : ℚ)) = -(padicValInt p.val z : ℝ) * log (p.val : ℝ) := by
  rw [av_some, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hz : (z : ℚ) ≠ 0),
    padicValRat.of_int, Rat.cast_zpow, Rat.cast_natCast, log_zpow, Int.cast_neg, Int.cast_natCast]

/-- For every fixed prime, the valuation of a nonzero moving integral
polynomial in the floors is sublinear in the common parameter. -/
theorem valuation_tendsto
    (hn : ∀ j, Tendsto (fun m ↦ (n j m : ℝ) / m) atTop (𝓝 (r j)))
    (hinj : Function.Injective r) (hr : ∀ j, 0 < r j)
    {Q : ℕ → MvPolynomial σ ℤ}
    (hne : ∀ m, Q m ≠ 0) (hdeg : ∀ m, (Q m).totalDegree ≤ D)
    (hh : ∀ ν, Tendsto (fun m ↦ logHeight₁ (((Q m).coeff ν : ℤ) : ℚ) / (m : ℝ)) atTop (𝓝 0))
    (p : Nat.Primes) :
    Tendsto (fun m ↦ (padicValInt p.val (MvPolynomial.eval (fun j ↦ A.P (n j m))
      (Q m)) : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
  have hcast : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hne' (m : ℕ) : rationalize Q m ≠ 0 := by
    rw [rationalize, ← map_zero (MvPolynomial.map (Int.castRingHom ℚ))]
    exact (MvPolynomial.map_injective _ hcast).ne (hne m)
  have hdeg' (m : ℕ) : (rationalize Q m).totalDegree ≤ D := by
    rw [rationalize, MvPolynomial.totalDegree_eq, MvPolynomial.support_map_of_injective _ hcast]
    simpa only [MvPolynomial.totalDegree_eq] using hdeg m
  have hh' (ν : σ →₀ ℕ) :
      Tendsto (fun m ↦ logHeight₁ ((rationalize Q m).coeff ν) / (m : ℝ)) atTop (𝓝 0) := by
    simp only [rationalize, MvPolynomial.coeff_map]
    exact hh ν
  have hnz : ∀ᶠ m in atTop, value A n (rationalize Q) m ≠ 0 :=
    eventual_nonvanishing A hn hinj hr hne' hdeg' hh'
  refine tendsto_order.mpr ⟨fun ε hε ↦ Eventually.of_forall fun m ↦
    hε.trans_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), ?_⟩
  intro ε hε
  have hp : 0 < log (p.val : ℝ) := log_pos (by exact_mod_cast p.property.one_lt)
  have hlo := finite_lower A hn hinj hr hne' hdeg' hh' p (mul_pos (half_pos hε) hp)
  filter_upwards [hnz, hlo, eventually_gt_atTop 0] with m hm hlow hpos
  rw [rationalize_value, Ne, Int.cast_eq_zero] at hm
  rw [rationalize_value, log_av_int p hm] at hlow
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hpos
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [div_le_iff₀ hm']
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith only [hlow]

end FloorRigidity.General
