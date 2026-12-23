module

public import FloorRigidity.RelationsShift
public import FloorRigidity.BasisEstimate

/-! # Monomial columns in the space of germs -/

@[expose] public section

noncomputable section
namespace FloorRigidity.Relation

open Finset Filter MvPolynomial Submodule Adelic
open scoped nonZeroDivisors

abbrev Label (J s : ℕ) := Fin s × Exp J

def rows (J s M : ℕ) [Weights J] : Finset (Label J s) := univ ×ˢ window J M

variable {A : Base} {J M s : ℕ} [Weights J] {F : Ultrafilter ℕ} {u : ℕ → Fin s → ℤ} {k : ℤ}
    {B : Finset (Label J s)} {T : Set ℕ}

theorem mem_rows {x : Label J s} : x ∈ rows J s M ↔ wt x.2 ≤ M := by
  simp [rows, mem_window]

def col (A : Base) (u : ℕ → Fin s → ℤ) (k : ℤ) (x : Label J s) (m : ℕ) : ℚ :=
  (u m x.1 : ℚ) * evalZ (original J (A.X m)) (shift J (-k) (monomial x.2 1))

/-- Outside the finite window the list is extended by zero to allow a
common label type for all cutoffs. -/
def data (A : Base) (J M : ℕ) [Weights J] (u : ℕ → Fin s → ℤ) (k : ℤ) (x : Label J s) : ℕ → ℚ :=
  if x ∈ rows J s M then col A u k x else 0

theorem data_eq {x : Label J s} (hx : x ∈ rows J s M) :
    data A J M u k x = col A u k x := ite_eq_left hx

theorem columns_data_eq {x : Label J s} (hx : x ∈ rows J s M) :
    columns F (data A J M u k) x = columns F (col A u k) x := by
  simp only [columns, data_eq hx]

theorem columns_data_zero {x : Label J s} (hx : x ∉ rows J s M) :
    columns F (data A J M u k) x = 0 := by
  unfold columns
  rw [data, ite_eq_right hx]
  rfl

def row (F : Ultrafilter ℕ) (A : Base) (u : ℕ → Fin s → ℤ) (k : ℤ) (i : Fin s)
    (P : Form J) : Germ F.toFilter ℚ :=
  Germ.coeRingHom F.toFilter (fun m ↦ (u m i : ℚ) *
    evalZ (original J (A.X m)) (shift J (-k) P))

theorem row_eq (F : Ultrafilter ℕ) (A : Base) (u : ℕ → Fin s → ℤ) (k : ℤ) (i : Fin s)
    {P : Form J} (h : Fits P M) :
    row F A u k i P =
      ∑ a ∈ window J M, P.coeff a • columns F (data A J M u k) (i, a) := by
  have he (a : Exp J) (ha : a ∈ window J M) :
      P.coeff a • columns F (data A J M u k) (i, a) =
      Germ.coeRingHom F.toFilter (P.coeff a • col A u k (i, a)) := by
    rw [columns_data_eq (show (i,a) ∈ rows J s M from mem_product.mpr ⟨mem_univ i, ha⟩)]
    rfl
  rw [sum_congr rfl he, ← map_sum, row]
  apply congrArg (Germ.coeRingHom _)
  funext m
  rw [Finset.sum_apply]
  conv_lhs => rw [as_window_sum h]
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hp : (monomial a (P.coeff a) : Form J) = C (P.coeff a) * monomial a 1 := by
    rw [C_mul_monomial, mul_one]
  rw [hp, map_mul, shift_C, map_mul]
  simp only [Pi.smul_apply, zsmul_eq_mul, col]
  have hc : evalZ (original J (A.X m)) (C (P.coeff a)) = (P.coeff a : ℚ) :=
    eval₂Hom_C _ _ _
  rw [hc]
  ring

theorem rows_eq (F : Ultrafilter ℕ) (A : Base) (u : ℕ → Fin s → ℤ) (k : ℤ)
    {P : Fin s → Form J} (h : ∀ i, Fits (P i) M) :
    (∑ x ∈ rows J s M, (P x.1).coeff x.2 • columns F (data A J M u k) x) =
      Germ.coeRingHom F.toFilter (fun m ↦ weighted (fun i ↦ shift J (-k) (P i))
        (u m) (original J (A.X m))) := by
  rw [rows, Finset.sum_product]
  simp_rw [← row_eq F A u k _ (h _)]
  unfold row
  rw [← map_sum]
  apply congrArg (Germ.coeRingHom _)
  funext m
  rw [Finset.sum_apply]
  rfl

theorem span_data_le (F : Ultrafilter ℕ) (A : Base) (J M : ℕ) [Weights J] (u : ℕ → Fin s → ℤ)
    (k l : ℤ) :
    span ℚ (Set.range (columns F (data A J M u k))) ≤
      span ℚ (Set.range (columns F (data A J M u l))) := by
  apply span_le.mpr
  rintro _ ⟨⟨i, a⟩, rfl⟩
  by_cases hx : (i, a) ∈ rows J s M
  · rw [columns_data_eq hx]
    let P := shift J l (shift J (-k) (monomial a 1))
    have hp : Fits P M :=
      (((fits_monomial a 1).mono (mem_rows.mp hx)).shifted (-k)).shifted l
    have he : columns F (col A u k) (i,a) = row F A u l i P := by
      unfold row P
      simp only [shift_add, neg_add_cancel_left]
      rfl
    rw [he, row_eq F A u l i hp]
    apply Submodule.sum_mem
    intro b _
    rw [← Int.cast_smul_eq_zsmul ℚ]
    exact Submodule.smul_mem _ _ (subset_span (Set.mem_range_self _))
  · rw [columns_data_zero hx]
    exact zero_mem _

theorem span_data_eq (F : Ultrafilter ℕ) (A : Base) (J M : ℕ) [Weights J] (u : ℕ → Fin s → ℤ)
    (k l : ℤ) :
    span ℚ (Set.range (columns F (data A J M u k))) =
      span ℚ (Set.range (columns F (data A J M u l))) :=
  le_antisymm (span_data_le F A J M u k l) (span_data_le F A J M u l k)

def ofCoeffs (M : ℕ) (c : Label J s → ℤ) (i : Fin s) : Form J :=
  ∑ a ∈ window J M, monomial a (c (i, a))

theorem coeff_ofCoeffs (c : Label J s → ℤ) {x : Label J s} (hx : x ∈ rows J s M) :
    (ofCoeffs M c x.1).coeff x.2 = c x := by
  simp [ofCoeffs, coeff_monomial, (mem_product.mp hx).2]

theorem fits_ofCoeffs (M : ℕ) (c : Label J s → ℤ) (i : Fin s) : Fits (ofCoeffs M c i) M :=
  fits_sum _ _ fun a ha ↦ (fits_monomial a _).mono (mem_window.mp ha)

/-- The only linear relations on the retained labels come from polynomial
relations with zero coefficients on the deleted labels. -/
theorem independent_of_zeros (hF : F.toFilter ≤ atTop) (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hB : B ⊆ rows J s M)
    (hzero : ∀ P : Fin s → Form J, (∀ i, Fits (P i) M) →
      (∀ x ∈ rows J s M, x ∉ B → (P x.1).coeff x.2 = 0) →
      {m ∈ T | weighted (fun i ↦ shift J (-k) (P i)) (u m) (original J (A.X m)) = 0}.Infinite →
      ∀ i, P i = 0) :
    LinearIndepOn ℚ (columns F (data A J M u k)) (B : Set _) := by
  suffices h : LinearIndepOn ℤ (columns F (data A J M u k)) (B : Set _) from
    LinearIndependent.localization ℚ ℤ⁰ h
  rw [linearIndepOn_finset_iff]
  intro c hc x hx
  let d (y : Label J s) := if y ∈ B then c y else 0
  let P := ofCoeffs M d
  have hP := fits_ofCoeffs M d
  have hsum := rows_eq F A u k hP
  have hr : (∑ y ∈ rows J s M, (P y.1).coeff y.2 • columns F (data A J M u k) y) = 0 := by
    rw [← hc]
    refine (sum_subset hB ?_).symm.trans (sum_congr rfl ?_)
    · intro y hy hn
      rw [show (P y.1).coeff y.2 = d y from coeff_ofCoeffs d hy, show d y = 0 from ite_eq_right hn,
        zero_smul]
    · intro y hy
      rw [show (P y.1).coeff y.2 = d y from coeff_ofCoeffs d (hB hy), show d y = c y from ite_eq_left hy]
  have hev : ∀ᶠ m in F.toFilter,
      weighted (fun i ↦ shift J (-k) (P i)) (u m) (original J (A.X m)) = 0 :=
    Germ.coe_eq.mp (hsum.symm.trans hr)
  have hz := hzero P hP (fun y hy hn ↦ (coeff_ofCoeffs d hy).trans (ite_eq_right hn))
    (Nat.frequently_atTop_iff_infinite.mp ((hT.and hev).frequently.filter_mono hF))
  rw [← show d x = c x from ite_eq_left hx, ← coeff_ofCoeffs d (hB hx)]
  change (P x.1).coeff x.2 = 0
  simp [hz]

end FloorRigidity.Relation
