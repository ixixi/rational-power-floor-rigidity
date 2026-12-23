module

public import FloorRigidity.MixedUpper

/-! Realizing a mixed polynomial as a fixed rational linear combination
of the shifted box at the archimedean place. -/

@[expose] public section
noncomputable section
namespace FloorRigidity.Mixed

open Filter Topology Height Finset Adelic Filtration
open FixedBridge (Exponents supportBox support_subset residual_injective
  scaleDegree degree_le floorPart bound)
open scoped Classical

variable {r D : ℕ} {F : Ultrafilter ℕ} {Q : ℕ → MvPolynomial (Option (Fin r)) ℚ}

private theorem X_mul (A : Base) (m n : ℕ) : A.X (m * n) = A.X m ^ n := by
  rw [Base.X, Base.X, pow_mul]

private theorem floor_ratio_sub (A : Base) (m n : ℕ) :
    (A.P (m * n) : ℚ) / A.X (m * n) - 1 =
      ((⌊A.X m ^ n⌋ : ℚ) - A.X m ^ n) / A.X m ^ n := by
  rw [Base.P, X_mul, sub_div, div_self (pow_ne_zero n (A.X_pos m).ne')]

/-- After scaling, every error variable contributes the shifted floor
ratio with the same residual exponent as in the unshifted computation. -/
theorem scale_errorMonomial (A : Base) (d : Fin r → ℕ) (ν : supportBox r D) (m : ℕ) :
    (A.X m ^ bound d D)⁻¹ * errorMonomial A d ν.val m =
      (A.X (m * (FixedBridge.residual d ν : ℕ)))⁻¹ *
      ∏ j, ((A.P (m * d j) : ℚ) / A.X (m * d j) - 1) ^ (floorPart ν j : ℕ) := by
  have hx := (A.X_pos m).ne'
  rw [errorMonomial, Fintype.prod_option, X_mul]
  simp only [floor_ratio_sub, floorPart, FixedBridge.residual, errors, point, div_pow, prod_div_distrib,
    ← pow_mul, prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ hx (degree_le d ν), scaleDegree, pow_add]
  field_simp

abbrev Index (I : Type) (d : Fin r → ℕ) (D : ℕ) :=
  (I × Fin (bound d D + 1)) × Box (Fin r) D

def columnIndex {I : Type} (d : Fin r → ℕ) (q : I × supportBox r D) : Index I d D :=
  ((q.1, FixedBridge.residual d q.2), floorPart q.2)

theorem columnIndex_injective {I : Type} (d : Fin r → ℕ) :
    Function.Injective (columnIndex (I := I) (D := D) d) := by
  rintro ⟨i, ν⟩ ⟨j, μ⟩ h
  simp only [columnIndex, Prod.mk.injEq] at h
  exact Prod.ext h.1.1 (residual_injective d h.1.2 h.2)

/-- The weight of a scaled error monomial is B minus its X-exponent. -/
theorem columnIndex_weight {I : Type} (d : Fin r → ℕ) (q : I × supportBox r D) :
    weight D (fun u : I × Fin (bound d D + 1) ↦ ((u.2 : ℕ) : ℝ))
      (fun j ↦ (d j : ℝ)) (columnIndex d q) + (q.2.val none : ℝ) = bound d D := by
  simp only [weight, columnIndex, floorPart, FixedBridge.residual]
  have h := Nat.sub_add_cancel (degree_le d q.2)
  norm_cast
  rw [add_assoc, add_comm _ (q.2.val none)]
  simpa only [scaleDegree, mul_comm] using h

/-- Select a leading monomial along the ultrafilter. The maximizing index
can depend on the ultrafilter, and the degree may vary on the full sequence. -/
private theorem leading (hne : ∀ᶠ m in F.toFilter, Q m ≠ 0)
    (hdeg : ∀ m, (Q m).totalDegree ≤ D) :
    ∃ ν : supportBox r D, ∀ᶠ m in F.toFilter, (Q m).coeff ν.val ≠ 0 ∧
      (Q m).degreeOf none = ν.val none := by
  have h : ∀ᶠ m in F.toFilter, ∃ ν : supportBox r D,
      (Q m).coeff ν.val ≠ 0 ∧ (Q m).degreeOf none = ν.val none := by
    filter_upwards [hne] with m hm
    obtain ⟨ν, hν, he⟩ := (Q m).support.exists_mem_eq_sup
      (MvPolynomial.support_nonempty.mpr hm) (fun ν ↦ ν none)
    exact ⟨⟨ν, support_subset (hdeg m) hν⟩, MvPolynomial.mem_support_iff.mp hν,
      (MvPolynomial.degreeOf_eq_sup _ _).trans he⟩
  obtain ⟨ν, hν⟩ := frequently_exists.mp h.frequently
  exact ⟨ν, Ultrafilter.frequently_iff_eventually.mp hν⟩

private theorem extend_sum {ι κ : Type} [Fintype ι] [Fintype κ] {e : ι → κ}
    (he : Function.Injective e) (c : ι → ℚ) (v : κ → ℚ) :
    ∑ i, Function.extend e c (fun _ ↦ 0) i * v i = ∑ j, c j * v (e j) := by
  rw [← sum_subset (subset_univ (univ.image e)) ?_, sum_image he.injOn]
  · exact sum_congr rfl fun j _ ↦ by rw [he.extend_apply]
  · intro i _ hi
    rw [Function.extend_apply' _ _ i (by simpa using hi), zero_mul]

def input (D : ℕ) (Q : ℕ → MvPolynomial (Option (Fin r)) ℚ)
    (ν : supportBox r D) (m : ℕ) : ℚ := (Q m).coeff ν.val

def scaleIndex (d : Fin r → ℕ) (D : ℕ) (j : Fin (bound d D + 1)) (m : ℕ) : ℕ :=
  m * (j : ℕ)

def floorIndex (d : Fin r → ℕ) (j : Fin r) (m : ℕ) : ℕ := m * d j

/-- The scaled polynomial has a rational expansion in the shifted box.
One fixed nonzero coefficient has the weight of a leading monomial. -/
theorem expansion (A : Base) (d : Fin r → ℕ) (hne : ∀ᶠ m in F.toFilter, Q m ≠ 0)
    (hdeg : ∀ m, (Q m).totalDegree ≤ D) {B : Finset (supportBox r D)}
    (hB : Extracted (Adelic.columns F (input D Q)) B) :
    ∃ (c : Index B d D → ℚ) (i : Index B d D), c i ≠ 0 ∧
      ∀ᶠ m in F.toFilter,
        weight D (fun u : B × Fin (bound d D + 1) ↦ ((u.2 : ℕ) : ℝ))
          (fun j ↦ (d j : ℝ)) i + ((Q m).degreeOf none : ℝ) = bound d D ∧
        (A.X m ^ bound d D)⁻¹ * MvPolynomial.eval (errors A d m) (Q m) =
          ∑ j, c j * A.localBox D (fun i : B ↦ input D Q i.val)
            (scaleIndex d D) (floorIndex d) none j m := by
  let g := fun i : B ↦ input D Q i.val
  have hrep (ν : supportBox r D) : ∃ b : B → ℚ,
      ∑ i, b i • Adelic.columns F g i = Adelic.columns F (input D Q) ν := by
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    have h := hB.mem_span ν
    rw [Set.image_eq_range] at h
    exact h
  choose b hb using hrep
  have he : ∀ᶠ m in F.toFilter, ∀ ν : supportBox r D,
      ∑ i, b ν i * g i m = (Q m).coeff ν.val := by
    apply eventually_all.mpr
    intro ν
    have h := hb ν
    rw [← Adelic.combination_germ] at h
    exact Germ.coe_eq.mp h
  obtain ⟨μ, hμ⟩ := leading hne hdeg
  obtain ⟨m, hm, hm'⟩ := (he.and hμ).exists
  have hsum : ∑ i, b μ i * g i m ≠ 0 := (hm μ).trans_ne hm'.1
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hsum
  let e : B × supportBox r D → Index B d D := columnIndex d
  have hinj : Function.Injective e := columnIndex_injective d
  let c := fun q : B × supportBox r D ↦ b q.2 q.1
  refine ⟨Function.extend e c (fun _ ↦ 0), e (i, μ), ?_, ?_⟩
  · rw [hinj.extend_apply]
    exact left_ne_zero_of_mul hi
  · filter_upwards [he, hμ] with t ht htμ
    constructor
    · rw [htμ.2]
      exact columnIndex_weight d (i, μ)
    · rw [eval_error_sum A d t (hdeg t), Finset.mul_sum,
        extend_sum hinj c (fun j ↦ A.localBox D g (scaleIndex d D) (floorIndex d) none j t),
        Fintype.sum_prod_type, Finset.sum_comm]
      refine sum_congr rfl fun ν _ ↦ ?_
      rw [← ht ν, mul_left_comm, scale_errorMonomial, sum_mul]
      refine sum_congr rfl fun l _ ↦ ?_
      simp [c, e, columnIndex, Base.localBox, Base.box, scaleIndex, floorIndex, mul_assoc]

end FloorRigidity.Mixed
