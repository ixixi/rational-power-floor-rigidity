module

public import FloorRigidity.ScaleBoxes
public import Mathlib.Data.Finsupp.Weight

/-! From scale boxes to fixed-scale nonvanishing with moving coefficients.
A single inverse power of X clears all the positive X-exponents. The
coefficient sequences need only be small one at a time, since the possible
exponent vectors form a fixed finite set. -/

@[expose] public section

noncomputable section

namespace FloorRigidity

open Filter Topology Height Finset
open scoped Classical

variable {r : ℕ} {A : Base} {d : Fin r → ℕ} {D : ℕ} {F : Ultrafilter ℕ}

namespace FixedBridge

abbrev Exponents (r : ℕ) := Option (Fin r) →₀ ℕ

/-- All possible monomials, independent of the running index. -/
def supportBox (r D : ℕ) : Finset (Exponents r) :=
  (Finsupp.finite_of_degree_le D).toFinset

@[simp] theorem mem_supportBox {ν : Exponents r} :
    ν ∈ supportBox r D ↔ ν.degree ≤ D :=
  Set.Finite.mem_toFinset _

theorem support_subset {P : MvPolynomial (Option (Fin r)) ℚ} (h : P.totalDegree ≤ D) :
    P.support ⊆ supportBox r D := by
  intro ν hν
  exact mem_supportBox.mpr ((MvPolynomial.le_totalDegree hν).trans h)

def values (A : Base) (d : Fin r → ℕ) (m : ℕ) : Option (Fin r) → ℚ :=
  point (A.X m) (fun j ↦ (⌊A.X m ^ d j⌋ : ℚ))

def monomial (A : Base) (d : Fin r → ℕ) (ν : Exponents r) (m : ℕ) : ℚ :=
  ∏ i, values A d m i ^ ν i

theorem eval_sum (A : Base) (d : Fin r → ℕ) (m : ℕ)
    {P : MvPolynomial (Option (Fin r)) ℚ} (h : P.totalDegree ≤ D) :
    MvPolynomial.eval (values A d m) P =
      ∑ ν : supportBox r D, P.coeff ν.val * monomial A d ν.val m := by
  rw [MvPolynomial.eval_eq', sum_coe_sort (supportBox r D)
    (fun ν ↦ P.coeff ν * monomial A d ν m)]
  refine sum_subset (support_subset h) fun ν _ hν ↦ ?_
  have hz := not_not.mp (mt MvPolynomial.mem_support_iff.mpr hν)
  rw [hz, zero_mul]

/-- The X-exponent of the monomial after writing each floor as X^d V. -/
def scaleDegree (d : Fin r → ℕ) (ν : Exponents r) : ℕ :=
  ν none + ∑ j, d j * ν (some j)

def floorPart (ν : supportBox r D) : Filtration.Box (Fin r) D :=
  fun j ↦ ⟨ν.val (some j),
    Nat.lt_succ_of_le ((Finsupp.le_degree _ _).trans (mem_supportBox.mp ν.property))⟩

def bound (d : Fin r → ℕ) (D : ℕ) : ℕ :=
  (supportBox r D).sup (scaleDegree d)

theorem degree_le (d : Fin r → ℕ) (ν : supportBox r D) :
    scaleDegree d ν.val ≤ bound d D :=
  le_sup ν.property

def residual (d : Fin r → ℕ) (ν : supportBox r D) : Fin (bound d D + 1) :=
  ⟨bound d D - scaleDegree d ν.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

/-- Retaining the floor exponents and the residual scale exponent loses no data. -/
theorem residual_injective (d : Fin r → ℕ) {ν μ : supportBox r D}
    (he : residual d ν = residual d μ) (hf : floorPart ν = floorPart μ) : ν = μ := by
  have hs (j : Fin r) : ν.val (some j) = μ.val (some j) := congrArg Fin.val (congrFun hf j)
  have hd : scaleDegree d ν.val = scaleDegree d μ.val := by
    have hν := degree_le d ν
    have hμ := degree_le d μ
    have h : bound d D - scaleDegree d ν.val = bound d D - scaleDegree d μ.val :=
      congrArg Fin.val he
    omega
  apply Subtype.ext
  ext (_ | j)
  · simp only [scaleDegree, hs, add_left_inj] at hd
    exact hd
  · exact hs j

private theorem X_ne (A : Base) (m : ℕ) : A.X m ≠ 0 := by
  have ha : 0 < A.a := A.b_pos.trans A.larger
  have hb := A.b_pos
  unfold Base.X
  positivity

private theorem X_mul (A : Base) (m n : ℕ) : A.X (m * n) = A.X m ^ n := by
  rw [Base.X, Base.X, pow_mul]

/-- Multiplication by the same inverse power for every monomial puts
each of them into the box with nonnegative scale exponents. -/
theorem scale_monomial (A : Base) (d : Fin r → ℕ) (ν : supportBox r D) (m : ℕ) :
    (A.X m ^ bound d D)⁻¹ * monomial A d ν.val m =
      (A.X (m * (residual d ν : ℕ)))⁻¹ *
        ∏ j, ((A.P (m * d j) : ℚ) / A.X (m * d j)) ^ (floorPart ν j : ℕ) := by
  have hx := X_ne A m
  rw [monomial, Fintype.prod_option, X_mul]
  simp only [floorPart, residual, Base.P, X_mul, values, point, div_pow, prod_div_distrib,
    ← pow_mul, prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ hx (degree_le d ν), scaleDegree, pow_add]
  field_simp

theorem tendsto_mul_div (hF : F.toFilter ≤ atTop) (n : ℕ) :
    Tendsto (fun m : ℕ ↦ ((m * n : ℕ) : ℝ) / m) F.toFilter (𝓝 (n : ℝ)) := by
  apply Tendsto.mono_left _ hF
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [Nat.cast_mul, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

/-- Expression of a box column as the germ of its pointwise evaluation. -/
private theorem columns_germ {ι σ : Type} [Fintype σ] (F : Ultrafilter ℕ)
    (g : ι → ℕ → ℚ) (v : σ → ℕ → ℚ) (D : ℕ) (i : ι) (α : Filtration.Box σ D) :
    Filtration.columns D (Adelic.columns F g) (Adelic.columns F v) (i, α) =
      ((fun m ↦ g i m * ∏ j, v j m ^ (α j : ℕ)) : Germ F.toFilter ℚ) := by
  have he : (fun m ↦ g i m * ∏ j, v j m ^ (α j : ℕ)) =
      g i * ∏ j, v j ^ (α j : ℕ) := by
    ext m
    simp [Finset.prod_apply]
  rw [he]
  change _ = Germ.coeRingHom F.toFilter (g i * ∏ j, v j ^ (α j : ℕ))
  simp only [map_mul, map_prod, map_pow]
  rfl

/-- Fixed-scale rational linear independence before multiplying out the
moving coefficients. The column indices are basis elements and monomials. -/
theorem independent_monomials (boxes : ScaleBoxes A)
    (hd : Function.Injective d) (hpos : ∀ j, 0 < d j)
    (hF : F.toFilter ≤ atTop) {I : Type} [Fintype I] (g : I → ℕ → ℚ)
    (hg : ∀ i, Tendsto (fun m ↦ logHeight₁ (g i m) / (m : ℝ)) F.toFilter (𝓝 0))
    (hli : LinearIndependent ℚ (Adelic.columns F g)) (D : ℕ) :
    LinearIndependent ℚ (fun p : I × supportBox r D ↦
      Adelic.columns F g p.1 * Adelic.columns F (monomial A d) p.2.val) := by
  let κ := Fin (bound d D + 1)
  let e : I × supportBox r D → (I × κ) × Filtration.Box (Fin r) D :=
    fun p ↦ ((p.1, residual d p.2), floorPart p.2)
  have he : Function.Injective e := by
    rintro ⟨i, ν⟩ ⟨j, μ⟩ h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (residual_injective d h.1.2 h.2)
  have hi := boxes F hF g (fun (j : κ) m ↦ m * (j : ℕ)) (fun j m ↦ m * d j)
    (fun (j : κ) ↦ ((j : ℕ) : ℝ)) (fun j ↦ (d j : ℝ)) hg hli
    (fun j ↦ tendsto_mul_div hF _) (fun _ _ h ↦ Fin.ext (Nat.cast_injective h))
    (fun j ↦ tendsto_mul_div hF _) (fun _ _ h ↦ hd (Nat.cast_injective h))
    (fun j ↦ Nat.cast_pos.mpr (hpos j)) D
  let scale : Germ F.toFilter ℚ := ((fun m ↦ (A.X m ^ bound d D)⁻¹) : ℕ → ℚ)
  apply LinearIndependent.of_comp (LinearMap.mul ℚ _ scale)
  convert! hi.comp e he using 1
  funext ⟨i, ν⟩
  simp only [Function.comp_apply, e, LinearMap.mul_apply', columns_germ]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun m ↦ by
    change (A.X m ^ bound d D)⁻¹ * (g i m * monomial A d ν.val m) = _
    rw [mul_left_comm, scale_monomial, ← mul_assoc]

/-- Expand dependent coefficients in an extracted rational basis. Independence
of the products of the basis with the monomials then forces every coefficient
to vanish. -/
theorem coefficients_zero {S R : Type*} [Fintype S] [CommRing R] [Module ℚ R]
    {f v : S → R} {B : Finset S} (hB : Filtration.Extracted f B)
    (hli : LinearIndependent ℚ (fun p : B × S ↦ f p.1.val * v p.2))
    (hs : ∑ j, f j * v j = 0) :
    ∀ j, f j = 0 := by
  have hrep (j : S) : ∃ c : B → ℚ, ∑ i, c i • f i.val = f j := by
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    have hj := hB.mem_span j
    rw [Set.image_eq_range] at hj
    exact hj
  choose c hc using hrep
  have he : ∑ p : B × S, c p.2 p.1 • (f p.1.val * v p.2) = 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Eq.trans (sum_congr rfl fun j _ ↦ ?_) hs
    simp only [← smul_mul_assoc, ← Finset.sum_mul, hc]
  have hz := Fintype.linearIndependent_iff.mp hli (fun p ↦ c p.2 p.1) he
  intro j
  rw [← hc]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [show c j i = 0 from hz (i, j), zero_smul]

/-- If a bounded-degree polynomial sequence evaluates to zero on an ultrafilter,
then all its coefficients vanish there simultaneously. -/
theorem vanishes_on_filter (boxes : ScaleBoxes A)
    (hd : Function.Injective d) (hpos : ∀ j, 0 < d j) (hF : F.toFilter ≤ atTop)
    (P : ℕ → MvPolynomial (Option (Fin r)) ℚ)
    (hdeg : ∀ m, (P m).totalDegree ≤ D)
    (hh : ∀ ν, Tendsto (fun m ↦ logHeight₁ ((P m).coeff ν) / (m : ℝ)) F.toFilter (𝓝 0))
    (hz : ∀ᶠ m in F.toFilter, MvPolynomial.eval (values A d m) (P m) = 0) :
    ∀ᶠ m in F.toFilter, P m = 0 := by
  let c : supportBox r D → ℕ → ℚ := fun ν m ↦ (P m).coeff ν.val
  let v : supportBox r D → ℕ → ℚ := fun ν ↦ monomial A d ν.val
  obtain ⟨B, hB⟩ := Filtration.exists_extracted (Adelic.columns F c)
  have hli := independent_monomials boxes hd hpos hF (fun i : B ↦ c i.val)
    (fun i ↦ hh i.val.val) hB.indep D
  have hs : ∑ ν, Adelic.columns F c ν * Adelic.columns F v ν = 0 := by
    have h : Germ.coeRingHom F.toFilter (∑ ν, c ν * v ν) = 0 := by
      apply Germ.coe_eq.mpr
      filter_upwards [hz] with m hm
      rw [Finset.sum_apply]
      exact (eval_sum A d m (hdeg m)).symm.trans hm
    simp only [map_sum, map_mul] at h
    exact h
  have hall := coefficients_zero (v := Adelic.columns F v) hB hli hs
  have hc : ∀ᶠ m in F.toFilter, ∀ ν : supportBox r D, (P m).coeff ν.val = 0 :=
    eventually_all.mpr fun ν ↦ Germ.coe_eq.mp (hall ν)
  filter_upwards [hc] with m hm
  apply MvPolynomial.ext
  intro ν
  rw [AddMonoidAlgebra.coeff_zero]
  by_cases h : ν ∈ supportBox r D
  · exact hm ⟨ν, h⟩
  · exact not_not.mp (mt (fun hν ↦ support_subset (hdeg m)
      (MvPolynomial.mem_support_iff.mpr hν)) h)

end FixedBridge

/-- Corollary 3.1 in the fixed-scale case, with coefficients depending on
the running index. A hypothetical infinite set of exceptions supports an
ultrafilter at infinity on which the polynomial sequence itself must vanish. -/
theorem ScaleBoxes.fixedNonvanishing (boxes : ScaleBoxes A) (d : Fin r → ℕ) :
    FixedNonvanishing A d := by
  intro hd hpos D P hne hdeg hh
  by_contra h
  obtain ⟨F, hF⟩ := exists_ultrafilter_iff.mpr
    (frequently_iff_neBot.mp (not_eventually.mp h))
  obtain ⟨ht, hz⟩ := le_inf_iff.mp hF
  have he : ∀ᶠ m in F.toFilter, MvPolynomial.eval (FixedBridge.values A d m) (P m) = 0 :=
    (show ∀ᶠ m in F.toFilter, ¬ MvPolynomial.eval (FixedBridge.values A d m) (P m) ≠ 0 from
      le_principal_iff.mp hz).mono fun _ h' ↦ not_not.mp h'
  obtain ⟨m, hm⟩ := (FixedBridge.vanishes_on_filter boxes hd hpos ht P hdeg
    (fun ν ↦ (hh ν).mono_left ht) he).exists
  exact hne m hm

end FloorRigidity
