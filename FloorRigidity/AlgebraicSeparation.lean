module

public import FloorRigidity.GcdColumnsEval
public import FloorRigidity.GcdTransform
public import FloorRigidity.GcdFrame
public import FloorRigidity.CoefficientSpace
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! # Algebraic separation of the inverse powers and floors

We work in a field of germs. The base field consists of all germs of
sublinear logarithmic height. After adjoining the inverse powers, passing
from the floor ratios to the floors is an invertible diagonal scaling. -/

@[expose] public section
noncomputable section
namespace FloorRigidity

open Filter Topology Height Finset MvPolynomial Submodule Adelic GcdColumns
open scoped Classical
attribute [local instance] Base.germAlgebra

namespace Coefficient

variable {F : Ultrafilter ℕ}

theorem Low.inv {x : Germ F.toFilter ℚ} (hx : Low F x) : Low F x⁻¹ := by
  obtain ⟨f, rfl, h⟩ := hx
  exact ⟨f⁻¹, Germ.coe_inv f, by simpa only [Pi.inv_apply, logHeight₁_inv] using h⟩

/-- The field of small-height coefficients contains every field generated
over the rationals by a finite family of such coefficients. -/
def field (F : Ultrafilter ℕ) (hF : F.toFilter ≤ atTop) :
    IntermediateField ℚ (Germ F.toFilter ℚ) :=
  ⟨algebra F hF, fun _ hx ↦ Low.inv hx⟩

@[simp] theorem mem_field {hF : F.toFilter ≤ atTop} {x : Germ F.toFilter ℚ} :
    x ∈ field F hF ↔ Low F x := Iff.rfl

end Coefficient

namespace AlgebraicSeparation

section Normalization

variable {τ σ K L : Type*} [Field K] [Field L] [Algebra K L]
    {U : τ → L} {V T : σ → L}

private theorem scale (hV : AlgebraicIndependent K V) {b : σ → K} (hb : ∀ i, b i ≠ 0)
    [Fintype σ] :
    AlgebraicIndependent K (fun i ↦ algebraMap K L (b i) * V i) := by
  let u : Empty → L := Empty.elim
  have hi : AlgebraicIndependent K (Sum.elim u V) := by
    refine (algebraicIndependent_equiv' (Equiv.emptySum Empty σ) ?_).mpr hV
    funext i
    cases i
    · contradiction
    · rfl
  let w : σ → Empty → ℤ := fun _ _ ↦ 0
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra hne
  apply GcdTransform.transform_ne_zero w hb hne
  apply algebraicIndependent_iff.mp hi
  rw [GcdTransform.aeval_transform w b p (U := u) (fun i ↦ i.elim) V]
  simpa using hp

private theorem sum_iff :
    AlgebraicIndependent K (Sum.elim U V) ↔ AlgebraicIndependent K U ∧
      AlgebraicIndependent (IntermediateField.adjoin K (Set.range U)) V := by
  have h : Sum.elim V U ∘ (Equiv.sumComm τ σ) = Sum.elim U V := by
    funext i
    cases i <;> rfl
  rw [algebraicIndependent_equiv' _ h, AlgebraicIndependent.sumElim_iff,
    IntermediateField.algebraicIndependent_adjoin_iff]

/-- Clearing arbitrary signed powers of the independent coordinates changes
none of the algebraic independence assertions. -/
theorem normalize [Fintype τ] [Fintype σ]
    (hi : AlgebraicIndependent K (Sum.elim U V))
    (w : σ → τ → ℤ) {c : σ → K} (hc : ∀ i, c i ≠ 0)
    (he : ∀ i, algebraMap K L (c i) * (∏ j, U j ^ (-w i j)) * V i = T i) :
    AlgebraicIndependent K (Sum.elim U T) := by
  obtain ⟨hU, hV⟩ := sum_iff.mp hi
  refine sum_iff.mpr ⟨hU, ?_⟩
  let B := IntermediateField.adjoin K (Set.range U)
  have hm (j) : U j ∈ B := IntermediateField.subset_adjoin K _ (Set.mem_range_self j)
  let b : σ → B := fun i ↦ ⟨algebraMap K L (c i) * ∏ j, U j ^ (-w i j),
    B.mul_mem (B.algebraMap_mem (c i)) (B.prod_mem fun j _ ↦ B.toSubfield.zpow_mem (hm j) _)⟩
  have hb (i) : b i ≠ 0 := by
    apply mt (congrArg (algebraMap B L))
    rw [map_zero]
    exact mul_ne_zero ((map_ne_zero (algebraMap K L)).mpr (hc i))
      (prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero _ (hU.ne_zero j))
  rw [← show (fun i ↦ algebraMap B L (b i) * V i) = T from funext he]
  exact scale hV hb

end Normalization

variable {F : Ultrafilter ℕ} {τ σ : Type}

private theorem independent_iff_mem {x : σ → Germ F.toFilter ℚ}
    (B : IntermediateField ℚ (Germ F.toFilter ℚ)) :
    AlgebraicIndependent B x ↔
      ∀ p : MvPolynomial σ (Germ F.toFilter ℚ), (∀ a, p.coeff a ∈ B) →
        p ≠ 0 → eval x p ≠ 0 := by
  let f := algebraMap B (Germ F.toFilter ℚ)
  rw [algebraicIndependent_iff]
  constructor
  · intro hi p hp hne hz
    have hm : p ∈ Set.range (MvPolynomial.map f) := by
      apply mem_range_map_iff_coeffs_subset.mpr
      intro c hc
      obtain ⟨a, _, rfl⟩ := mem_coeffs_iff.mp hc
      exact ⟨⟨p.coeff a, hp a⟩, rfl⟩
    obtain ⟨q, rfl⟩ := hm
    rw [eval_map] at hz
    exact hne ((congrArg (MvPolynomial.map f) (hi q hz)).trans (map_zero _))
  · intro hi q hz
    have hc (a) : (MvPolynomial.map f q).coeff a ∈ B := by
      rw [coeff_map]
      exact (q.coeff a).property
    by_contra hne
    apply hi _ hc (fun h ↦ hne (MvPolynomial.map_injective f f.injective (h.trans (map_zero _).symm)))
    rw [eval_map]
    exact hz

/-- The field formulation is equivalent to testing ordinary polynomials
whose coefficients are arbitrary small-height germs. -/
theorem independent_iff {x : σ → Germ F.toFilter ℚ} (hF : F.toFilter ≤ atTop) :
    AlgebraicIndependent (Coefficient.field F hF) x ↔
      ∀ p : MvPolynomial σ (Germ F.toFilter ℚ), (∀ a, Coefficient.Low F (p.coeff a)) →
        p ≠ 0 → eval x p ≠ 0 :=
  independent_iff_mem (Coefficient.field F hF)

/-- In particular the separation holds over the field generated by any
specified family of small-height germs. -/
theorem over_adjoin {x : σ → Germ F.toFilter ℚ} {hF : F.toFilter ≤ atTop}
    (hx : AlgebraicIndependent (Coefficient.field F hF) x)
    {ι : Type*} {z : ι → Germ F.toFilter ℚ} (hz : ∀ i, Coefficient.Low F (z i)) :
    AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range z)) x := by
  have h : IntermediateField.adjoin ℚ (Set.range z) ≤ Coefficient.field F hF := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact hz i
  exact (independent_iff_mem _).mpr fun p hp ↦ (independent_iff hF).mp hx p fun a ↦ h (hp a)

variable [Fintype τ] [Fintype σ] (A : Base)
    {n : τ → ℕ → ℕ} {k : σ → ℕ → ℕ} {ρ : τ → ℝ} {r : σ → ℝ}

/-- Separation of the inverse powers and the normalized floor ratios. -/
theorem ratios (hF : F.toFilter ≤ atTop)
    (hn : ∀ i, Tendsto (fun m ↦ (n i m : ℝ) / m) F.toFilter (𝓝 (ρ i)))
    (hρ : LinearIndependent ℚ ρ)
    (hk : ∀ i, Tendsto (fun m ↦ (k i m : ℝ) / m) F.toFilter (𝓝 (r i)))
    (hki : Function.Injective r) (hr : ∀ i, 0 < r i) :
    AlgebraicIndependent (Coefficient.field F hF)
      (Sum.elim (columns F (GcdColumns.U A n)) (columns F (GcdColumns.V A k))) := by
  have he : Sum.elim (columns F (GcdColumns.U A n)) (columns F (GcdColumns.V A k)) =
      columns F (GcdColumns.point A n k) := by funext i; cases i <;> rfl
  rw [he, independent_iff]
  intro p hp hne hz
  let c : ↥p.support → Germ F.toFilter ℚ := fun i ↦ p.coeff i.val
  obtain ⟨I, a, ha, hs, hi⟩ := exists_linearIndependent' ℚ c
  let _ := Fintype.ofInjective a ha
  have h (i : I) : Coefficient.Low F ((c ∘ a) i) := hp (a i).val
  unfold Coefficient.Low at h
  choose g hg ht using h
  have hgc : columns F g = c ∘ a := funext hg
  have hi' := regular_independent A hF ht (hgc.symm ▸ hi) hn hρ hk hki hr p.totalDegree
  apply hne
  refine eq_zero_of_eval_eq_zero hi' le_rfl (fun b ↦ ?_) hz
  rw [hgc, hs]
  by_cases hb : p.coeff b = 0
  · rw [hb]
    exact zero_mem _
  exact subset_span ⟨⟨b, mem_support_iff.mpr hb⟩, rfl⟩

/-- Separation of the inverse powers and the integer floors, for any
normalization with nonzero small-height correction factors. -/
theorem floors (hF : F.toFilter ≤ atTop)
    (hn : ∀ i, Tendsto (fun m ↦ (n i m : ℝ) / m) F.toFilter (𝓝 (ρ i)))
    (hρ : LinearIndependent ℚ ρ)
    (hk : ∀ i, Tendsto (fun m ↦ (k i m : ℝ) / m) F.toFilter (𝓝 (r i)))
    (hki : Function.Injective r) (hr : ∀ i, 0 < r i)
    (w : σ → τ → ℤ) {c : σ → Germ F.toFilter ℚ}
    (hc : ∀ i, c i ≠ 0) (hl : ∀ i, Coefficient.Low F (c i))
    (he : ∀ i, c i * (∏ j, columns F (GcdColumns.U A n) j ^ (-w i j)) * columns F (GcdColumns.V A k) i =
        ((fun m ↦ (A.P (k i m) : ℚ)) : Germ F.toFilter ℚ)) :
    AlgebraicIndependent (Coefficient.field F hF)
      (Sum.elim (columns F (GcdColumns.U A n))
        (fun i ↦ ((fun m ↦ (A.P (k i m) : ℚ)) : Germ F.toFilter ℚ))) :=
  normalize (ratios A hF hn hρ hk hki hr) w (c := fun i ↦ ⟨c i, hl i⟩)
    (fun i h ↦ hc i (congrArg Subtype.val h)) he

/-- Theorem 2.2 with the independent scales and their normalization
constructed from the distinct positive limiting rates. -/
theorem exists_scales [Nonempty σ] (hF : F.toFilter ≤ atTop)
    (hk : ∀ i, Tendsto (fun m ↦ (k i m : ℝ) / m) atTop (𝓝 (r i)))
    (hki : Function.Injective r) (hr : ∀ i, 0 < r i) :
    ∃ l : ℕ, 0 < l ∧ ∃ (n : Fin l → ℕ → ℕ) (ρ : Fin l → ℝ),
      LinearIndependent ℚ ρ ∧ (∀ j, 0 < ρ j) ∧
      (∀ j, Tendsto (fun m ↦ (n j m : ℝ) / m) F.toFilter (𝓝 (ρ j))) ∧
      AlgebraicIndependent (Coefficient.field F hF)
        (Sum.elim (columns F (GcdColumns.U A n))
          (fun i ↦ ((fun m ↦ (A.P (k i m) : ℚ)) : Germ F.toFilter ℚ))) ∧
      AlgebraicIndependent (Coefficient.field F hF)
        (Sum.elim (columns F (GcdColumns.U A n)) (columns F (GcdColumns.V A k))) := by
  obtain ⟨l, hl, n, ρ, w, c, hi, hρ, hn, hc, hlow, he⟩ := GcdFrame.exists_frame A hF hk hr
  have hk' := fun i ↦ (hk i).mono_left hF
  exact ⟨l, hl, n, ρ, hi, hρ, hn, floors A hF hn hi hk' hki hr w hc hlow he,
    ratios A hF hn hi hk' hki hr⟩


/-- Theorem 2.2 with any specified basis of rates and any integer
coordinate rows representing the limits. The chosen scales use floors. -/
theorem chosen_scales {l : ℕ} (hF : F.toFilter ≤ atTop)
    (hk : ∀ i, Tendsto (fun m ↦ (k i m : ℝ) / m) atTop (𝓝 (r i)))
    (hki : Function.Injective r) (hr : ∀ i, 0 < r i)
    (b : Fin l → ℝ) (hi : LinearIndependent ℚ b) (hb : ∀ j, 0 < b j)
    (w : σ → Fin l → ℤ) (hw : ∀ i, ∑ j, (w i j : ℝ) * b j = r i) :
    let u := columns F (GcdColumns.U A (fun j m ↦ ⌊b j * m⌋₊))
    AlgebraicIndependent (Coefficient.field F hF)
        (Sum.elim u (fun i ↦ ((fun m ↦ (A.P (k i m) : ℚ)) : Germ F.toFilter ℚ))) ∧
      AlgebraicIndependent (Coefficient.field F hF)
        (Sum.elim u (columns F (GcdColumns.V A k))) := by
  let n := GcdFrame.rounded b
  have hn (j) : Tendsto (fun m ↦ (n j m : ℝ) / m) F.toFilter (𝓝 (b j)) :=
    ((tendsto_nat_floor_mul_div_atTop (hb j).le).comp tendsto_natCast_atTop_atTop).mono_left hF
  have hk' := fun i ↦ (hk i).mono_left hF
  refine ⟨floors A hF hn hi hk' hki hr w (c := fun i ↦ GcdFrame.correction A (k i) b (w i))
    ?_ ?_ (fun i ↦ GcdFrame.germ_decomposition A F k b i (w i)),
    ratios A hF hn hi hk' hki hr⟩
  · intro i hz
    have h : ∀ᶠ m in F.toFilter, GcdFrame.correction A (k i) b (w i) m = 0 := Germ.coe_eq.mp hz
    obtain ⟨m, hm⟩ := h.exists
    have hne : (A.a : ℚ) / A.b ≠ 0 := by simpa [Base.X] using (A.X_pos 1).ne'
    exact zpow_ne_zero _ hne hm
  · intro i
    refine ⟨_, rfl, (correction_small ((A.a : ℚ) / A.b) (n := k i) (w := w i)
      (fun j ↦ (hb j).le) ?_).mono_left hF⟩
    rw [hw]
    exact hk i


/-- The rounding error in a change of scale is of sublinear height
also when the limits are taken along the chosen ultrafilter. -/
private theorem low_correction {l : ℕ} {u : ℕ → ℕ} {b : Fin l → ℝ} {v : Fin l → ℤ}
    (hF : F.toFilter ≤ atTop) (hb : ∀ j, 0 < b j)
    (hu : Tendsto (fun m ↦ (u m : ℝ) / m) F.toFilter (𝓝 (∑ j, (v j : ℝ) * b j))) :
    Coefficient.Low F (GcdFrame.correction A u b v) := by
  have ht (j : Fin l) : Tendsto (fun N : ℕ ↦ (v j : ℝ) * (⌊b j * N⌋₊ / (N : ℝ)))
      F.toFilter (𝓝 ((v j : ℝ) * b j)) :=
    (((tendsto_nat_floor_mul_div_atTop (hb j).le).comp tendsto_natCast_atTop_atTop).mono_left hF).const_mul _
  have he : Tendsto (fun m ↦ (exponentError u b v m : ℝ) / m) F.toFilter (𝓝 0) := by
    simpa only [exponentError, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      sub_div, Finset.sum_div, mul_div_assoc, sub_self] using
        hu.sub (tendsto_finsetSum Finset.univ (fun j _ ↦ ht j))
  have he' := he.abs.mul_const (logHeight₁ ((A.a:ℚ) / A.b))
  simp only [abs_zero, zero_mul] at he'
  refine ⟨_, rfl, he'.congr fun N ↦ ?_⟩
  rw [GcdFrame.correction, logHeight₁_zpow, abs_div, Nat.abs_cast, div_mul_eq_mul_div]
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem smaller_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι : Type*} {x : ι → L} {B C : IntermediateField K L} (h : B ≤ C)
    (hx : AlgebraicIndependent C x) : AlgebraicIndependent B x := by
  let : Algebra B C := (IntermediateField.inclusion h).toAlgebra
  let : IsScalarTower B C L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact hx.restrictScalars (IntermediateField.inclusion_injective h)

/-- Theorem 2.2 for prescribed inverse powers and unnormalized floors.
The two lists of limiting rates need no compatibility assumption. -/
theorem arbitrary_scales [Nonempty σ] (hF : F.toFilter ≤ atTop)
    (hn : ∀ i, Tendsto (fun m ↦ (n i m : ℝ) / m) F.toFilter (𝓝 (ρ i)))
    (hρ : LinearIndependent ℚ ρ) (hp : ∀ j, 0 < ρ j)
    (hk : ∀ i, Tendsto (fun m ↦ (k i m : ℝ) / m) F.toFilter (𝓝 (r i)))
    (hki : Function.Injective r) (hr : ∀ i, 0 < r i) :
    AlgebraicIndependent (Coefficient.field F hF)
      (Sum.elim (columns F (GcdColumns.U A n))
        (fun i ↦ ((fun m ↦ (A.P (k i m) : ℚ)) : Germ F.toFilter ℚ))) := by
  let y := Sum.elim ρ r
  obtain ⟨l, _, b, w, hi, hb, hw⟩ := GcdFrame.integral_basis (r := y)
    (fun i ↦ by cases i with | inl i => exact hp i | inr i => exact hr i)
  have hf (j) : Tendsto (fun m ↦ (GcdFrame.rounded b j m : ℝ) / m) F.toFilter (𝓝 (b j)) :=
    ((tendsto_nat_floor_mul_div_atTop (hb j).le).comp tendsto_natCast_atTop_atTop).mono_left hF
  have ha : (A.a : ℚ) / A.b ≠ 0 := by simpa [Base.X] using (A.X_pos 1).ne'
  have ht := floors A hF hf hi hk hki hr (fun i ↦ w (.inr i))
    (c := fun i ↦ GcdFrame.correction A (k i) b (w (.inr i)))
    (fun i hz ↦ by
      have h : ∀ᶠ m in F.toFilter, GcdFrame.correction A (k i) b (w (.inr i)) m = 0 :=
        Germ.coe_eq.mp hz
      obtain ⟨m, hm⟩ := h.exists
      exact zpow_ne_zero _ ha hm)
    (fun i ↦ low_correction A hF hb (by rw [hw]; exact hk i))
    (fun i ↦ GcdFrame.germ_decomposition A F k b i _)
  refine sum_iff.mpr ⟨(sum_iff.mp (ratios A hF hn hρ hk hki hr)).1,
    smaller_adjoin ?_ (sum_iff.mp ht).2⟩
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  let c := GcdFrame.correction A (n i) b (w (.inl i))
  let U := columns F (GcdColumns.U A (GcdFrame.rounded b))
  let B := IntermediateField.adjoin (Coefficient.field F hF) (Set.range U)
  have hc : Coefficient.Low F c := low_correction A hF hb (by rw [hw]; exact hn i)
  have hm (j) : U j ∈ B := IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)
  have he : columns F (GcdColumns.U A n) i =
      ((c : Germ F.toFilter ℚ) * ∏ j, U j ^ (-w (.inl i) j))⁻¹ := by
    have hprod : (∏ j, U j ^ (-w (.inl i) j)) =
        Germ.coeRingHom F.toFilter (∏ j, GcdColumns.U A (GcdFrame.rounded b) j ^ (-w (.inl i) j)) := by
      rw [map_prod]
      exact prod_congr rfl fun j _ ↦ (Germ.coe_pow _ _).symm
    rw [hprod]
    apply Germ.coe_eq.mpr
    refine Eventually.of_forall fun m ↦ ?_
    change GcdColumns.U A n i m =
      (c m * (∏ j, GcdColumns.U A (GcdFrame.rounded b) j ^ (-w (.inl i) j)) m)⁻¹
    rw [prod_apply]
    have h := scale_decomposition ha (n i) b (w (.inl i)) m
    simp only [zpow_neg, zpow_natCast] at h
    simp only [c, GcdFrame.correction, GcdColumns.U, GcdFrame.rounded, Base.X,
      Pi.pow_apply, zpow_neg, ← h]
  rw [he]
  exact B.inv_mem (B.mul_mem (B.algebraMap_mem ⟨_,hc⟩)
    (B.prod_mem fun j _ ↦ B.toSubfield.zpow_mem (hm j) _))

end AlgebraicSeparation
end FloorRigidity
