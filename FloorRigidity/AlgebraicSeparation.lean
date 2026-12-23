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

end AlgebraicSeparation
end FloorRigidity
