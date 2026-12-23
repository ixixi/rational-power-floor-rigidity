module

public import FloorRigidity.GcdRate
public import FloorRigidity.GcdColumnsEval

/-! Evaluation on the coprime-polynomial subspace. -/

@[expose] public section
noncomputable section
namespace FloorRigidity.Gcd
open Filter Real Height Finset Module Adelic Submodule MvPolynomial GcdDimension
open scoped Classical
attribute [local instance] Base.germAlgebra
attribute [-instance] AddMonoidAlgebra.algebra

section Basis
variable {ι σ : Type} [Finite ι] [Finite σ] {F : Ultrafilter ℕ}

abbrev K (F : Ultrafilter ℕ) := Germ F.toFilter ℚ

theorem coefficients_basis (hF : F.toFilter ≤ atTop) {c : ι → K F}
    (hc : ∀ i, Coefficient.Low F (c i)) (L : ℕ) :
    ∃ g : Fin (size c L) → ℕ → ℚ,
      (∀ i, Tendsto (fun m ↦ logHeight₁ (g i m) / (m : ℝ)) F.toFilter (nhds 0)) ∧
      LinearIndependent ℚ (columns F g) ∧
      span ℚ (Set.range (columns F g)) = coefficients c L := by
  let b := Module.finBasis ℚ (coefficients c L)
  have h (i : Fin (size c L)) : Coefficient.Low F (b i : K F) :=
    coefficients_le (B := Coefficient.algebra F hF) hc L (b i).property
  unfold Coefficient.Low at h
  choose g hg ht using h
  refine ⟨g, ht, ?_⟩
  have he : columns F g = (coefficients c L).subtype ∘ b := funext hg
  rw [he]
  exact ⟨b.linearIndependent.map' _ (ker_subtype _),
    by erw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]⟩

variable {f g : MvPolynomial σ (K F)} {D L : ℕ} {c : ι → K F}

theorem eval_basis {x : σ → K F}
    (hf : ∀ a ∈ f.support, f.coeff a ∈ Set.range c)
    (hg : ∀ a ∈ g.support, g.coeff a ∈ Set.range c)
    (hD : f.totalDegree + g.totalDegree ≤ D)
    (hinj : ∀ p : MvPolynomial σ (K F), p.totalDegree ≤ D →
      (∀ a, p.coeff a ∈ coefficients c (L + 1)) → eval x p = 0 → p = 0) :
    ∃ b : Fin (finrank ℚ (space (coefficients c L) f g D)) → MvPolynomial σ (K F),
      (∀ i, b i ∈ space (coefficients c L) f g D) ∧
      LinearIndependent ℚ (fun i ↦ eval x (b i)) := by
  let U := space (coefficients c L) f g D
  let b := Module.finBasis ℚ U
  let e : U →ₗ[ℚ] K F := (AddMonoidHom.toRatLinearMap (eval x).toAddMonoidHom).comp U.subtype
  have he : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    exact Subtype.ext (hinj _ (totalDegree_le_of_mem_space hD p.property)
      (coeff_space_mem hf hg p.property) hp)
  exact ⟨fun i ↦ b i, fun i ↦ (b i).property,
    b.linearIndependent.map' e (LinearMap.ker_eq_bot.mpr he)⟩

end Basis
open Topology
variable {τ σ : Type} [Fintype τ] [Fintype σ] {F : Ultrafilter ℕ}
  {n : τ → ℕ → ℕ} {k : σ → ℕ → ℕ} {ρ : τ → ℝ} {r : σ → ℝ}

omit [Fintype τ] [Fintype σ] in
theorem point_mem (A : Base) (hF : F.toFilter ≤ atTop)
    (hn : ∀ i, Tendsto (fun m ↦ (n i m : ℝ) / m) F.toFilter (𝓝 (ρ i)))
    (hk : ∀ j, Tendsto (fun m ↦ (k j m : ℝ) / m) F.toFilter (𝓝 (r j))) (i : τ ⊕ σ) :
    columns F (GcdColumns.point A n k) i ∈ bounded A.primes hF := by
  apply (mem_bounded hF).mpr
  cases i with
  | inl i => exact Controlled.invX A hF (hn i)
  | inr j =>
    change Controlled F A.primes (fun m ↦ (A.P (k j m) : ℚ) / A.X (k j m))
    simp only [div_eq_mul_inv]
    exact (Controlled.floorX A hF (hk j)).mul (Controlled.invX A hF (hk j))

open GcdColumns in
theorem outside_polynomials (A : Base) (hF : F.toFilter ≤ atTop)
    (hn : ∀ i, Tendsto (fun m ↦ (n i m : ℝ) / m) F.toFilter (𝓝 (ρ i)))
    (hρ : LinearIndependent ℚ ρ)
    (hk : ∀ j, Tendsto (fun m ↦ (k j m : ℝ) / m) F.toFilter (𝓝 (r j)))
    (hki : Function.Injective r) (hr : ∀ j, 0 < r j)
    (hcard : 2 ≤ Nat.card (τ ⊕ σ))
    {f g : MvPolynomial (τ ⊕ σ) (K F)} (hfg : IsRelPrime f g) (hg : g ≠ 0)
    (hf₀ : ∀ a, Coefficient.Low F (f.coeff a)) (hg₀ : ∀ a, Coefficient.Low F (g.coeff a))
    {a b : ℕ → ℤ}
    (ha : ∃ u ∈ bounded A.primes hF,
      eval (columns F (GcdColumns.point A n k)) f = u * intGerm F a)
    (hb : ∃ v ∈ bounded A.primes hF,
      eval (columns F (GcdColumns.point A n k)) g = v * intGerm F b)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m in F.toFilter, log (outsidePart A.primes ((a m).gcd (b m))) ≤ ε * m := by
  let c : ↥f.support ⊕ ↥g.support → K F :=
    Sum.elim (fun i ↦ f.coeff i.val) (fun i ↦ g.coeff i.val)
  have hc (i) : Coefficient.Low F (c i) := by
    cases i with
    | inl i => exact hf₀ _
    | inr i => exact hg₀ _
  have hf' (u) (hu : u ∈ f.support) : f.coeff u ∈ Set.range c := ⟨.inl ⟨u, hu⟩, rfl⟩
  have hg' (u) (hu : u ∈ g.support) : g.coeff u ∈ Set.range c := ⟨.inr ⟨u, hu⟩, rfl⟩
  let d := Nat.card (τ ⊕ σ)
  let R := 1 + f.totalDegree * g.totalDegree * (d * (d - 1))
  obtain ⟨D, hd, hD, hcost⟩ := choose_degree R (f.totalDegree + g.totalDegree)
    (mul_nonneg (Nat.cast_nonneg (places A.primes).card) (constant_pos A ρ r).le) (half_pos he)
  obtain ⟨L, hL⟩ := exists_space_relative_bound c hcard hg hfg hd hD
  obtain ⟨t, ht, hi, hspan⟩ := coefficients_basis hF hc (L + 1)
  have hli := regular_independent A hF ht hi hn hρ hk hki hr D
  let x := columns F (GcdColumns.point A n k)
  have hinj (p : MvPolynomial (τ ⊕ σ) (K F)) (hp : p.totalDegree ≤ D)
      (h : ∀ a, p.coeff a ∈ coefficients c (L + 1)) (hz : eval x p = 0) : p = 0 :=
    eq_zero_of_eval_eq_zero hli hp (by rw [hspan]; exact h) hz
  obtain ⟨B, hB, hiB⟩ := eval_basis hf' hg' hd hinj
  have hx := point_mem A hF hn hk
  have hlow (i) := low_le_bounded A.primes hF (hc i)
  have hsub (v) (_ : v ∈ places A.primes) :
      span ℚ (Set.range (fun i ↦ eval x (B i))) ≤
      span ℚ (Set.range (columns F (W A t n k D v))) := by
    rw [← GcdColumns.span_eq]
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine eval_mem_span A n k (totalDegree_le_of_mem_space hd (hB i)) ?_
    rw [hspan]
    exact coeff_space_mem hf' hg' (hB i)
  have hpos := Nat.mul_pos (size_pos c (L + 1)) (count_pos (τ ⊕ σ) D)
  obtain ⟨hpos', hmargin⟩ := hcost _ _ hpos hL
  refine outside_bound hF A.primes hiB hsub (fun v _ ↦ slope_bound A hF ht hn hk D v)
    (abs_s_le A ρ r D) (slope_sum A ρ r D) ?_ ?_ he ?_ ?_
  · intro i
    exact eval_mem (fun a ↦ coefficients_le hlow _ (coeff_space_mem hf' hg' (hB i) a)) hx
  · intro i
    exact eval_space hlow hx ha hb (hB i)
  · rwa [Fintype.card_fin]
  · simp only [Index, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    unfold count at hmargin
    convert hmargin using 1
    ring

end FloorRigidity.Gcd
