module

public import Mathlib.Order.Filter.FilterProduct
public import FloorRigidity.ScaleSlopes
public import FloorRigidity.ScaleBoxes
public import FloorRigidity.Controlled
public import FloorRigidity.FiltrationIndependence

/-! Separation at distinct limiting rates, with moving coefficients of
sublinear logarithmic height. All independence is in a field of germs. -/

@[expose] public section
noncomputable section
namespace FloorRigidity
open Filter Topology Height Real Finset Adelic
open scoped Classical

namespace Base

variable (A : Base) {F : Ultrafilter ℕ}

theorem split_columns {ι : Type} [Fintype ι] (hF : F.toFilter ≤ atTop)
    {z w : ι → ℕ → ℚ} {d : ι → ℝ}
    (hc : ∀ i, Controlled F A.primes (z i))
    (hz : ∀ p : Nat.Primes, ∀ i, SlopeBound F (fun m ↦ m) (some p) (z i)
      (d i * A.slope (some p)))
    (hw : ∀ i, SlopeBound F (fun m ↦ m) none (w i) (d i * A.slope none))
    (hf : ∀ t, Filtration.lowerSpan (columns F z) d t = Filtration.lowerSpan (columns F w) d t) :
    Filtration.Splits (columns F z) d ∧ Filtration.Splits (columns F w) d := by
  obtain ⟨H, Q, hH, hh, hQ, ho, hint⟩ := Controlled.uniform hF hc
  exact splits_of_slopes (tendsto_natCast_atTop_atTop.mono_left hF) A.rate_pos
    (log_pos (by exact_mod_cast A.nonintegral : (1 : ℝ) < A.b)) A.disjoint_primes
    A.slope_none A.slope_left A.slope_right hf hH hh hQ ho hint (fun p _ ↦ hz p) hw

variable {I κ σ : Type} [Fintype I] [Fintype κ] [Fintype σ]
    {g : I → ℕ → ℚ} {n : κ → ℕ → ℕ} {ρ : κ → ℝ}

/-- Distinct inverse power rates separate even before adjoining floors.
Apply the basis comparison with identical lists and project onto a single rate. -/
theorem independent_powers (hF : F.toFilter ≤ atTop)
    (hg : ∀ i, Tendsto (fun m ↦ logHeight₁ (g i m) / (m : ℝ)) F.toFilter (𝓝 0))
    (hi : LinearIndependent ℚ (columns F g))
    (hn : ∀ i, Tendsto (fun m ↦ (n i m : ℝ) / m) F.toFilter (𝓝 (ρ i)))
    (hinj : Function.Injective ρ) :
    LinearIndependent ℚ (columns F (fun i : I × κ ↦ fun m ↦ g i.1 m * (A.X (n i.2 m))⁻¹)) := by
  let z := fun i : I × κ ↦ fun m ↦ g i.1 m * (A.X (n i.2 m))⁻¹
  have hc (i : I × κ) : Controlled F A.primes (z i) :=
    (Controlled.small hF (hg i.1)).mul (Controlled.invX A hF (hn i.2))
  have hs (v : Option Nat.Primes) (i : I × κ) :
      SlopeBound F (fun m ↦ m) v (z i) (ρ i.2 * A.slope v) := by
    simpa only [zero_add] using (SlopeBound.small hF (hg i.1)).mul (A.invX_bound v hF (hn i.2))
  have hsplit := (A.split_columns (d := fun i ↦ ρ i.2) hF hc (fun p ↦ hs (some p))
    (hs none) (fun _ ↦ rfl)).1
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro c hc' i
  have h := hsplit.project hc' (ρ i.2)
  rw [Fintype.sum_prod_type] at h
  simp only [hinj.eq_iff, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true] at h
  let u : Germ F.toFilter ℚ := (fun m ↦ (A.X (n i.2 m))⁻¹ : ℕ → ℚ)
  have hu : u ≠ 0 := by
    intro he
    obtain ⟨m, hm⟩ := (Germ.coe_eq.mp (show
      ((fun m ↦ (A.X (n i.2 m))⁻¹ : ℕ → ℚ) : Germ F.toFilter ℚ) =
      ((fun _ ↦ (0 : ℚ) : ℕ → ℚ) : Germ F.toFilter ℚ) from he)).exists
    exact inv_ne_zero (A.X_pos _).ne' hm
  have he : (∑ j, c (j, i.2) • columns F g j) * u = 0 := by
    rw [sum_mul]
    simp only [smul_mul_assoc]
    exact h
  exact hi (fun j ↦ c (j, i.2)) ((mul_eq_zero.mp he).resolve_right hu) i.1

/-- The pointwise columns and their images in the algebra of germs. -/
def box (N : ℕ) (G : I → ℕ → ℚ) (V : σ → ℕ → ℚ) :
    I × Filtration.Box σ N → ℕ → ℚ :=
  fun i m ↦ G i.1 m * ∏ j, V j m ^ (i.2 j : ℕ)

omit [Fintype I] in
theorem box_columns (N : ℕ) (G : I → ℕ → ℚ) (V : σ → ℕ → ℚ) :
    columns F (box N G V) = Filtration.columns N (columns F G) (columns F V) := by
  funext i
  have he (s : Finset σ) : ((fun m ↦ ∏ j ∈ s, V j m ^ (i.2 j : ℕ) : ℕ → ℚ) :
      Germ F.toFilter ℚ) = ∏ j ∈ s, columns F V j ^ (i.2 j : ℕ) := by
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | @insert j s hj ih =>
      simp only [prod_insert hj, ← ih]
      rfl
  rw [Filtration.columns, ← he]
  rfl

omit [Fintype I] in
theorem box_bound (N : ℕ) {G : I → ℕ → ℚ} {V : σ → ℕ → ℚ} {d : I → ℝ}
    {r : σ → ℝ} (hF : F.toFilter ≤ atTop) {v : Option Nat.Primes}
    (hu : ∀ i, SlopeBound F (fun m ↦ m) v (G i) (d i * A.slope v))
    (hv : ∀ j, SlopeBound F (fun m ↦ m) v (V j) (r j * A.slope v))
    (i : I × Filtration.Box σ N) :
    SlopeBound F (fun m ↦ m) v (box N G V i) (Filtration.weight N d r i * A.slope v) := by
  have h := (hu i.1).mul (SlopeBound.prod hF
    (fun j ↦ (hv j).pow hF (i.2 j : ℕ)))
  unfold box
  simpa only [Filtration.weight, add_mul, sum_mul, mul_assoc] using h
-- Keep the pointwise action already used by the span of the germs.
local instance germAlgebra (f : Filter ℕ) : Algebra ℚ (Germ f ℚ) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm


/-- Finite-box version of separation, allowing arbitrary distinct rates for
the inverse-power factors, including rate zero. -/
theorem scaleBoxes : ScaleBoxes A := by
  intro I κ σ _ _ _ _ F hF g n k ρ r hg hi hn hinj hk hki hr N
  let G := fun i : I × κ ↦ fun m ↦ g i.1 m * (A.X (n i.2 m))⁻¹
  let V := fun j m ↦ (A.P (k j m) : ℚ) / A.X (k j m)
  let W := fun j m ↦ V j m - 1
  let d := fun i : I × κ ↦ ρ i.2
  let D := Filtration.weight N d r
  have hu (v : Option Nat.Primes) (i : I × κ) :
      SlopeBound F (fun m ↦ m) v (G i) (d i * A.slope v) := by
    simpa only [zero_add] using (SlopeBound.small hF (hg i.1)).mul (A.invX_bound v hF (hn i.2))
  have hc (i : (I × κ) × Filtration.Box σ N) : Controlled F A.primes (box N G V i) := by
    have h₁ : Controlled F A.primes (G i.1) :=
      (Controlled.small hF (hg _)).mul (Controlled.invX A hF (hn _))
    have h₂ (j : σ) : Controlled F A.primes (V j) := by
      simp only [V, div_eq_mul_inv]
      exact (Controlled.floorX A hF (hk j)).mul (Controlled.invX A hF (hk j))
    exact h₁.mul (Controlled.prod fun j ↦ (h₂ j).pow (i.2 j : ℕ))
  have hf (t : ℝ) : Filtration.lowerSpan (columns F (box N G V)) D t =
      Filtration.lowerSpan (columns F (box N G W)) D t := by
    rw [box_columns, box_columns]
    exact Filtration.lowerSpan_shift hr (columns F G) (columns F V) d N t
  have hsplit := A.split_columns (d := D) hF hc
    (fun p ↦ A.box_bound (V := V) N hF (hu (some p)) (fun j ↦ A.floor_ratio_bound p hF (hk j)))
    (A.box_bound (V := W) N hF (hu none) (fun j ↦ A.shifted_bound hF (hk j))) hf
  rw [box_columns, box_columns] at hsplit
  exact Filtration.linearIndependent_of_splits (V := columns F V) (d := d)
    (A.independent_powers hF hg hi hn hinj) hr hki hsplit.1 hsplit.2

end Base
end FloorRigidity
