module

public import FloorRigidity.BasisEstimate
public import FloorRigidity.FiltrationBox
public import FloorRigidity.ScaleBasis

/-! The finite boxes of Theorem 2.2, in a field of germs.
Each inverse power is indexed by a distinct limiting slope. A family
of monomials in independent scale variables is a special case. -/

@[expose] public section

namespace FloorRigidity

open Filter Topology Height

/-- For an arbitrary ultrafilter at infinity, adjoin distinct scale powers
and bounded monomials in the normalized floors to any independent tuple
of coefficients of sublinear logarithmic height. -/
def ScaleBoxes (A : Base) : Prop :=
  ∀ {I κ σ : Type} [Fintype I] [Fintype κ] [Fintype σ] [DecidableEq σ]
    (F : Ultrafilter ℕ), F.toFilter ≤ atTop →
    ∀ (g : I → ℕ → ℚ) (n : κ → ℕ → ℕ) (k : σ → ℕ → ℕ) (ρ : κ → ℝ) (r : σ → ℝ),
      (∀ i, Tendsto (fun m ↦ logHeight₁ (g i m) / (m : ℝ)) F.toFilter (𝓝 0)) →
      LinearIndependent ℚ (Adelic.columns F g) →
      (∀ i, Tendsto (fun m ↦ (n i m : ℝ) / m) F.toFilter (𝓝 (ρ i))) →
      Function.Injective ρ →
      (∀ j, Tendsto (fun m ↦ (k j m : ℝ) / m) F.toFilter (𝓝 (r j))) →
      Function.Injective r → (∀ j, 0 < r j) →
      ∀ N : ℕ, LinearIndependent ℚ (Filtration.columns N
        (Adelic.columns F (fun i : I × κ ↦ fun m ↦ g i.1 m * (A.X (n i.2 m))⁻¹))
        (Adelic.columns F (fun j ↦ fun m ↦ (A.P (k j m) : ℚ) / A.X (k j m))))

end FloorRigidity
