module

public import FloorRigidity.Separation
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Rational spaces of coefficients of sublinear logarithmic height. -/

@[expose] public section

noncomputable section
namespace FloorRigidity
open Filter Topology Height Real Finset Submodule Module
open scoped Classical

attribute [local instance] Base.germAlgebra

namespace Coefficient

variable {F : Ultrafilter ℕ}

/-- A property of a germ, so the choice of representative is immaterial. -/
def Low (F : Ultrafilter ℕ) (x : Germ F.toFilter ℚ) : Prop :=
  ∃ f : ℕ → ℚ, (f : Germ F.toFilter ℚ) = x ∧
    Tendsto (fun m ↦ logHeight₁ (f m) / (m : ℝ)) F.toFilter (𝓝 0)

theorem Low.rep {x : ℕ → ℚ} (h : Low F x) :
    Tendsto (fun m ↦ logHeight₁ (x m) / (m : ℝ)) F.toFilter (𝓝 0) := by
  obtain ⟨f, hf, ht⟩ := h
  exact ht.congr' ((Germ.coe_eq.mp hf).mono fun _ h ↦ by rw [h])

variable {x y : Germ F.toFilter ℚ}

theorem Low.add (hF : F.toFilter ≤ atTop) (hx : Low F x) (hy : Low F y) : Low F (x + y) := by
  obtain ⟨f, rfl, hf⟩ := hx
  obtain ⟨g, rfl, hg⟩ := hy
  refine ⟨f + g, rfl, ?_⟩
  have h : Tendsto (fun m : ℕ ↦ (↑(totalWeight ℚ) * log 2) / m) F.toFilter (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.mono_left hF)
  have hh := (h.add hf).add hg
  rw [zero_add, zero_add] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun m ↦ ?_)
  simpa only [Pi.add_apply, add_div] using div_le_div_of_nonneg_right
    (logHeight₁_add_le (f m) (g m)) (Nat.cast_nonneg m)

theorem Low.mul (hx : Low F x) (hy : Low F y) : Low F (x * y) := by
  obtain ⟨f, rfl, hf⟩ := hx
  obtain ⟨g, rfl, hg⟩ := hy
  refine ⟨f * g, rfl, ?_⟩
  have hh := hf.add hg
  rw [zero_add] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun m ↦ ?_)
  simpa only [Pi.mul_apply, add_div] using div_le_div_of_nonneg_right
    (logHeight₁_mul_le (f m) (g m)) (Nat.cast_nonneg m)

theorem low_const (hF : F.toFilter ≤ atTop) (c : ℚ) :
    Low F ((fun _ : ℕ ↦ c) : Germ F.toFilter ℚ) :=
  ⟨_, rfl, tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.mono_left hF)⟩

def algebra (F : Ultrafilter ℕ) (hF : F.toFilter ≤ atTop) :
    Subalgebra ℚ (Germ F.toFilter ℚ) where
  carrier := {x | Low F x}
  mul_mem' := Low.mul
  add_mem' := Low.add hF
  algebraMap_mem' c := by
    change Low F (c • (1 : Germ F.toFilter ℚ))
    have e : c • (1 : Germ F.toFilter ℚ) =
        (↑(fun _ : ℕ ↦ c) : Germ F.toFilter ℚ) := by
      exact (Germ.coe_eq (l := F.toFilter) (f := fun _ : ℕ ↦ c * 1) (g := fun _ ↦ c)).mpr (Eventually.of_forall fun _ ↦ mul_one _)
    rw [e]
    exact low_const hF c

end Coefficient
end FloorRigidity
