module

public import FloorRigidity.CoefficientSpace
public import FloorRigidity.GcdEstimateArithmetic
public import FloorRigidity.GcdDimensionCoefficients

/-! Controlled rational sequences form an algebra of germs. -/

@[expose] public section
noncomputable section
namespace FloorRigidity
open Filter Topology Height Real Finset Module Adelic
open scoped Classical
attribute [local instance] Base.germAlgebra

namespace Adelic

variable {F : Ultrafilter ℕ} {S : Finset Nat.Primes} {x y : ℕ → ℚ}

theorem Controlled.add (hF : F.toFilter ≤ atTop) (hx : Controlled F S x)
    (hy : Controlled F S y) : Controlled F S (fun m ↦ x m + y m) := by
  obtain ⟨H, Q, hH, hh, hQ, ho, hx⟩ := hx
  obtain ⟨H', Q', hH', hh', hQ', ho', hy⟩ := hy
  let c := (↑(totalWeight ℚ) : ℝ) * log 2
  refine ⟨|c| + H + H', fun m ↦ Q m * Q' m, by positivity, ?_,
    fun m ↦ Nat.mul_pos (hQ _) (hQ' _), ?_, ?_⟩
  · filter_upwards [hh, hh', hF (eventually_ge_atTop 1)] with m hm hm' hm1
    apply (logHeight₁_add_le _ _).trans
    have hl := (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg c)
      (show (1 : ℝ) ≤ m by exact_mod_cast hm1))
    unfold c at *
    linarith
  · have he := ho.add ho'
    rw [zero_add] at he
    exact he.congr fun m ↦ by
      rw [Nat.cast_mul, log_mul (by exact_mod_cast (hQ m).ne') (by exact_mod_cast (hQ' m).ne'),
        add_div]
  · filter_upwards [hx, hy] with m hm hm'
    rw [Nat.cast_mul]
    convert ((SIntegral.nat S (Q' m)).mul hm).add ((SIntegral.nat S (Q m)).mul hm') using 1
    ring

theorem Controlled.congr (hx : Controlled F S x) (h : x =ᶠ[F.toFilter] y) :
    Controlled F S y := by
  obtain ⟨H, Q, hH, hh, hQ, ho, hx⟩ := hx
  refine ⟨H, Q, hH, ?_, hQ, ho, ?_⟩
  · filter_upwards [h, hh] with m he hm using he ▸ hm
  · filter_upwards [h, hx] with m he hm using he ▸ hm

def bounded (S : Finset Nat.Primes) (hF : F.toFilter ≤ atTop) :
    Subalgebra ℚ (Germ F.toFilter ℚ) where
  carrier := {z | ∃ f : ℕ → ℚ, (f : Germ F.toFilter ℚ) = z ∧ Controlled F S f}
  add_mem' := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    exact ⟨x + y, rfl, hx.add hF hy⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    exact ⟨x * y, rfl, hx.mul hy⟩
  algebraMap_mem' c := by
    obtain ⟨x, hx, h⟩ := (show Coefficient.Low F (algebraMap ℚ (Germ F.toFilter ℚ) c) from
      (Coefficient.algebra F hF).algebraMap_mem c)
    exact ⟨x, hx, Controlled.small hF h⟩

theorem mem_bounded (hF : F.toFilter ≤ atTop) :
    (x : Germ F.toFilter ℚ) ∈ bounded S hF ↔ Controlled F S x := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact h.congr (Germ.coe_eq.mp hf)
  · exact fun h ↦ ⟨_, rfl, h⟩

theorem low_le_bounded (S : Finset Nat.Primes) (hF : F.toFilter ≤ atTop) :
    Coefficient.algebra F hF ≤ bounded S hF := by
  rintro _ ⟨x, rfl, h⟩
  exact (mem_bounded hF).mpr (Controlled.small hF h)

end Adelic

namespace GcdDimension
open MvPolynomial Submodule
attribute [-instance] AddMonoidAlgebra.algebra

variable {K σ ι : Type} [Field K] [Algebra ℚ K] [Finite σ] [Finite ι]
  {c : ι → K} {D L : ℕ} {f g : MvPolynomial σ K}

theorem coefficients_le {B : Subalgebra ℚ K} (hc : ∀ i, c i ∈ B) (L : ℕ) :
    coefficients c L ≤ B.toSubmodule := by
  apply span_le.mpr
  rintro _ ⟨a, rfl⟩
  exact B.prod_mem fun j _ ↦ B.pow_mem (hc j) (a.val j)

theorem coeff_polynomial_mem {B : Submodule ℚ K} (u : exponents σ D → B) (a : σ →₀ ℕ) :
    (polynomial σ B D u).coeff a ∈ B := by
  rw [polynomial_apply, coeff_sum]
  apply Submodule.sum_mem
  intro i _
  rw [coeff_monomial]
  split
  · exact (u i).property
  · exact B.zero_mem

omit [Finite σ] in
theorem eval_mem {B : Subalgebra ℚ K} (hf : ∀ a, f.coeff a ∈ B)
    {x : σ → K} (hx : ∀ i, x i ∈ B) : eval x f ∈ B := by
  rw [eval_eq]
  exact B.sum_mem (fun a _ ↦ B.mul_mem (hf _) (B.prod_mem (fun i _ ↦ B.pow_mem (hx i) _)))

theorem coeff_space_mem
    (hf : ∀ a ∈ f.support, f.coeff a ∈ Set.range c)
    (hg : ∀ a ∈ g.support, g.coeff a ∈ Set.range c)
    {p : MvPolynomial σ K} (hp : p ∈ space (coefficients c L) f g D) (a : σ →₀ ℕ) :
    p.coeff a ∈ coefficients c (L + 1) := by
  have h {N : ℕ} (u : exponents σ N → coefficients c L) (r : MvPolynomial σ K)
      (hr : ∀ b ∈ r.support, r.coeff b ∈ Set.range c) :
      (polynomial σ _ N u * r).coeff a ∈ coefficients c (L + 1) := by
    rw [coeff_mul]
    apply Submodule.sum_mem
    intro i _
    by_cases hz : r.coeff i.2 = 0
    · simp [hz]
    obtain ⟨j, hj⟩ := hr _ (mem_support_iff.mpr hz)
    rw [← hj]
    exact mul_mem_coefficients (coeff_polynomial_mem u _) _
  obtain ⟨u, rfl⟩ := hp
  rw [combine_apply, AddMonoidAlgebra.coeff_add]
  exact Submodule.add_mem _ (h _ f hf) (h _ g hg)

theorem eval_space {B : Subalgebra ℚ K} (hc : ∀ i, c i ∈ B) {x : σ → K}
    (hx : ∀ i, x i ∈ B) {a b : K}
    (hf : ∃ u ∈ B, eval x f = u * a) (hg : ∃ v ∈ B, eval x g = v * b)
    {p : MvPolynomial σ K} (hp : p ∈ space (coefficients c L) f g D) :
    ∃ u ∈ B, ∃ v ∈ B, eval x p = u * a + v * b := by
  have h {N : ℕ} (q : exponents σ N → coefficients c L) :
      eval x (polynomial σ _ N q) ∈ B :=
    eval_mem (fun i ↦ coefficients_le hc L (coeff_polynomial_mem q i)) hx
  obtain ⟨u, hu, he⟩ := hf
  obtain ⟨v, hv, he'⟩ := hg
  obtain ⟨q, rfl⟩ := hp
  refine ⟨_, B.mul_mem (h q.1) hu, _, B.mul_mem (h q.2) hv, ?_⟩
  rw [combine_apply, map_add, map_mul, map_mul, he, he', mul_assoc, mul_assoc]

end GcdDimension
end FloorRigidity
