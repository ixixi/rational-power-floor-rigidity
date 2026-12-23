module

public import FloorRigidity.GcdColumns

/-! # Evaluation in a full system of columns

The coefficients range over a finite-dimensional rational vector space
of germs. Evaluation on this space of bounded-degree polynomials is
injective as soon as the full system is independent. -/

@[expose] public section
noncomputable section
namespace FloorRigidity.GcdColumns

open Filter Topology Height Finset Submodule Adelic GcdDimension MvPolynomial
open scoped Classical
attribute [local instance] Base.germAlgebra

variable {I τ σ : Type} [Fintype I] [Fintype τ] [Fintype σ] {A : Base}
    {F : Ultrafilter ℕ} {g : I → ℕ → ℚ} {n : τ → ℕ → ℕ} {k : σ → ℕ → ℕ} {D : ℕ}
    {P : MvPolynomial (τ ⊕ σ) (Germ F.toFilter ℚ)}

private theorem expansion (A : Base) (n : τ → ℕ → ℕ) (k : σ → ℕ → ℕ)
    (hd : P.totalDegree ≤ D)
    (hc : ∀ a, P.coeff a ∈ span ℚ (Set.range (columns F g))) :
    ∃ c : Index I τ σ D → ℚ,
      (∀ a : exponents (τ ⊕ σ) D, ∑ i, c (i, a) • columns F g i = P.coeff a.val) ∧
      ∑ i, c i • columns F (regular A g n k D) i = eval (columns F (point A n k)) P := by
  have hrep (a : exponents (τ ⊕ σ) D) : ∃ b : I → ℚ, ∑ i, b i • columns F g i = P.coeff a.val :=
    (mem_span_range_iff_exists_fun ℚ).mp (hc a.val)
  choose b hb using hrep
  refine ⟨fun i ↦ b i.2 i.1, hb, ?_⟩
  rw [Fintype.sum_prod_type, sum_comm, eval_eq']
  simp only [regular, data_columns, ← smul_mul_assoc, ← sum_mul, hb]
  rw [sum_coe_sort (exponents (τ ⊕ σ) D)
    (fun a ↦ P.coeff a * ∏ j, columns F (point A n k) j ^ a j)]
  apply Eq.symm
  apply sum_subset (fun a ha ↦ mem_exponents.mpr ((le_totalDegree ha).trans hd))
  intro a _ ha
  have hz := not_not.mp (mt mem_support_iff.mpr ha)
  rw [hz, zero_mul]

theorem eval_mem_span (A : Base) (n : τ → ℕ → ℕ) (k : σ → ℕ → ℕ)
    (hd : P.totalDegree ≤ D)
    (hc : ∀ a, P.coeff a ∈ span ℚ (Set.range (columns F g))) :
    eval (columns F (point A n k)) P ∈ span ℚ (Set.range (columns F (regular A g n k D))) := by
  obtain ⟨c, _, he⟩ := expansion A n k hd hc
  exact (mem_span_range_iff_exists_fun ℚ).mpr ⟨c, he⟩

theorem eq_zero_of_eval_eq_zero
    (hi : LinearIndependent ℚ (columns F (regular A g n k D)))
    (hd : P.totalDegree ≤ D)
    (hc : ∀ a, P.coeff a ∈ span ℚ (Set.range (columns F g)))
    (hz : eval (columns F (point A n k)) P = 0) : P = 0 := by
  obtain ⟨c, hrep, he⟩ := expansion A n k hd hc
  have hzero := Fintype.linearIndependent_iff.mp hi c (he.trans hz)
  ext a
  change P.coeff a = 0
  by_contra ha
  let b : exponents (τ ⊕ σ) D := ⟨a, mem_exponents.mpr
    ((le_totalDegree (mem_support_iff.mpr ha)).trans hd)⟩
  apply ha
  change P.coeff b.val = 0
  rw [← hrep]
  simp only [hzero, zero_smul, sum_const_zero]

theorem eval_injOn (hi : LinearIndependent ℚ (columns F (regular A g n k D))) :
    Set.InjOn (eval (columns F (point A n k))) {P | P.totalDegree ≤ D ∧
      ∀ a, P.coeff a ∈ span ℚ (Set.range (columns F g))} := by
  intro P hP Q hQ he
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_eq_zero hi
    ((totalDegree_sub _ _).trans (max_le hP.1 hQ.1))
  · intro a
    rw [coeff_sub]
    exact Submodule.sub_mem _ (hP.2 a) (hQ.2 a)
  · rw [map_sub, he, sub_self]

end FloorRigidity.GcdColumns
