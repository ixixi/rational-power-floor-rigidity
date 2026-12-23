module

public import FloorRigidity.Adelic
public import FloorRigidity.Filtration

/-! Passing from a family of rational sequences to a different extracted basis
at each place. The changes of coordinates are fixed rational matrices. Only
equality of germs is needed to compare their evaluations. -/

@[expose] public section

noncomputable section
namespace FloorRigidity.Adelic

open Filter Module Submodule Finset Real Height Topology Filtration
open scoped Classical

variable {α ι κ : Type*} {F : Ultrafilter α} {z : ι → α → ℚ} {w : κ → α → ℚ}
  {B : Finset ι} {C : Finset κ}

/-- The germs of the columns at a common ultrafilter. -/
def columns (F : Ultrafilter α) (z : ι → α → ℚ) (i : ι) : Germ F.toFilter ℚ :=
  z i

/-- Evaluation on the selected columns, modulo eventual equality. -/
def evalGerm (F : Ultrafilter α) (z : ι → α → ℚ) (B : Finset ι) :
    Dual ℚ (B → ℚ) →ₗ[ℚ] Germ F.toFilter ℚ where
  toFun l := ((fun m => l (fun i : B => z i m)) : Germ F.toFilter ℚ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalGerm_proj (F : Ultrafilter α) (z : ι → α → ℚ) (B : Finset ι) (i : B) :
    evalGerm F z B (LinearMap.proj i) = columns F z i := rfl

private theorem dual_expansion {β : Type*} [Fintype β] (l : Dual ℚ (β → ℚ)) :
    ∃ c : β → ℚ, l = ∑ i, c i • (LinearMap.proj i : Dual ℚ (β → ℚ)) := by
  refine ⟨fun i => l (fun j => if i = j then 1 else 0), ?_⟩
  apply LinearMap.ext
  intro x
  rw [LinearMap.pi_apply_eq_sum_univ l x, LinearMap.sum_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem evalGerm_injective (hB : Extracted (columns F z) B) :
    Function.Injective (evalGerm F z B) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro l hl
  obtain ⟨c, he⟩ := dual_expansion l
  rw [he, map_sum] at hl
  simp only [map_smul, evalGerm_proj] at hl
  have hi : LinearIndependent ℚ (fun i : B => columns F z i) := hB.indep
  have hc := Fintype.linearIndependent_iff.mp hi c hl
  simp [he, hc]

theorem evalGerm_range (hB : Extracted (columns F z) B) :
    (evalGerm F z B).range = span ℚ (Set.range (columns F z)) := by
  rw [← hB.spans]
  apply le_antisymm
  · rintro _ ⟨l, rfl⟩
    obtain ⟨c, he⟩ := dual_expansion l
    rw [he, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul, evalGerm_proj]
      exact Submodule.smul_mem _ _ (subset_span (Set.mem_image_of_mem _ i.property))
  · refine span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨LinearMap.proj (⟨i,hi⟩ : B), rfl⟩

/-- On an ultrafilter, an independent family of germs avoids every
fixed rational hyperplane eventually. -/
theorem eventually_avoids (hB : Extracted (columns F z) B)
    (l : Dual ℚ (B → ℚ)) (hl : l ≠ 0) :
    ∀ᶠ m in F.toFilter, l (fun i : B => z i m) ≠ 0 := by
  apply Ultrafilter.frequently_iff_eventually.mp
  intro h
  apply hl
  apply evalGerm_injective hB
  rw [map_zero]
  exact Germ.coe_eq.mpr (h.mono fun _ hm => not_not.mp hm)

theorem card_eq_of_span (hB : Extracted (columns F z) B)
    (hC : Extracted (columns F w) C)
    (hs : span ℚ (Set.range (columns F w)) = span ℚ (Set.range (columns F z))) :
    B.card = C.card := by
  rw [← hB.finrank_span (Subset.refl _), ← hC.finrank_span (Subset.refl _),
    hB.spans, hC.spans, hs]

/-- A change of extracted basis is represented by a fixed family of linear forms
on the original coordinates. The identity holds simultaneously for all forms. -/
theorem extracted_forms (hB : Extracted (columns F z) B)
    (hC : Extracted (columns F w) C)
    (hs : span ℚ (Set.range (columns F w)) = span ℚ (Set.range (columns F z))) :
    ∃ (e : B ≃ C) (L : B → Dual ℚ (B → ℚ)), LinearIndependent ℚ L ∧
      ∀ᶠ m in F.toFilter, ∀ i, L i (fun j : B => z j m) = w (e i) m := by
  let e : B ≃ C := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, card_eq_of_span hB hC hs])
  have hmem (i : B) : columns F w (e i) ∈ (evalGerm F z B).range := by
    rw [evalGerm_range hB, ← hs]
    exact subset_span (Set.mem_range_self _)
  choose L hL using hmem
  refine ⟨e, L, LinearIndependent.of_comp (evalGerm F z B) ?_,
    eventually_all.mpr (fun i => Germ.coe_eq.mp (hL i))⟩
  have hi : LinearIndependent ℚ (fun j : C => columns F w j) := hC.indep
  rw [show evalGerm F z B ∘ L = (fun j : C => columns F w j) ∘ e from funext hL]
  exact hi.comp _ e.injective

private theorem extracted_sum (hB : Extracted (columns F z) B)
    (hC : Extracted (columns F w) C)
    (hs : span ℚ (Set.range (columns F w)) = span ℚ (Set.range (columns F z)))
    (v : Option Nat.Primes) :
    ∃ L : B → Dual ℚ (B → ℚ), LinearIndependent ℚ L ∧
      ∀ᶠ m in F.toFilter,
        (∑ i, log (av v (L i (fun j : B => z j m)))) = ∑ i ∈ C, log (av v (w i m)) := by
  obtain ⟨e, L, hL, he⟩ := extracted_forms hB hC hs
  refine ⟨L, hL, ?_⟩
  filter_upwards [he] with m hm
  rw [← sum_coe_sort C, ← Equiv.sum_comp e]
  simp only [hm]

variable {N : α → ℝ}

/-- Lemma 2.1 for columns of rational sequences. At each place the list and the
chosen basis may be different. The denominator and height assumptions concern
only the basis of the reference list. The zero-dimensional case is included. -/
theorem basisEstimate_scaled (hN : Tendsto N F.toFilter atTop) (S : Finset Nat.Primes)
    {w : Option Nat.Primes → κ → α → ℚ} {C : Option Nat.Primes → Finset κ}
    (hB : Extracted (columns F z) B)
    (hC : ∀ v ∈ places S, Extracted (columns F (w v)) (C v))
    (hspan : ∀ v ∈ places S,
      span ℚ (Set.range (columns F (w v))) = span ℚ (Set.range (columns F z)))
    {H : ℝ} (hH : 0 < H)
    (hh : ∀ᶠ m in F.toFilter, ∀ i ∈ B, logHeight₁ (z i m) ≤ H * N m)
    {D g : α → ℕ} (hD : ∀ᶠ m in F.toFilter, 0 < D m) (hg : ∀ᶠ m in F.toFilter, 0 < g m)
    (ho : Tendsto (fun m => log (D m) / N m) F.toFilter (𝓝 0))
    (hu : ∀ᶠ m in F.toFilter, ∀ p ∈ S, ¬ p.val ∣ g m)
    (hint : ∀ᶠ m in F.toFilter, ∀ i ∈ B, SIntegral S ((D m : ℚ) * z i m / g m))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in F.toFilter, (B.card : ℝ) * log (g m) ≤
      (∑ v ∈ places S, ∑ i ∈ C v, log (av v (w v i m))) + ε * N m := by
  by_cases h : B.Nonempty
  · let : Nonempty B := h.to_subtype
    have ht (v : Option Nat.Primes) :
        ∃ L : B → Dual ℚ (B → ℚ), v ∈ places S → LinearIndependent ℚ L ∧
          ∀ᶠ m in F.toFilter, (∑ i, log (av v (L i (fun j : B => z j m)))) =
            ∑ i ∈ C v, log (av v (w v i m)) := by
      by_cases hv : v ∈ places S
      · obtain ⟨L, hL⟩ := extracted_sum hB (hC v hv) (hspan v hv) v
        exact ⟨L, fun _ => hL⟩
      · exact ⟨0, fun h' => (hv h').elim⟩
    choose L hL using ht
    have hle := changeOfBasis hN S L (fun v hv => (hL v hv).1)
      (z := fun m (i : B) => z i m) (eventually_avoids hB) hH
      (hh.mono fun _ hm i => hm i i.property) hD hg ho hu
      (hint.mono fun _ hm i => hm i i.property) hε
    rw [Fintype.card_coe] at hle
    filter_upwards [hle, (eventually_all_finset (places S)).mpr
      (fun v hv => (hL v hv).2)] with m hm he
    rw [← sum_congr rfl he]
    exact hm
  · have h0 := Finset.not_nonempty_iff_eq_empty.mp h
    have hC0 (v) (hv : v ∈ places S) : C v = ∅ := by
      rw [← card_eq_zero, ← card_eq_of_span hB (hC v hv) (hspan v hv), h0, card_empty]
    filter_upwards [hN.eventually (eventually_ge_atTop 0)] with m hm
    rw [h0, card_empty, Nat.cast_zero, zero_mul, sum_eq_zero (fun v hv => by
      rw [hC0 v hv, sum_empty]), zero_add]
    exact mul_nonneg hε.le hm

/-- The unscaled estimate used in the comparison of weights. -/
theorem basisEstimate (hN : Tendsto N F.toFilter atTop) (S : Finset Nat.Primes)
    {w : Option Nat.Primes → κ → α → ℚ} {C : Option Nat.Primes → Finset κ}
    (hB : Extracted (columns F z) B)
    (hC : ∀ v ∈ places S, Extracted (columns F (w v)) (C v))
    (hspan : ∀ v ∈ places S,
      span ℚ (Set.range (columns F (w v))) = span ℚ (Set.range (columns F z)))
    {H : ℝ} (hH : 0 < H)
    (hh : ∀ᶠ m in F.toFilter, ∀ i ∈ B, logHeight₁ (z i m) ≤ H * N m)
    (hint : ∀ᶠ m in F.toFilter, ∀ i ∈ B, SIntegral S (z i m))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in F.toFilter, 0 ≤
      (∑ v ∈ places S, ∑ i ∈ C v, log (av v (w v i m))) + ε * N m := by
  have h1 : ∀ᶠ _m in F.toFilter, 0 < (1 : ℕ) := Eventually.of_forall fun _ => Nat.one_pos
  simpa using basisEstimate_scaled hN S hB hC hspan hH hh
    (D := fun _ => 1) (g := fun _ => 1) h1 h1 (by simp)
    (Eventually.of_forall fun _ p _ => p.property.not_dvd_one)
    (by simpa using hint) hε

end FloorRigidity.Adelic
