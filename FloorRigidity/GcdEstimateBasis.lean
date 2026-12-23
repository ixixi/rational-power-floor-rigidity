module

public import FloorRigidity.ScaleSlopes

/-! Adapting a filtered family to a subspace. Minimize the weights of an
extracted basis in the quotient, then subtract lifts of those coordinates.
The resulting columns span the desired subspace and obey the same upper
bounds as the corresponding original columns. -/

@[expose] public section
noncomputable section

namespace FloorRigidity.Filtration

open Finset Submodule
open scoped Classical

variable {V ι : Type*} [AddCommGroup V] [Module ℚ V] [Fintype ι]

/-- Elimination in the quotient produces a spanning family in W, with the
i-th vector in the filtered piece at the weight of the i-th original column. -/
theorem filtered_spanning {W : Submodule ℚ V} {w : ι → V}
    (hW : W ≤ span ℚ (Set.range w)) (s : ι → ℝ) :
    ∃ u : ι → V, span ℚ (Set.range u) = W ∧ ∀ i, u i ∈ lowerSpan w s (s i) := by
  obtain ⟨B,hB⟩ := exists_minimizing (fun i => W.mkQ (w i)) s
  let U := span ℚ (w '' (B : Set ι))
  have hzero (x : V) (hx : x ∈ U) (hxW : x ∈ W) : x = 0 := by
    unfold U at hx
    rw [Set.image_eq_range, mem_span_range_iff_exists_fun] at hx
    obtain ⟨c,rfl⟩ := hx
    have he := (Submodule.Quotient.mk_eq_zero W).mpr hxW
    rw [← mkQ_apply, map_sum] at he
    simp only [map_smul] at he
    have hi : LinearIndependent ℚ (fun i : B => W.mkQ (w i)) := hB.indep
    simp [Fintype.linearIndependent_iff.mp hi c he]
  have lift (i : ι) : ∃ y ∈ U, W.mkQ y = W.mkQ (w i) ∧ y ∈ lowerSpan w s (s i) := by
    let D := B.filter fun j => s j ≤ s i
    have hi : W.mkQ (w i) ∈ map W.mkQ (span ℚ (w '' (D : Set ι))) := by
      rw [map_span, Set.image_image]
      apply hB.lowerSpan_le (s i)
      exact subset_span (Set.mem_image_of_mem _ (le_refl (s i)))
    obtain ⟨y,hy,he⟩ := mem_map.mp hi
    refine ⟨y, span_mono (Set.image_mono ?_) hy, he, span_mono (Set.image_mono ?_) hy⟩
    · exact fun _ h => (mem_filter.mp h).1
    · exact fun _ h => (mem_filter.mp h).2
  choose y hy he ht using lift
  let u := fun i => w i - y i
  have hu : span ℚ (Set.range u) ≤ W := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change w i - y i ∈ W
    rw [← Submodule.Quotient.mk_eq_zero, ← mkQ_apply, map_sub, he, sub_self]
  have hw : span ℚ (Set.range w) ≤ span ℚ (Set.range u) ⊔ U := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_sup.mpr ⟨u i, subset_span (Set.mem_range_self i), y i, hy i, sub_add_cancel _ _⟩
  refine ⟨u, le_antisymm hu ?_, fun i => Submodule.sub_mem _
    (subset_span (Set.mem_image_of_mem _ (le_refl (s i)))) (ht i)⟩
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp (hw (hW hx))
  have h : b ∈ W := by simpa using W.sub_mem hx (hu ha)
  rwa [hzero b hb h, add_zero]

end FloorRigidity.Filtration

namespace FloorRigidity.Adelic

open Filter Topology Real Filtration Finset Submodule
open scoped Classical

variable {F : Ultrafilter ℕ} {v : Option Nat.Primes} {s t : ℝ} {x y : ℕ → ℚ}

private theorem slope_mono (h : SlopeBound F (fun m => m) v x s) (hst : s ≤ t) :
    SlopeBound F (fun m => m) v x t := by
  intro δ hδ
  filter_upwards [h δ hδ] with m hm hn
  exact (hm hn).trans (mul_le_mul_of_nonneg_right (add_le_add_left hst _) (Nat.cast_nonneg _))

private theorem slope_const (hF : F.toFilter ≤ atTop) (q : ℚ) :
    SlopeBound F (fun m => m) v (fun _ => q) 0 := by
  intro δ hδ
  filter_upwards [((tendsto_natCast_atTop_atTop.mono_left hF).const_mul_atTop hδ).eventually
    (eventually_ge_atTop (log (av v q)))] with _ hm _
  simpa using hm

private theorem slope_exp (h : SlopeBound F (fun m => m) v x s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in F.toFilter, av v (x m) ≤ exp ((s + δ) * m) := by
  filter_upwards [h δ hδ] with m hm
  by_cases hn : x m = 0
  · rw [hn, map_zero]
    exact (exp_pos _).le
  exact (log_le_iff_le_exp ((av v).pos hn)).mp (hm hn)

private theorem slope_add (hF : F.toFilter ≤ atTop)
    (hx : SlopeBound F (fun m => m) v x s) (hy : SlopeBound F (fun m => m) v y s) :
    SlopeBound F (fun m => m) v (fun m => x m + y m) s := by
  intro δ hδ
  have ht := ((tendsto_natCast_atTop_atTop.mono_left hF).const_mul_atTop (half_pos hδ)).eventually
    (eventually_ge_atTop (log 2))
  filter_upwards [slope_exp hx (half_pos hδ), slope_exp hy (half_pos hδ), ht] with m ha hb hc hn
  apply (log_le_iff_le_exp ((av v).pos hn)).mpr
  refine ((av v).add_le _ _).trans ((add_le_add ha hb).trans ?_)
  rw [← two_mul, show (s + δ) * (m : ℝ) = δ / 2 * m + (s + δ / 2) * m by ring, exp_add]
  exact mul_le_mul_of_nonneg_right ((log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mp hc)
    (exp_pos _).le

theorem slope_of_lowerSpan {ι : Type*} {w : ι → ℕ → ℚ} {d : ι → ℝ}
    (hF : F.toFilter ≤ atTop)
    (hw : ∀ i, SlopeBound F (fun m => m) v (w i) (d i))
    {g : Germ F.toFilter ℚ} (hg : g ∈ lowerSpan (columns F w) d s) :
    ∃ y : ℕ → ℚ, (y : Germ F.toFilter ℚ) = g ∧ SlopeBound F (fun m => m) v y s := by
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨i,hi,rfl⟩ := h
    exact ⟨w i,rfl,slope_mono (hw i) hi⟩
  | zero =>
    exact ⟨fun _ => 0,rfl,fun _ _ => Eventually.of_forall fun _ h => (h rfl).elim⟩
  | add a b _ _ ha hb =>
    obtain ⟨u,rfl,hu⟩ := ha
    obtain ⟨y,rfl,hy⟩ := hb
    exact ⟨_,rfl,slope_add hF hu hy⟩
  | smul q a _ ha =>
    obtain ⟨u,rfl,hu⟩ := ha
    refine ⟨fun m => q * u m, rfl, ?_⟩
    simpa only [zero_add] using (slope_const hF q).mul hu

/-- Extract a basis of any subspace whose local rates are a sublist of
the ambient rates. It suffices that the ambient columns span the subspace. -/
theorem basis_with_slopes {ι : Type*} [Fintype ι] {w : ι → ℕ → ℚ} {d : ι → ℝ}
    (hF : F.toFilter ≤ atTop)
    (hw : ∀ i, SlopeBound F (fun m => m) v (w i) (d i))
    {W : Submodule ℚ (Germ F.toFilter ℚ)} (hW : W ≤ span ℚ (Set.range (columns F w))) :
    ∃ (u : ι → ℕ → ℚ) (B : Finset ι), Extracted (columns F u) B ∧
      span ℚ (Set.range (columns F u)) = W ∧ ∀ i, SlopeBound F (fun m => m) v (u i) (d i) := by
  obtain ⟨x,hx,hs⟩ := filtered_spanning hW d
  choose u hu ht using fun i => slope_of_lowerSpan hF hw (hs i)
  have he : columns F u = x := funext hu
  obtain ⟨B,hB⟩ := exists_extracted (columns F u)
  exact ⟨u,B,hB,by rw [he,hx],ht⟩

end FloorRigidity.Adelic
