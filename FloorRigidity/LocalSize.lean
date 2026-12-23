module

public import FloorRigidity.Separation

/-! The substitution of one linear combination into a full system of
columns whose local upper bounds sum to zero. -/

@[expose] public section
noncomputable section
namespace FloorRigidity
open Filter Topology Height Real Finset Adelic Submodule
open scoped Classical

namespace Adelic

variable {F : Ultrafilter ℕ} {ι : Type} [Fintype ι] {f : ι → ℕ → ℚ}

theorem combination_germ (c : ι → ℚ) :
    ((fun m ↦ ∑ i, c i * f i m : ℕ → ℚ) : Germ F.toFilter ℚ) =
      ∑ i, c i • columns F f i := by
  have e : (fun m ↦ ∑ i, c i * f i m : ℕ → ℚ) = ∑ i, c i • f i := by
    ext m
    simp [Finset.sum_apply]
  rw [e]
  exact map_sum (Germ.coeRingHom F.toFilter (R := ℚ)) (fun i ↦ c i • f i) _

private theorem replace_column (hi : LinearIndependent ℚ (columns F f))
    {c : ι → ℚ} {j : ι} (hc : c j ≠ 0) :
    let g := Function.update f j (fun m ↦ ∑ i, c i * f i m)
    LinearIndependent ℚ (columns F g) ∧
    span ℚ (Set.range (columns F g)) = span ℚ (Set.range (columns F f)) := by
  intro g
  have he : columns F g = Function.update (columns F f) j (∑ i, c i • columns F f i) := by
    funext i
    by_cases h : i = j
    · subst i
      simp only [g, columns, Function.update_self]
      exact combination_germ c
    · simp only [g, columns, Function.update_of_ne h]
  rw [he]
  have h := hi.update j (∑ i, c i • columns F f i) (by
    refine ⟨1, one_mem _, Finsupp.equivFunOnFinite.symm c, ?_, ?_⟩
    · simpa [mem_nonZeroDivisors_iff_ne_zero] using hc
    · rw [one_smul, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp)
  let _ := FiniteDimensional.span_of_finite ℚ (Set.finite_range (columns F f))
  refine ⟨h, eq_of_le_of_finrank_eq ?_ ((finrank_span_eq_card h).trans
    (finrank_span_eq_card hi).symm)⟩
  apply span_le.mpr
  rintro _ ⟨i, rfl⟩
  by_cases he : i = j
  · subst i
    rw [Function.update_self]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (subset_span (Set.mem_range_self i))
  · rw [Function.update_of_ne he]
    exact subset_span (Set.mem_range_self i)

theorem extracted_univ {V : Type*} [AddCommGroup V] [Module ℚ V]
    {x : ι → V} (h : LinearIndependent ℚ x) : Filtration.Extracted x univ :=
  ⟨h.linearIndepOn _, by simp⟩

/-- In the equality case for the sum of upper bounds, replacing any
column with nonzero coefficient cannot decrease its slope. -/
theorem local_lower {S : Finset Nat.Primes} {w : Option Nat.Primes → ι → ℕ → ℚ}
    {s : Option Nat.Primes → ι → ℝ} (hF : F.toFilter ≤ atTop)
    (hf : LinearIndependent ℚ (columns F f))
    (hint : ∀ i, Controlled F S (f i))
    (hw : ∀ v, LinearIndependent ℚ (columns F (w v)))
    (hs : ∀ v, span ℚ (Set.range (columns F (w v))) = span ℚ (Set.range (columns F f)))
    (hb : ∀ v i, SlopeBound F (fun m ↦ m) v (w v i) (s v i))
    (hz : (∑ v ∈ places S, ∑ i, s v i) = 0)
    {v : Option Nat.Primes} (hv : v ∈ places S)
    {c : ι → ℚ} {j : ι} (hc : c j ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in F.toFilter, (s v j - δ) * m ≤ log (av v (∑ i, c i * w v i m)) := by
  by_contra he
  have hbad := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp he)
  let y := fun m ↦ ∑ i, c i * w v i m
  let W := fun u ↦ if u = v then Function.update (w v) j y else w u
  let t := fun u i ↦ s u i - if u = v then (if i = j then δ else 0) else 0
  have hr := replace_column (hw v) hc
  have hi (u) : LinearIndependent ℚ (columns F (W u)) ∧
      span ℚ (Set.range (columns F (W u))) = span ℚ (Set.range (columns F f)) := by
    by_cases h : u = v
    · subst u
      simp only [W, ite_true]
      exact ⟨hr.1, hr.2.trans (hs v)⟩
    · simp only [W, h, ite_false]
      exact ⟨hw u, hs u⟩
  have hb' (u i) : SlopeBound F (fun m ↦ m) u (W u i) (t u i) := by
    by_cases hv' : u = v
    · subst u
      by_cases hj : i = j
      · subst i
        simp only [W, t, ite_true, Function.update_self]
        intro η hη
        filter_upwards [hbad] with m hm
        intro _
        unfold y
        linarith [not_le.mp hm, mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) m)]
      · simpa [W, t, hj] using hb v i
    · simpa [W, t, hv'] using hb u i
  obtain ⟨H, Q, hH, hh, hQ, ho, hg⟩ := Controlled.uniform hF hint
  have h := sum_slopes_nonneg (F := F) (N := fun m : ℕ ↦ (m : ℝ)) (w := W) (s := t)
    (C := fun _ ↦ univ) (tendsto_natCast_atTop_atTop.mono_left hF) S
    (extracted_univ hf) (fun u _ ↦ extracted_univ (hi u).1)
    (fun u _ ↦ (hi u).2) hH (hh.mono fun _ h i _ ↦ h i)
    hQ ho (hg.mono fun _ h i _ ↦ h i) (fun u _ i _ ↦ hb' u i)
  have e (u) : (∑ i, t u i) = (∑ i, s u i) - if u = v then δ else 0 := by
    by_cases hu : u = v <;> simp [t, hu, sum_sub_distrib]
  simp only [e, sum_sub_distrib, hz, sum_ite_eq', hv, ite_true] at h
  linarith

end Adelic

namespace Base

variable (A : Base) {F : Ultrafilter ℕ} {I κ σ : Type} [Fintype I] [Fintype κ]
    [Fintype σ] [DecidableEq σ] {g : I → ℕ → ℚ} {n : κ → ℕ → ℕ} {k : σ → ℕ → ℕ}
    {ρ : κ → ℝ} {r : σ → ℝ}

def localBox (N : ℕ) (g : I → ℕ → ℚ) (n : κ → ℕ → ℕ) (k : σ → ℕ → ℕ)
    (v : Option Nat.Primes) : (I × κ) × Filtration.Box σ N → ℕ → ℚ :=
  box N (fun i : I × κ ↦ fun m ↦ g i.1 m * (A.X (n i.2 m))⁻¹)
    (fun j m ↦ (A.P (k j m) : ℚ) / A.X (k j m) - if v = none then 1 else 0)

theorem slope_sum {S : Finset Nat.Primes} (h : A.primes ⊆ S) :
    (∑ v ∈ places S, A.slope v) = 0 := by
  have e := A.logPart_X h 1
  simp only [logPart, X, pow_one] at e
  simp only [slope, map_inv₀, log_inv, sum_neg_distrib, e, neg_zero]

attribute [local instance] germAlgebra

/-- Every nonzero term gives a lower bound, so one can use a term of
maximal upper weight at the specified place. -/
theorem localBox_lower (hF : F.toFilter ≤ atTop)
    (hg : ∀ i, Tendsto (fun m ↦ logHeight₁ (g i m) / (m : ℝ)) F.toFilter (𝓝 0))
    (hi : LinearIndependent ℚ (columns F g))
    (hn : ∀ i, Tendsto (fun m ↦ (n i m : ℝ) / m) F.toFilter (𝓝 (ρ i)))
    (hinj : Function.Injective ρ)
    (hk : ∀ j, Tendsto (fun m ↦ (k j m : ℝ) / m) F.toFilter (𝓝 (r j)))
    (hki : Function.Injective r) (hr : ∀ j, 0 < r j) (N : ℕ) (v : Option Nat.Primes)
    {c : (I × κ) × Filtration.Box σ N → ℚ} {i : (I × κ) × Filtration.Box σ N}
    (hc : c i ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in F.toFilter, (Filtration.weight N (fun u : I × κ ↦ ρ u.2) r i * A.slope v - δ) *
      m ≤ log (av v (∑ j, c j * A.localBox N g n k v j m)) := by
  let S := A.primes ∪ v.toFinset
  have hv : v ∈ places S := by cases v <;> simp [S]
  have hS : A.primes ⊆ S := subset_union_left
  let G := fun i : I × κ ↦ fun m ↦ g i.1 m * (A.X (n i.2 m))⁻¹
  let V := fun j m ↦ (A.P (k j m) : ℚ) / A.X (k j m)
  let W := fun u j m ↦ V j m - if u = (none : Option Nat.Primes) then 1 else 0
  let d := fun i : I × κ ↦ ρ i.2
  let D := Filtration.weight N d r
  have hf : LinearIndependent ℚ (columns F (box N G V)) := by
    rw [box_columns]
    exact A.scaleBoxes F hF g n k ρ r hg hi hn hinj hk hki hr N
  have hint (i : (I × κ) × Filtration.Box σ N) : Controlled F S (box N G V i) := by
    have h₁ : Controlled F A.primes (G i.1) :=
      (Controlled.small hF (hg _)).mul (Controlled.invX A hF (hn _))
    have h₂ (j : σ) : Controlled F A.primes (V j) := by
      simp only [V, div_eq_mul_inv]
      exact (Controlled.floorX A hF (hk j)).mul (Controlled.invX A hF (hk j))
    obtain ⟨H, Q, hH, hh, hQ, ho, he⟩ :=
      h₁.mul (Controlled.prod fun j ↦ (h₂ j).pow (i.2 j : ℕ))
    exact ⟨H, Q, hH, hh, hQ, ho, he.mono fun _ h p hp ↦ h p (fun h ↦ hp (hS h))⟩
  have hs (u) : span ℚ (Set.range (columns F (A.localBox N g n k u))) =
      span ℚ (Set.range (columns F (box N G V))) := by
    change span ℚ (Set.range (columns F (box N G (W u)))) = _
    rw [box_columns, box_columns]
    cases u with
    | some p => simp [W]
    | none =>
      have he : columns F (W none) = fun j ↦ columns F V j - 1 := rfl
      rw [he]
      exact (span_eq_of_lowerSpan
        (Filtration.lowerSpan_shift hr (columns F G) (columns F V) d N)).symm
  have hw (u) : LinearIndependent ℚ (columns F (A.localBox N g n k u)) := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    change _ = Module.finrank ℚ (span ℚ (Set.range (columns F (A.localBox N g n k u))))
    rw [hs, finrank_span_eq_card hf]
  have hu (u : Option Nat.Primes) (i : I × κ) :
      SlopeBound F (fun m ↦ m) u (G i) (d i * A.slope u) := by
    simpa only [zero_add] using (SlopeBound.small hF (hg i.1)).mul (A.invX_bound u hF (hn i.2))
  have hb (u i) : SlopeBound F (fun m ↦ m) u (A.localBox N g n k u i)
      (D i * A.slope u) := by
    refine A.box_bound (V := W u) N hF (hu u) ?_ i
    intro j
    cases u with
    | none => exact A.shifted_bound hF (hk j)
    | some p => simpa [W, V] using A.floor_ratio_bound p hF (hk j)
  refine local_lower hF hf hint hw hs hb ?_ hv hc hδ
  rw [sum_comm]
  simp only [← mul_sum, A.slope_sum hS, mul_zero, sum_const_zero]

end Base
end FloorRigidity
