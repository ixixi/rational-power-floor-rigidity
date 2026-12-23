module

public import FloorRigidity.BasisEstimate

/-! The comparison of weights in Theorem 2.2. The finite places are split into
two disjoint sets with prescribed total slopes. Only the shifted columns are
estimated at infinity. -/

@[expose] public section

noncomputable section
namespace FloorRigidity.Adelic

open Filter Module Submodule Finset Real Height Topology Filtration
open scoped Classical

variable {α ι κ : Type*} {F : Ultrafilter α} {N : α → ℝ}

/-- The logarithmic upper bound at one place. At zeros it is vacuous,
as is the corresponding multiplicative upper bound. -/
def SlopeBound (F : Ultrafilter α) (N : α → ℝ) (v : Option Nat.Primes)
    (x : α → ℚ) (s : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ m in F.toFilter, x m ≠ 0 → log (av v (x m)) ≤ (s + δ) * N m

theorem SlopeBound.eventually {v : Option Nat.Primes} {x : α → ℚ} {s : ℝ}
    (h : SlopeBound F N v x s) (hx : (x : Germ F.toFilter ℚ) ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in F.toFilter, log (av v (x m)) ≤ (s + δ) * N m := by
  have hn : ∀ᶠ m in F.toFilter, x m ≠ 0 := by
    apply Ultrafilter.frequently_iff_eventually.mp
    exact fun h' => hx (Germ.coe_eq.mpr (h'.mono fun _ hm => not_not.mp hm))
  filter_upwards [hn, h δ hδ] with _ hm h' using h' hm

/-- Passing to the limit in the estimate over the selected bases. No
uniformity of the local bounds in the positive margin is needed. -/
theorem sum_slopes_nonneg (hN : Tendsto N F.toFilter atTop) (S : Finset Nat.Primes)
    {z : ι → α → ℚ} {w : Option Nat.Primes → κ → α → ℚ}
    {B : Finset ι} {C : Option Nat.Primes → Finset κ}
    (hB : Extracted (columns F z) B)
    (hC : ∀ v ∈ places S, Extracted (columns F (w v)) (C v))
    (hspan : ∀ v ∈ places S,
      span ℚ (Set.range (columns F (w v))) = span ℚ (Set.range (columns F z)))
    {H : ℝ} (hH : 0 < H)
    (hh : ∀ᶠ m in F.toFilter, ∀ i ∈ B, logHeight₁ (z i m) ≤ H * N m)
    {Q : α → ℕ} (hQ : ∀ᶠ m in F.toFilter, 0 < Q m)
    (ho : Tendsto (fun m => log (Q m) / N m) F.toFilter (𝓝 0))
    (hint : ∀ᶠ m in F.toFilter, ∀ i ∈ B, SIntegral S ((Q m : ℚ) * z i m))
    {s : Option Nat.Primes → κ → ℝ}
    (hs : ∀ v ∈ places S, ∀ i ∈ C v, SlopeBound F N v (w v i) (s v i)) :
    0 ≤ ∑ v ∈ places S, ∑ i ∈ C v, s v i := by
  let f (δ : ℝ) := (∑ v ∈ places S, ∑ i ∈ C v, (s v i + δ)) + δ
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact (tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ =>
      tendsto_const_nhds.add tendsto_id).add tendsto_id
  suffices h : 0 ≤ f 0 by simpa [f] using h
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  have hle : ∀ᶠ m in F.toFilter, 0 ≤
      (∑ v ∈ places S, ∑ i ∈ C v, log (av v (w v i m))) + δ * N m := by
    simpa using basisEstimate_scaled hN S hB hC hspan hH hh hQ
      (g := fun _ => 1) (Eventually.of_forall fun _ => Nat.one_pos) ho
      (Eventually.of_forall fun _ p _ => p.property.not_dvd_one)
      (by simpa using hint) hδ
  have hup : ∀ᶠ m in F.toFilter, ∀ v ∈ places S, ∀ i ∈ C v,
      log (av v (w v i m)) ≤ (s v i + δ) * N m :=
    (eventually_all_finset _).mpr fun v hv => (eventually_all_finset _).mpr fun i hi =>
      (hs v hv i hi).eventually ((hC v hv).indep.ne_zero hi) hδ
  obtain ⟨m, hm, hlow, hhigh⟩ :=
    ((hN.eventually (eventually_gt_atTop 0)).and (hle.and hup)).exists
  apply nonneg_of_mul_nonneg_left _ hm
  unfold f
  rw [add_mul, sum_mul]
  refine hlow.trans (add_le_add_left (sum_le_sum fun v hv => ?_) _)
  rw [sum_mul]
  exact sum_le_sum (hhigh v hv)

/-- The full column spaces agree if the filtered pieces agree. -/
theorem span_eq_of_lowerSpan {V : Type*} [AddCommGroup V] [Module ℚ V]
    {v w : ι → V} {D : ι → ℝ} (hfil : ∀ d, lowerSpan v D d = lowerSpan w D d) :
    span ℚ (Set.range v) = span ℚ (Set.range w) := by
  have hle {x y : ι → V} (h : ∀ d, lowerSpan x D d = lowerSpan y D d) :
      span ℚ (Set.range x) ≤ span ℚ (Set.range y) := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : x i ∈ lowerSpan x D (D i) := subset_span (Set.mem_image_of_mem x (le_refl (D i)))
    rw [h] at hi
    exact span_mono (Set.image_subset_range _ _) hi
  exact le_antisymm (hle hfil) (hle fun d => (hfil d).symm)

private def selected (S₁ : Finset Nat.Primes) (B C E : Finset ι) :
    Option Nat.Primes → Finset ι
  | none => E
  | some p => if p ∈ S₁ then B else C

private theorem selected_sum {S₁ S₂ : Finset Nat.Primes} (hd : Disjoint S₁ S₂)
    (B C E : Finset ι) (D : ι → ℝ) {t : Option Nat.Primes → ℝ} {a b : ℝ}
    (ht : t none = -a) (h₁ : (∑ p ∈ S₁, t (some p)) = a + b)
    (h₂ : (∑ p ∈ S₂, t (some p)) = -b) :
    (∑ v ∈ places (S₁ ∪ S₂), ∑ i ∈ selected S₁ B C E v, D i * t v) =
      (∑ i ∈ B, D i) * (a + b) - (∑ i ∈ C, D i) * b - (∑ i ∈ E, D i) * a := by
  rw [places, sum_insert (by simp), sum_image (fun _ _ _ _ h => Option.some.inj h),
    sum_union hd]
  have he (S T : Finset Nat.Primes) (J : Finset ι) (hJ : ∀ p ∈ S, selected T B C E (some p) = J) :
      (∑ p ∈ S, ∑ i ∈ selected T B C E (some p), D i * t (some p)) =
      (∑ i ∈ J, D i) * (∑ p ∈ S, t (some p)) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun p hp => by rw [hJ p hp, sum_mul]
  rw [he S₁ S₁ B (fun p hp => by simp [selected, hp]),
    he S₂ S₁ C (fun p hp => by simp [selected, disjoint_left.mp hd.symm hp]),
    selected, ht, ← sum_mul, h₁, h₂]
  ring

variable {z w : ι → α → ℚ} {D : ι → ℝ} {S₁ S₂ : Finset Nat.Primes}
  {t : Option Nat.Primes → ℝ} {a b H : ℝ} {Q : α → ℕ}

/-- Compare the weights of arbitrary extracted bases. Use the first basis
at primes dividing the numerator, the second at primes dividing the denominator,
and the shifted basis at infinity. -/
theorem comparison_of_slopes (hN : Tendsto N F.toFilter atTop)
    (hd : Disjoint S₁ S₂) (ht : t none = -a)
    (h₁ : (∑ p ∈ S₁, t (some p)) = a + b) (h₂ : (∑ p ∈ S₂, t (some p)) = -b)
    (hspan : span ℚ (Set.range (columns F z)) = span ℚ (Set.range (columns F w)))
    (hH : 0 < H) (hh : ∀ᶠ m in F.toFilter, ∀ i, logHeight₁ (z i m) ≤ H * N m)
    (hQ : ∀ᶠ m in F.toFilter, 0 < Q m)
    (ho : Tendsto (fun m => log (Q m) / N m) F.toFilter (𝓝 0))
    (hint : ∀ᶠ m in F.toFilter, ∀ i, SIntegral (S₁ ∪ S₂) ((Q m : ℚ) * z i m))
    (hz : ∀ p ∈ S₁ ∪ S₂, ∀ i, SlopeBound F N (some p) (z i) (D i * t (some p)))
    (hw : ∀ i, SlopeBound F N none (w i) (D i * t none)) :
    Comparison (columns F z) (columns F w) D a b := by
  intro B C E hB hC hE
  let x : Option Nat.Primes → ι → α → ℚ := fun v => v.elim w (fun _ => z)
  have hb (v : Option Nat.Primes) (_hv : v ∈ places (S₁ ∪ S₂)) :
      Extracted (columns F (x v)) (selected S₁ B C E v) := by
    cases v with
    | none => exact hE
    | some p =>
      rw [selected]
      split
      · exact hB
      · exact hC
  have hs (v : Option Nat.Primes) (_hv : v ∈ places (S₁ ∪ S₂)) :
      span ℚ (Set.range (columns F (x v))) = span ℚ (Set.range (columns F z)) := by
    cases v with
    | none => exact hspan.symm
    | some => rfl
  rw [← selected_sum hd B C E D ht h₁ h₂]
  refine sum_slopes_nonneg hN (S₁ ∪ S₂) (w := x) hB hb hs hH
    (hh.mono fun _ hm i _ => hm i) hQ ho (hint.mono fun _ hm i _ => hm i)
    (s := fun v i => D i * t v) ?_
  rintro (_ | p) hv i _
  · exact hw i
  · exact hz p (some_mem_places.mp hv) i

/-- The comparison when the two lists have the same filtration and the
reference columns are already integral outside the chosen places. -/
theorem comparison_of_lowerSpan (hN : Tendsto N F.toFilter atTop)
    (hd : Disjoint S₁ S₂) (ht : t none = -a)
    (h₁ : (∑ p ∈ S₁, t (some p)) = a + b) (h₂ : (∑ p ∈ S₂, t (some p)) = -b)
    (hfil : ∀ d, lowerSpan (columns F z) D d = lowerSpan (columns F w) D d)
    (hH : 0 < H) (hh : ∀ᶠ m in F.toFilter, ∀ i, logHeight₁ (z i m) ≤ H * N m)
    (hint : ∀ᶠ m in F.toFilter, ∀ i, SIntegral (S₁ ∪ S₂) (z i m))
    (hz : ∀ p ∈ S₁ ∪ S₂, ∀ i, SlopeBound F N (some p) (z i) (D i * t (some p)))
    (hw : ∀ i, SlopeBound F N none (w i) (D i * t none)) :
    Comparison (columns F z) (columns F w) D a b :=
  comparison_of_slopes hN hd ht h₁ h₂ (span_eq_of_lowerSpan hfil) hH hh
    (Q := fun _ => 1) (Eventually.of_forall fun _ => Nat.one_pos) (by simp)
    (by simpa using hint) hz hw

/-- Every rational relation between columns in either list splits by weight.
This includes a common denominator of sublinear logarithmic height. -/
theorem splits_of_slopes [Fintype ι] (hN : Tendsto N F.toFilter atTop)
    (ha : 0 < a) (hb : 0 < b) (hd : Disjoint S₁ S₂) (ht : t none = -a)
    (h₁ : (∑ p ∈ S₁, t (some p)) = a + b) (h₂ : (∑ p ∈ S₂, t (some p)) = -b)
    (hfil : ∀ d, lowerSpan (columns F z) D d = lowerSpan (columns F w) D d)
    (hH : 0 < H) (hh : ∀ᶠ m in F.toFilter, ∀ i, logHeight₁ (z i m) ≤ H * N m)
    (hQ : ∀ᶠ m in F.toFilter, 0 < Q m)
    (ho : Tendsto (fun m => log (Q m) / N m) F.toFilter (𝓝 0))
    (hint : ∀ᶠ m in F.toFilter, ∀ i, SIntegral (S₁ ∪ S₂) ((Q m : ℚ) * z i m))
    (hz : ∀ p ∈ S₁ ∪ S₂, ∀ i, SlopeBound F N (some p) (z i) (D i * t (some p)))
    (hw : ∀ i, SlopeBound F N none (w i) (D i * t none)) :
    Splits (columns F z) D ∧ Splits (columns F w) D :=
  splits_of_comparison ha hb hfil (comparison_of_slopes hN hd ht h₁ h₂
    (span_eq_of_lowerSpan hfil) hH hh hQ ho hint hz hw)

end FloorRigidity.Adelic
