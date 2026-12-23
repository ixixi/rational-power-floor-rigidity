module

public import FloorRigidity.RelationsPlaces
public import FloorRigidity.Separation
public import FloorRigidity.FixedBridge

/-! # The quotient weight estimate of Lemma 4.1

The finite choice of leading labels can be made independently at each
place. On the common ultrafilter they are fixed before applying the rational
change-of-basis inequality. Summing first over places cancels the weight
of X for each monomial in both the ambient and the multiplier windows. -/

@[expose] public section

noncomputable section
namespace FloorRigidity.Relation

open Filter Finset MvPolynomial Adelic Filtration Real
open scoped Classical

variable {A : Base} {J s M D m : ℕ} [Weights J] {F : Ultrafilter ℕ} {u : ℕ → Fin s → ℤ}
    {G : Fin s → Form J} {T : Set ℕ}

def term (A : Base) (v : Place) (m : ℕ) (a : Exp J) : ℝ := a none * localX A v m

omit [Weights J] in
theorem term_add (A : Base) (v : Place) (m : ℕ) (a b : Exp J) :
    term A v m (a + b) = term A v m a + term A v m b := by
  simp [term, add_mul]

structure Leading (A : Base) (v : Place) (m : ℕ) (u : Fin s → ℤ)
    (G : Fin s → Form J) (x : Label J s) : Prop where
  leads : Leads (term A v m) (shift J (chart v) (G x.1)) x.2
  dominates : ∀ i, ∀ a ∈ (shift J (chart v) (G i)).support,
    localWeight A v m u (i,a) ≤ localWeight A v m u x

theorem exists_leading (A : Base) (v : Place) (m : ℕ) (u : Fin s → ℤ)
    (hG : ∃ i, G i ≠ 0) (hD : relationDegree G ≤ M) :
    ∃ x ∈ rows J s M, Leading A v m u G x := by
  let g := fun j ↦ shift J (chart v) (G j)
  let L := (rows J s M).filter fun x ↦ x.2 ∈ (g x.1).support
  have mem {i : Fin s} {a : Exp J} (ha : a ∈ (g i).support) : (i,a) ∈ L :=
    mem_filter.mpr ⟨mem_rows.mpr (((fits_relationDegree G i).shifted (chart v) _ ha).trans hD), ha⟩
  have hL : L.Nonempty := by
    obtain ⟨i, hi⟩ := hG
    have hn : g i ≠ 0 := (map_ne_zero_iff _ (shift_injective _)).mpr hi
    obtain ⟨a, ha⟩ := support_nonempty.mpr hn
    exact ⟨_, mem ha⟩
  obtain ⟨⟨i,a⟩, hx, hmax⟩ := L.exists_max_image (localWeight A v m u) hL
  have ha : a ∈ (g i).support := (mem_filter.mp hx).2
  obtain ⟨b, hb⟩ := exists_leads (term A v m) (support_nonempty.mp ⟨a, ha⟩)
  refine ⟨(i,b), (mem_filter.mp (mem hb.1)).1, hb, ?_⟩
  intro j c hc
  exact (hmax _ (mem hc)).trans (add_le_add_right (hb.max ha) _)

theorem fixed_leaders (A : Base) (F : Ultrafilter ℕ) (u : ℕ → Fin s → ℤ)
    (hG : ∃ i, G i ≠ 0) (hD : relationDegree G ≤ M) :
    ∃ x : Place → Label J s, ∀ v, ∀ᶠ m in F.toFilter, Leading A v m (u m) G (x v) := by
  have h (v : Place) : ∃ x ∈ rows J s M, ∀ᶠ m in F.toFilter, Leading A v m (u m) G x :=
    (Ultrafilter.eventually_exists_mem_iff (rows J s M).finite_toSet).mp
      (Eventually.of_forall fun m ↦ exists_leading A v m (u m) hG hD)
  choose x _ hx using h
  exact ⟨x, hx⟩

theorem leading_basis (hF : F.toFilter ≤ atTop) (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hrel : GeneratesRelations A T u G) (hD : relationDegree G ≤ M)
    {v : Place} {x : Label J s} (h : ∀ᶠ m in F.toFilter, Leading A v m (u m) G x) :
    Extracted (columns F (data A J M u (chart v)))
      (kept M (relationDegree G) x.1 x.2) := by
  obtain ⟨m, hm⟩ := h.exists
  exact extracted_kept hF hT hrel hD (term_add A v m) hm.leads

theorem sum_localX (A : Base) (m : ℕ) :
    ∑ v ∈ places A.primes, localX A v m = 0 :=
  A.logPart_X (Finset.Subset.refl _) m

theorem sum_rows (A : Base) (J M m : ℕ) [Weights J] (u : Fin s → ℤ) :
    (∑ v ∈ places A.primes, ∑ x ∈ rows J s M, localWeight A v m u x) =
      monomialCount (floorWeights J) M *
        ((∑ i, log |(u i : ℝ)|) + ∑ p ∈ A.primes, ∑ i, finiteLog p (u i)) := by
  rw [sum_comm, rows, sum_product]
  simp only [localWeight, sum_add_distrib, ← Finset.mul_sum, sum_localX,
    mul_zero, add_zero, sum_const, nsmul_eq_mul, window_card]
  rw [sum_comm, places, sum_insert (by simp),
    sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  simp only [av_none, Rat.cast_intCast, av_some, finiteLog]

theorem sum_deleted (A : Base) (M D m : ℕ) (u : Fin s → ℤ) (x : Place → Label J s) :
    (∑ v ∈ places A.primes, ∑ y ∈ deleted M D (x v).1 (x v).2, localWeight A v m u y) =
      monomialCount (floorWeights J) (M - D) *
        (∑ v ∈ places A.primes, localWeight A v m u (x v)) := by
  have eq (v : Place) (b : Exp J) :
      localWeight A v m u (pivot (x v).1 (x v).2 b) =
      localWeight A v m u (x v) + b none * localX A v m := by
    change localWeight A v m u ((x v).1, b + (x v).2) = _
    simp only [localWeight, Finsupp.add_apply, Nat.cast_add]
    ring
  simp only [deleted, sum_map, eq]
  rw [sum_comm]
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_localX, mul_zero, add_zero,
    sum_const, nsmul_eq_mul, window_card]

theorem sum_kept (A : Base) (m : ℕ) (u : Fin s → ℤ) {x : Place → Label J s}
    (hD : D ≤ M) (hx : ∀ v ∈ places A.primes, wt (x v).2 ≤ D) :
    (∑ v ∈ places A.primes, ∑ y ∈ kept M D (x v).1 (x v).2, localWeight A v m u y) =
      monomialCount (floorWeights J) M *
        ((∑ i, log |(u i : ℝ)|) + ∑ p ∈ A.primes, ∑ i, finiteLog p (u i)) -
      monomialCount (floorWeights J) (M - D) *
        (localWeight A none m u (x none) +
          ∑ p ∈ A.primes, localWeight A (some p) m u (x (some p))) := by
  have eq : (∑ v ∈ places A.primes, localWeight A v m u (x v)) =
      localWeight A none m u (x none) +
        ∑ p ∈ A.primes, localWeight A (some p) m u (x (some p)) := by
    rw [places, sum_insert (by simp), sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  rw [← eq, ← sum_rows A J M m u, ← sum_deleted A M D m u x, eq_sub_iff_add_eq,
    ← sum_add_distrib]
  exact sum_congr rfl fun v hv ↦ sum_sdiff (deleted_subset hD (hx v hv))

theorem weights_at {x : Place → Label J s}
    (hx : ∀ v ∈ places A.primes, Leading A v m (u m) G (x v)) :
    RelationWeightsAt A m A.primes (u m) G (localWeight A none m (u m) (x none))
      (fun p ↦ localWeight A (some p) m (u m) (x (some p))) := by
  constructor
  · intro i a ha
    have h := (hx none (none_mem_places _)).dominates i a (by simpa [chart] using ha)
    simpa only [localWeight, localX, av_none, Rat.cast_intCast,
      abs_of_pos (by exact_mod_cast A.X_pos m : (0 : ℝ) < (A.X m : ℝ))] using h
  · intro p hp i a ha
    have h := (hx (some p) (some_mem_places.mpr hp)).dominates i a (by simpa [chart] using ha)
    simpa only [localWeight, localX, av_some, finiteLog] using h

/-- A single family of independent bases, with one at each place.
The reference columns use the unshifted coordinates. -/
theorem basis_lower (hF : F.toFilter ≤ atTop) {ε : ℝ} (he : 0 < ε)
    (hsmall : ∀ᶠ m in F.toFilter, Small A ε m (u m)) {C : Place → Finset (Label J s)}
    (hc : ∀ v, Extracted (columns F (data A J M u (chart v))) (C v))
    (hsub : ∀ v, C v ⊆ rows J s M) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m in F.toFilter, -δ * log (A.X m : ℝ) ≤
      ∑ v ∈ places A.primes, ∑ x ∈ C v, localWeight A v m (u m) x := by
  let r := log ((A.a : ℝ) / A.b)
  let v₀ : Place := some ⟨2, Nat.prime_two⟩
  let B := C v₀
  let z := data A J M u 0
  let w := fun v ↦ data A J M u (chart v)
  have hB : Extracted (columns F z) B := hc v₀
  have hctrl (i : B) : Controlled F A.primes (z i) :=
    controlled_data hF he hsmall (hsub v₀ i.property)
  obtain ⟨H,Q,hH,hh,hQ,hq,hint⟩ := Controlled.uniform hF hctrl
  have hlow : ∀ᶠ m in F.toFilter, 0 ≤
      (∑ v ∈ places A.primes, ∑ i ∈ C v, log (av v (w v i m))) + (δ * r) * m := by
    have hh' : ∀ᶠ m in F.toFilter, ∀ i ∈ B, Height.logHeight₁ (z i m) ≤ H * (m : ℝ) :=
      hh.mono fun m hm i hi ↦ hm ⟨i,hi⟩
    have hint' : ∀ᶠ m in F.toFilter, ∀ i ∈ B, SIntegral A.primes ((Q m : ℚ) * z i m) :=
      hint.mono fun m hm i hi ↦ hm ⟨i,hi⟩
    simpa using basisEstimate_scaled (tendsto_natCast_atTop_atTop.mono_left hF)
      A.primes (w := w) (C := C) hB (fun v _ ↦ hc v)
      (fun v _ ↦ span_data_eq F A J M u (chart v) 0) hH hh' hQ
      (g := fun _ ↦ 1) (Eventually.of_forall fun _ ↦ Nat.one_pos) hq
      (Eventually.of_forall fun _ p _ ↦ p.property.not_dvd_one)
      (by simpa using hint') (mul_pos hd A.rate_pos)
  have hne : ∀ᶠ m in F.toFilter, ∀ v ∈ places A.primes, ∀ i ∈ C v, w v i m ≠ 0 := by
    refine (eventually_all_finset _).mpr fun v _ ↦
      (eventually_all_finset _).mpr fun i hi ↦ ?_
    apply Ultrafilter.frequently_iff_eventually.mp
    exact fun h ↦ (hc v).indep.ne_zero hi (Germ.coe_eq.mpr (h.mono fun _ hm ↦ not_not.mp hm))
  filter_upwards [hlow, hne] with m hm hn
  have hlog : log (A.X m : ℝ) = (m : ℝ) * r := by simp [Base.X, log_pow, r]
  rw [hlog, show -δ * ((m : ℝ) * r) = -(δ * r * m) by ring]
  exact (neg_le_iff_add_nonneg.mpr hm).trans
    (sum_le_sum fun v hv ↦ sum_le_sum fun i hi ↦ local_col_le v (hsub v hi) (hn v hv i hi))

end FloorRigidity.Relation

namespace FloorRigidity
open Filter FloorRigidity.Relation Adelic

/-- The primitive kernel estimate for all fixed weighted cutoffs.
The set of places can always be taken to be the archimedean place and
the prime divisors of the numerator and denominator of the base. -/
theorem relationWeightEstimate (A : Base) (J : ℕ) [Weights J] : RelationWeightEstimate A J := by
  intro ε he T hT s u hsmall _ G hG _ hrel M hD δ hd
  have ht : (atTop ⊓ 𝓟 T : Filter ℕ).NeBot :=
    frequently_iff_neBot.mp (Nat.frequently_atTop_iff_infinite.mpr hT)
  let F := Ultrafilter.of (atTop ⊓ 𝓟 T)
  have hF : F.toFilter ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hFT : ∀ᶠ m in F.toFilter, m ∈ T :=
    (Ultrafilter.of_le _) (mem_inf_of_right (by simp))
  obtain ⟨x, hx⟩ := fixed_leaders A F u (G := G) ⟨0, hG⟩ hD
  let C := fun v ↦ kept M (relationDegree G) (x v).1 (x v).2
  have h := basis_lower hF he (hFT.mono hsmall) (C := C)
    (fun v ↦ leading_basis hF hFT hrel hD (hx v)) (fun _ ↦ Finset.sdiff_subset) hd
  obtain ⟨m, hm, hm0, hxm, hl⟩ :=
    (hFT.and (((eventually_gt_atTop 0).filter_mono hF).and
      (((eventually_all_finset (places A.primes)).mpr fun v _ ↦ hx v).and h))).exists
  refine ⟨A.primes, m, _, _, hm, hm0, weights_at hxm, hl.trans_eq ?_⟩
  exact sum_kept A m (u m) hD (x := x) fun v hv ↦
    (fits_relationDegree G _).shifted (chart v) _ (hxm v hv).leads.1

/-- Coefficient reduction, with the sole remaining input being eventual
nonvanishing of each nonzero fixed polynomial in the original coordinates. -/
theorem coefficientReduction_of_nonvanishing {A : Base} {J t : ℕ} [Weights J]
    (hnv : ∀ p : Form J, p ≠ 0 → ∀ᶠ m in atTop, evalZ (original J (A.X m)) p ≠ 0) :
    CoefficientReduction A J t :=
  coefficientReduction_of_weightEstimate hnv (relationWeightEstimate A J)

/-- Lemma 4.1 with the subtuple embedding retained, including the case
of the empty independent family. -/
theorem Base.exists_error_subtuple (A : Base) (J : ℕ) [Weights J] {t : ℕ} {ε : ℝ} (he : 0 < ε)
    {S : Set ℕ} (hS : S.Infinite) (u : ℕ → Fin t → ℤ)
    (hu : ∀ m ∈ S, Small A ε m (u m)) :
    ∃ (T : Set ℕ) (s : ℕ) (e : Fin s ↪ Fin t)
      (H : ErrorForm J) (M : Fin t → Fin s → ErrorForm J),
      T ⊆ S ∧ T.Infinite ∧ IndependentOn A J T (fun m ↦ u m ∘ e) ∧
      (∀ m ∈ T, ∀ i, u m (e i) ≠ 0) ∧
      ∀ m ∈ T, errorValue A J m H ≠ 0 ∧
        ∀ j, errorValue A J m H * u m j =
          ∑ i, (u m (e i) : ℚ) * errorValue A J m (M j i) :=
  FloorRigidity.exists_error_subtuple
    (ScaleBoxes.fixedNonvanishing A.scaleBoxes (floorWeights J)).form
    (primitiveRelationBound_of_weightEstimate (relationWeightEstimate A J)) he hS u hu

/-- Unconditional coefficient reduction for the transfer theorem. -/
theorem Base.coefficientReduction (A : Base) (J t : ℕ) [Weights J] : CoefficientReduction A J t :=
  coefficientReduction_of_nonvanishing (ScaleBoxes.fixedNonvanishing A.scaleBoxes (floorWeights J)).form

end FloorRigidity
