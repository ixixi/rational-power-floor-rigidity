module

public import FloorRigidity.Reduction
public import FloorRigidity.ScaleBasis
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Primitive relations and simultaneous coefficient reduction

Add one coefficient at a time to an independent subtuple. If a new dependence
appears infinitely often, its primitive part generates every recurring relation
on a further infinite set. This avoids passing through a function field of
sequences. Only the local weight estimate for such a generator is left as an
input, in addition to nonvanishing for fixed polynomials. -/

@[expose] public section

namespace FloorRigidity

open Filter

variable {A : Base} {J s t : ℕ} {S T : Set ℕ}

/-- A fixed relation on the entire set generates every relation that occurs
infinitely often there. The multiplier is itself an integer polynomial. -/
def GeneratesRelations (A : Base) (T : Set ℕ) (v : ℕ → Fin s → ℤ)
    (G : Fin s → Form J) : Prop :=
  (∀ m ∈ T, weighted G (v m) (original J (A.X m)) = 0) ∧
  ∀ F : Fin s → Form J,
    {m ∈ T | weighted F (v m) (original J (A.X m)) = 0}.Infinite →
    ∃ Q : Form J, ∀ i, F i = Q * G i

/-- The local weight argument in Lemma 4.1, restricted to a single primitive
generator. All coordinates are nonzero and the kernel is already known. -/
def PrimitiveRelationBound (A : Base) (J : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ (T : Set ℕ), T.Infinite →
    ∀ (s : ℕ) (w : ℕ → Fin (s + 1) → ℤ),
    (∀ m ∈ T, Small A ε m (w m)) → (∀ m ∈ T, ∀ i, w m i ≠ 0) →
    ∀ G : Fin (s + 1) → Form J, G 0 ≠ 0 →
    (∀ d : Form J, (∀ i, d ∣ G i) → IsUnit d) →
    GeneratesRelations A T w G → ∀ i, ∃ E : ErrorForm J, expandErrors E = G i

theorem cost_subtuple (u : Fin t → ℤ) (e : Fin s ↪ Fin t) :
    cost (u ∘ e) ≤ cost u := by
  apply Finset.prod_le_prod_of_injOn₀ e e.injective.injOn (Finset.subset_univ _)
  · exact fun _ _ ↦ le_rfl
  · exact fun _ _ ↦ le_trans zero_le_one (le_max_left _ _)
  · exact fun _ _ _ ↦ le_max_left _ _

theorem Small.subtuple {ε : ℝ} {m : ℕ} {u : Fin t → ℤ}
    (hu : Small A ε m u) (e : Fin s ↪ Fin t) : Small A ε m (u ∘ e) :=
  le_trans (Int.cast_le.mpr (cost_subtuple u e)) hu

theorem IndependentOn.mono {v : ℕ → Fin s → ℤ}
    (h : IndependentOn A J S v) (hT : T ⊆ S) : IndependentOn A J T v :=
  fun G hG ↦ (h G hG).subset fun _ hm ↦ ⟨hT hm.1, hm.2⟩

private theorem independent_tail_elim {w : ℕ → Fin (s + 1) → ℤ}
    (hind : IndependentOn A J T (fun m i ↦ w m i.succ))
    {G : Fin (s + 1) → Form J} (h0 : G 0 = 0)
    (hG : {m ∈ T | weighted G (w m) (original J (A.X m)) = 0}.Infinite) :
    G = 0 := by
  have ht : (fun i : Fin s ↦ G i.succ) = 0 := by
    by_contra hn
    apply hG
    refine (hind _ hn).subset fun m hm ↦ ⟨hm.1, ?_⟩
    simpa only [weighted, Fin.sum_univ_succ, h0, map_zero, mul_zero, zero_add] using hm.2
  exact funext (Fin.cases h0 (fun i ↦ congrFun ht i))

private theorem weighted_eliminate (F G : Fin (s + 1) → Form J)
    (u : Fin (s + 1) → ℤ) (z : Option (Fin (J + 1)) → ℚ)
    (hF : weighted F u z = 0) (hG : weighted G u z = 0) :
    weighted (fun i ↦ G 0 * F i - F 0 * G i) u z = 0 := by
  calc
    _ = evalZ z (G 0) * weighted F u z - evalZ z (F 0) * weighted G u z := by
      simp only [weighted, map_sub, map_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 0 := by rw [hF, hG, mul_zero, mul_zero, sub_zero]

/-- Removing the common gcd leaves a tuple with the saturation property
needed to turn polynomial cross-products into a polynomial multiplier. -/
private theorem extract_primitive (R : Fin (s + 1) → Form J) (hR : R 0 ≠ 0) :
    ∃ (d : Form J) (G : Fin (s + 1) → Form J),
      d ≠ 0 ∧ G 0 ≠ 0 ∧ (∀ i, R i = d * G i) ∧
      (∀ p : Form J, (∀ i, p ∣ G i) → IsUnit p) ∧
      ∀ F : Fin (s + 1) → Form J, (∀ i, G 0 * F i = F 0 * G i) →
        ∃ Q : Form J, ∀ i, F i = Q * G i := by
  let : NormalizedGCDMonoid (Form J) := Classical.arbitrary _
  obtain ⟨G, hg, hone⟩ := Finset.extract_gcd R Finset.univ_nonempty
  have hGn : G 0 ≠ 0 := by
    intro hz
    apply hR
    rw [hg 0 (Finset.mem_univ _), hz, mul_zero]
  refine ⟨Finset.univ.gcd R, G, Finset.gcd_ne_zero_iff.mpr ⟨0, Finset.mem_univ _, hR⟩,
    hGn, fun i ↦ hg i (Finset.mem_univ i), ?_, ?_⟩
  · intro p hp
    apply isUnit_of_dvd_one
    rw [← hone]
    exact Finset.dvd_gcd fun i _ ↦ hp i
  intro F hcross
  have hd : G 0 ∣ F 0 := by
    have h := Finset.gcd_mul_left' Finset.univ G (F 0)
    rw [hone, mul_one] at h
    exact h.dvd_iff_dvd_right.mp (Finset.dvd_gcd fun i _ ↦ ⟨F i, (hcross i).symm⟩)
  obtain ⟨Q, hQ⟩ := hd
  refine ⟨Q, fun i ↦ mul_left_cancel₀ hGn ?_⟩
  rw [hcross, hQ, mul_assoc]

/-- A dependent extension of an independent family has a primitive generator
on a further infinite set. Every recurring relation is a multiple of it,
including relations on arbitrary infinite subsets of the new set. -/
theorem exists_primitive_generator
    (hnv : ∀ p : Form J, p ≠ 0 → ∀ᶠ m in atTop, evalZ (original J (A.X m)) p ≠ 0)
    {w : ℕ → Fin (s + 1) → ℤ}
    (hind : IndependentOn A J S (fun m i ↦ w m i.succ))
    (hdep : ¬ IndependentOn A J S w) :
    ∃ (T : Set ℕ) (G : Fin (s + 1) → Form J),
      T ⊆ S ∧ T.Infinite ∧ G 0 ≠ 0 ∧ (∀ p : Form J, (∀ i, p ∣ G i) → IsUnit p) ∧
      GeneratesRelations A T w G ∧
      ∀ m ∈ T, evalZ (original J (A.X m)) (G 0) ≠ 0 := by
  unfold IndependentOn at hdep
  push Not at hdep
  obtain ⟨R, hR, hzero⟩ := hdep
  have hR0 : R 0 ≠ 0 := fun hz ↦ hR (independent_tail_elim hind hz hzero)
  obtain ⟨d, G, hd, hG, hg, hp, hs⟩ := extract_primitive R hR0
  let T := {m : ℕ | (m ∈ S ∧ weighted R (w m) (original J (A.X m)) = 0) ∧
    evalZ (original J (A.X m)) d ≠ 0 ∧ evalZ (original J (A.X m)) (G 0) ≠ 0}
  have hTS : T ⊆ S := fun _ hm ↦ hm.1.1
  have hT : T.Infinite :=
    Nat.frequently_atTop_iff_infinite.mp
      ((Nat.frequently_atTop_iff_infinite.mpr hzero).and_eventually
        ((hnv d hd).and (hnv (G 0) hG)))
  have hrel : ∀ m ∈ T, weighted G (w m) (original J (A.X m)) = 0 := by
    intro m hm
    apply (mul_eq_zero.mp _).resolve_left hm.2.1
    rw [← hm.1.2]
    simp only [weighted, hg, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨T, G, hTS, hT, hG, hp, ⟨hrel, ?_⟩, fun _ hm ↦ hm.2.2⟩
  intro F hF
  let K := fun i ↦ G 0 * F i - F 0 * G i
  have hK : K = 0 := by
    apply independent_tail_elim (hind.mono hTS) (sub_eq_zero.mpr (mul_comm _ _))
    exact hF.mono fun m hm ↦ ⟨hm.1, weighted_eliminate F G _ _ hm.2 (hrel m hm.1)⟩
  exact hs F (fun i ↦ sub_eq_zero.mp (congrFun hK i))

/-- Evaluation at the tuple of errors, as a ring homomorphism. -/
noncomputable def errorValue (A : Base) (J m : ℕ) : ErrorForm J →+* ℚ :=
  (evalZ (original J (A.X m))).comp
    (evalZ (fun j ↦ (MvPolynomial.X (some j) : Form J) - MvPolynomial.X none ^ (3 ^ j.val)))

theorem errorValue_apply (m : ℕ) (E : ErrorForm J) :
    errorValue A J m E = evalZ (original J (A.X m)) (expandErrors E) := rfl

/-- On a further infinite set the new coordinate either extends the independent
tuple, or has one row of error-polynomial coordinates after clearing a
denominator. A recurring zero gives the zero row directly. -/
private theorem extend_or_represent
    (hnv : ∀ p : Form J, p ≠ 0 → ∀ᶠ m in atTop, evalZ (original J (A.X m)) p ≠ 0)
    (hprim : PrimitiveRelationBound A J) {ε : ℝ} (he : 0 < ε)
    (hS : S.Infinite) {w : ℕ → Fin (s + 1) → ℤ}
    (hind : IndependentOn A J S (fun m i ↦ w m i.succ))
    (hsmall : ∀ m ∈ S, Small A ε m (w m))
    (hnz : ∀ m ∈ S, ∀ i : Fin s, w m i.succ ≠ 0) :
    ∃ T : Set ℕ, T ⊆ S ∧ T.Infinite ∧
      ((IndependentOn A J T w ∧ ∀ m ∈ T, ∀ i, w m i ≠ 0) ∨
        (∃ (D : ErrorForm J) (N : Fin s → ErrorForm J),
          ∀ m ∈ T, errorValue A J m D ≠ 0 ∧
            errorValue A J m D * w m 0 =
              ∑ i : Fin s, (w m i.succ : ℚ) * errorValue A J m (N i))) := by
  classical
  by_cases hz : {m ∈ S | w m 0 = 0}.Infinite
  · refine ⟨_, fun _ hm ↦ hm.1, hz, Or.inr ⟨1, 0, fun _ hm ↦ ?_⟩⟩
    simp [hm.2]
  let U := S \ {m ∈ S | w m 0 = 0}
  have hU : U.Infinite := hS.sdiff (Set.not_infinite.mp hz)
  have hUS : U ⊆ S := fun _ hm ↦ hm.1
  have hall : ∀ m ∈ U, ∀ i, w m i ≠ 0 := fun m hm ↦
    Fin.cases (fun hh ↦ hm.2 ⟨hm.1, hh⟩) (hnz m hm.1)
  by_cases hi : IndependentOn A J U w
  · exact ⟨U, hUS, hU, Or.inl ⟨hi, hall⟩⟩
  obtain ⟨T, G, hTU, hT, hG, hp, hrel, hd⟩ :=
    exists_primitive_generator hnv (hind.mono hUS) hi
  have hTS := hTU.trans hUS
  choose E hE using hprim ε he T hT s w (fun m hm ↦ hsmall m (hTS hm))
    (fun m hm ↦ hall m (hTU hm)) G hG hp hrel
  refine ⟨T, hTS, hT, Or.inr ⟨E 0, fun i ↦ -E i.succ, ?_⟩⟩
  intro m hm
  refine ⟨by rw [errorValue_apply, hE]; exact hd m hm, ?_⟩
  simp only [map_neg, mul_neg, Finset.sum_neg_distrib, errorValue_apply, hE]
  rw [mul_comm, eq_neg_iff_add_eq_zero]
  simpa only [weighted, Fin.sum_univ_succ] using hrel.1 m hm

/-- Keep the old denominator on the new independent row and append a zero
column to the rows of the tail. -/
private theorem add_independent_row
    {u : Fin (t + 1) → ℤ} {w : Fin (s + 1) → ℤ}
    {H : ErrorForm J} {M : Fin t → Fin s → ErrorForm J}
    (φ : ErrorForm J →+* ℚ) (hw : w 0 = u 0)
    (hm : ∀ j : Fin t, φ H * u j.succ = ∑ i : Fin s, (w i.succ : ℚ) * φ (M j i)) :
    let B : Fin (t + 1) → Fin (s + 1) → ErrorForm J :=
      Fin.cons (Fin.cons H 0) (fun j ↦ Fin.cons 0 (M j))
    ∀ j, φ H * u j = ∑ i, (w i : ℚ) * φ (B j i) := by
  intro B j
  cases j using Fin.cases with
  | zero => simp [B, Fin.sum_univ_succ, hw, mul_comm]
  | succ j => simpa [B, Fin.sum_univ_succ] using hm j

/-- Clear both denominators simultaneously, including rows whose coefficients
were zero. This step is valid for any evaluation homomorphism. -/
private theorem add_dependent_row
    {u : Fin (t + 1) → ℤ} {v : Fin s → ℤ}
    {H D : ErrorForm J} {M : Fin t → Fin s → ErrorForm J} {N : Fin s → ErrorForm J}
    (φ : ErrorForm J →+* ℚ)
    (hd : φ D * u 0 = ∑ i, (v i : ℚ) * φ (N i))
    (hm : ∀ j : Fin t, φ H * u j.succ = ∑ i, (v i : ℚ) * φ (M j i)) :
    let B : Fin (t + 1) → Fin s → ErrorForm J :=
      Fin.cons (fun i ↦ H * N i) (fun j i ↦ D * M j i)
    ∀ j, φ (H * D) * u j = ∑ i, (v i : ℚ) * φ (B j i) := by
  intro B j
  rw [map_mul]
  cases j using Fin.cases with
  | zero =>
    rw [mul_assoc, hd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [B, Fin.cons_zero, map_mul]; ring
  | succ j =>
    rw [mul_comm (φ H), mul_assoc, hm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [B, Fin.cons_succ, map_mul]; ring

/-- The independent family in Lemma 4.1 can be taken to be an actual subtuple.
Its entries are nonzero throughout the chosen set. If all coefficients vanish,
the empty family with denominator one works. -/
theorem exists_error_subtuple
    (hnv : ∀ p : Form J, p ≠ 0 → ∀ᶠ m in atTop, evalZ (original J (A.X m)) p ≠ 0)
    (hprim : PrimitiveRelationBound A J) {ε : ℝ} (he : 0 < ε)
    (hS : S.Infinite) (u : ℕ → Fin t → ℤ) (hu : ∀ m ∈ S, Small A ε m (u m)) :
    ∃ (T : Set ℕ) (s : ℕ) (e : Fin s ↪ Fin t)
      (H : ErrorForm J) (M : Fin t → Fin s → ErrorForm J),
      T ⊆ S ∧ T.Infinite ∧ IndependentOn A J T (fun m ↦ u m ∘ e) ∧
      (∀ m ∈ T, ∀ i, u m (e i) ≠ 0) ∧
      ∀ m ∈ T, errorValue A J m H ≠ 0 ∧
        ∀ j, errorValue A J m H * u m j =
          ∑ i, (u m (e i) : ℚ) * errorValue A J m (M j i) := by
  induction t with
  | zero =>
    refine ⟨S, 0, Function.Embedding.refl _, 1, 0, Set.Subset.rfl, hS, ?_,
      fun _ _ i ↦ Fin.elim0 i, fun _ _ ↦ ⟨by simp, fun j ↦ Fin.elim0 j⟩⟩
    exact fun _ h ↦ (h (Subsingleton.elim _ _)).elim
  | succ t ih =>
    let shift : Fin t ↪ Fin (t + 1) := ⟨Fin.succ, Fin.succ_injective t⟩
    obtain ⟨U, s, e, H, M, hUS, hU, hind, hnz, hM⟩ :=
      ih (fun m ↦ u m ∘ shift) (fun m hm ↦ (hu m hm).subtuple shift)
    let f := e.trans shift
    let g : Fin (s + 1) ↪ Fin (t + 1) :=
      ⟨Fin.cons 0 f, Fin.cons_injective_iff.mpr
        ⟨fun ⟨i, h⟩ ↦ Fin.succ_ne_zero (e i) h, f.injective⟩⟩
    let w := fun m ↦ u m ∘ g
    obtain ⟨T, hTU, hT, h⟩ := extend_or_represent hnv hprim he hU
      (w := w) hind (fun m hm ↦ (hu m (hUS hm)).subtuple g) hnz
    rcases h with ⟨hi, hall⟩ | ⟨D, N, hd⟩
    · refine ⟨T, s + 1, g, H, Fin.cons (Fin.cons H 0) (fun j ↦ Fin.cons 0 (M j)),
        hTU.trans hUS, hT, hi, hall, ?_⟩
      intro m hm
      exact ⟨(hM m (hTU hm)).1, add_independent_row (u := u m) (w := w m)
        (H := H) (M := M) (errorValue A J m) rfl (hM m (hTU hm)).2⟩
    · refine ⟨T, s, f, H * D, Fin.cons (fun i ↦ H * N i) (fun j i ↦ D * M j i),
        hTU.trans hUS, hT, hind.mono hTU, fun m hm ↦ hnz m (hTU hm), ?_⟩
      intro m hm
      refine ⟨?_, add_dependent_row (u := u m) (v := u m ∘ f) (H := H) (D := D)
        (M := M) (N := N) (errorValue A J m) (hd m hm).2 (hM m (hTU hm)).2⟩
      rw [map_mul]
      exact mul_ne_zero (hM m (hTU hm)).1 (hd m hm).1

/-- Coefficient reduction requires only fixed nonvanishing and the primitive
relation bound. The same cost bound holds without any loss in the exponent. -/
theorem coefficientReduction_of_primitive
    (hnv : ∀ p : Form J, p ≠ 0 → ∀ᶠ m in atTop, evalZ (original J (A.X m)) p ≠ 0)
    (hprim : PrimitiveRelationBound A J) : CoefficientReduction A J t := by
  intro ε he S hS u hu
  obtain ⟨T, s, e, H, M, hTS, hT, hi, _, hm⟩ :=
    exists_error_subtuple hnv hprim he hS u hu
  exact ⟨T, s, fun m ↦ u m ∘ e, H, M, hTS, hT, hi,
    fun m hmt ↦ (hu m (hTS hmt)).subtuple e, hm⟩

/-- The fixed-scale nonvanishing statement, specialized to constant integer
polynomials and the powers of three used by the transfer theorem. -/
theorem FixedNonvanishing.form
    (hnv : FixedNonvanishing A (fun j : Fin (J + 1) ↦ 3 ^ j.val))
    (p : Form J) (hp : p ≠ 0) :
    ∀ᶠ m in atTop, evalZ (original J (A.X m)) p ≠ 0 := by
  have hd : Function.Injective (fun j : Fin (J + 1) ↦ (3 : ℕ) ^ j.val) :=
    fun _ _ h ↦ Fin.ext ((pow_right_strictMono₀ (by decide : 1 < (3 : ℕ))).injective h)
  let q := MvPolynomial.map (Int.castRingHom ℚ) p
  have hq : q ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ Int.cast_injective)).mpr hp
  have h := hnv hd (fun _ ↦ by positivity) q.totalDegree (fun _ ↦ q) (fun _ ↦ hq)
    (fun _ ↦ le_rfl) (fun _ ↦ tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  simp only [q, MvPolynomial.eval_map] at h
  exact h

theorem coefficientReduction_of_fixedNonvanishing
    (hnv : FixedNonvanishing A (fun j : Fin (J + 1) ↦ 3 ^ j.val))
    (hprim : PrimitiveRelationBound A J) : CoefficientReduction A J t :=
  coefficientReduction_of_primitive hnv.form hprim

end FloorRigidity
