module

public import FloorRigidity.Relations
public import FloorRigidity.RelationsDimensions
public import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Algebra.MvPolynomial.Division

/-! # From the quotient weight estimate to the primitive relation bound

We use the maximum at each place only through upper bounds for the individual
terms of the generator. At every finite place a single term of X-exponent zero
suffices. At infinity, positive X-degree in the error coordinates would cost at
least log X. The cutoff is chosen after the fixed generator is known. -/

@[expose] public section

namespace FloorRigidity

open MvPolynomial Finset Real

variable {A : Base} {J s t : ℕ} {m : ℕ}

/-- Write Y_j as E_j + X^(3^j). The distinguished variable is still X. -/
noncomputable def inErrorCoordinates (J : ℕ) : Form J →+* Form J :=
  evalZ (point (X none : Form J) (fun j ↦ X (some j) + X none ^ (3 ^ j.val)))

/-- No X in the shifted polynomial means that the original polynomial is
an integer polynomial in the errors alone. -/
theorem exists_expandErrors_of_degreeOf_zero (p : Form J)
    (h : (inErrorCoordinates J p).degreeOf none = 0) :
    ∃ E : ErrorForm J, expandErrors E = p := by
  let Z : Option (Fin (J + 1)) → ErrorForm J := point 0 X
  let Y : Fin (J + 1) → Form J := fun j ↦ X (some j) - X none ^ (3 ^ j.val)
  let V : Option (Fin (J + 1)) → Form J := point (X none) Y
  refine ⟨evalZ Z (inErrorCoordinates J p), ?_⟩
  change evalZ Y (evalZ Z (inErrorCoordinates J p)) = p
  rw [map_evalZ]
  trans evalZ V (inErrorCoordinates J p)
  · refine eval₂Hom_congr' rfl ?_ rfl
    rintro (_ | j) hi _
    · exact (mem_vars_iff_degreeOf_ne_zero.mp hi h).elim
    · simp only [Z, V, point, evalZ_X]
  rw [inErrorCoordinates, map_evalZ]
  have hid : (fun i ↦ evalZ V
      (point (X none : Form J) (fun j ↦ X (some j) + X none ^ (3 ^ j.val)) i)) = X := by
    funext i
    cases i <;> simp [V, point, Y]
  rw [hid]
  have he : evalZ (X : Option (Fin (J + 1)) → Form J) = RingHom.id _ := by
    apply ringHom_ext
    · exact fun r ↦ DFunLike.congr_fun
        (RingHom.ext_int ((evalZ X).comp C) ((RingHom.id _).comp C)) r
    · exact fun i ↦ evalZ_X _ i
  rw [he, RingHom.id_apply]

/-- Primitivity rules out a common factor X. The witness works at all
finite places, regardless of the sign of log |X|_p. -/
theorem exists_X_free_term {G : Fin s → Form J}
    (hp : ∀ d : Form J, (∀ i, d ∣ G i) → IsUnit d) :
    ∃ i, ∃ ν ∈ (G i).support, ν none = 0 := by
  by_contra! hn
  apply (X_prime (i := none) (R := ℤ) (σ := Option (Fin (J + 1)))).not_isUnit
  apply hp
  intro i
  rw [(G i).as_sum]
  exact Finset.dvd_sum fun ν hν ↦ X_dvd_monomial.mpr (Or.inr (hn i ν hν))

theorem Base.log_X_pos (A : Base) (hm : 0 < m) : 0 < log (A.X m : ℝ) := by
  have hq : (1 : ℚ) < (A.a : ℚ) / A.b :=
    (one_lt_div (by exact_mod_cast A.b_pos)).mpr (by exact_mod_cast A.larger)
  exact log_pos (by exact_mod_cast (show 1 < A.X m from one_lt_pow₀ hq hm.ne'))

private theorem one_le_abs_real {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  exact_mod_cast (show (1 : ℤ) ≤ |z| from abs_pos.mpr hz)

/-- The loss in the cost at the real place. Capping the saving at one
also handles the cases ε > 1 and P = 1. -/
theorem Small.log_cost {ε : ℝ} {u : Fin s → ℤ}
    (h : Small A ε m u) (hnz : ∀ i, u i ≠ 0) :
    (∑ i, log |(u i : ℝ)|) ≤ (1 - min 1 ε) * log (A.X m : ℝ) := by
  have hP : (1 : ℝ) ≤ (A.P m : ℝ) :=
    by exact_mod_cast (show (1 : ℤ) ≤ A.P m from A.P_pos m)
  have hPX : (A.P m : ℝ) ≤ (A.X m : ℝ) := by
    exact_mod_cast (show (A.P m : ℚ) ≤ A.X m from Int.floor_le _)
  have hu : (cost u : ℝ) = ∏ i, |(u i : ℝ)| := by
    simp only [cost, Int.cast_prod, Int.cast_max, Int.cast_one, Int.cast_abs]
    exact Finset.prod_congr rfl fun i _ ↦ max_eq_right (one_le_abs_real (hnz i))
  have hpos : ∀ i, 0 < |(u i : ℝ)| :=
    fun i ↦ lt_of_lt_of_le zero_lt_one (one_le_abs_real (hnz i))
  rw [← log_prod (fun i _ ↦ (hpos i).ne')]
  refine (log_le_log (prod_pos (fun i _ ↦ hpos i)) (hu ▸ h :
    (∏ i, |(u i : ℝ)|) ≤ (A.P m : ℝ) ^ (1 - ε))).trans ?_
  have hp := lt_of_lt_of_le zero_lt_one hP
  rw [log_rpow hp]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_right 1 ε) 1)
    (log_nonneg hP)).trans (mul_le_mul_of_nonneg_left (log_le_log hp hPX)
    (sub_nonneg.mpr (min_le_left _ _)))

/-- Logarithm of the normalized rational p-adic absolute value. -/
noncomputable def finiteLog (p : Nat.Primes) (x : ℚ) : ℝ :=
  log (padicNorm p.val x : ℝ)

theorem finiteLog_int_nonpos (p : Nat.Primes) (z : ℤ) : finiteLog p z ≤ 0 := by
  have : Fact p.val.Prime := ⟨p.property⟩
  exact log_nonpos (by exact_mod_cast padicNorm.nonneg (p := p.val) (z : ℚ))
    (by exact_mod_cast padicNorm.of_int (p := p.val) z)

/-- The weights of the leading terms dominate those of every nonzero term
in the appropriate local coordinates. No maximum of an empty support is used. -/
structure RelationWeightsAt (A : Base) (m : ℕ) (S : Finset Nat.Primes)
    (u : Fin s → ℤ) (G : Fin s → Form J) (b : ℝ) (c : Nat.Primes → ℝ) : Prop where
  real : ∀ i, ∀ ν ∈ (inErrorCoordinates J (G i)).support,
    log |(u i : ℝ)| + ν none * log (A.X m : ℝ) ≤ b
  finite : ∀ p ∈ S, ∀ i, ∀ ν ∈ (G i).support,
    finiteLog p (u i) + ν none * finiteLog p (A.X m) ≤ c p

variable {S : Finset Nat.Primes} {u : Fin s → ℤ} {G : Fin s → Form J}
    {b : ℝ} {c : Nat.Primes → ℝ}

theorem RelationWeightsAt.real_lower (h : RelationWeightsAt A m S u G b c)
    (hm : 0 < m) (hnz : ∀ i, u i ≠ 0) {i : Fin s}
    (hi : (inErrorCoordinates J (G i)).degreeOf none ≠ 0) :
    log (A.X m : ℝ) ≤ b := by
  obtain ⟨ν, hν, hiν⟩ := (mem_vars_iff_mem_support none).mp (mem_vars_iff_degreeOf_ne_zero.mpr hi)
  have hk : (1 : ℝ) ≤ ν none :=
    by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hiν))
  exact le_trans (le_mul_of_one_le_left (A.log_X_pos hm).le hk)
    ((le_add_of_nonneg_left (log_nonneg (one_le_abs_real (hnz i)))).trans (h.real i ν hν))

theorem RelationWeightsAt.finite_lower (h : RelationWeightsAt A m S u G b c)
    (hp : ∀ d : Form J, (∀ i, d ∣ G i) → IsUnit d) :
    ∑ p ∈ S, ∑ i, finiteLog p (u i) ≤ ∑ p ∈ S, c p := by
  obtain ⟨i, ν, hν, hz⟩ := exists_X_free_term hp
  apply Finset.sum_le_sum
  intro p hps
  have hle := h.finite p hps i ν hν
  rw [hz, Nat.cast_zero, zero_mul, add_zero] at hle
  rw [← add_sum_erase _ _ (mem_univ i)]
  exact le_trans (add_le_of_nonpos_right
    (sum_nonpos fun _ _ ↦ finiteLog_int_nonpos _ _)) hle

/-- The positive-degree case forces a strictly negative total weight. Here
U and V are the sums of the real and finite coefficient weights, b and c
the corresponding sums for the leading terms. -/
theorem relation_weight_saving {ε L U V b c N n : ℝ}
    (hL : 0 < L) (hU : U ≤ (1 - ε) * L) (hV : V ≤ 0)
    (hb : L ≤ b) (hc : V ≤ c) (hn : 0 ≤ n) (hnN : n ≤ N)
    (hratio : (1 - ε / 2) * N < n) :
    N * (U + V) - n * (b + c) < -(ε / 2 * N) * L := by
  have hN := hn.trans hnN
  have hv := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hnN) hV
  have hu := mul_le_mul_of_nonneg_left hU hN
  have hbc := mul_le_mul_of_nonneg_left (add_le_add hb hc) hn
  have hr := mul_lt_mul_of_pos_right hratio hL
  linarith only [hv, hu, hbc, hr]

/-- Weights of the floor variables in the fixed transfer problem. -/
def floorWeights (J : ℕ) (j : Fin (J + 1)) : ℕ := 3 ^ j.val

/-- Maximum weighted degree of the nonzero terms, with empty support
contributing zero. -/
noncomputable def relationDegree (G : Fin s → Form J) : ℕ :=
  univ.sup fun i ↦ (G i).support.sup fun ν ↦ monomialWeight (floorWeights J) ν

/-- The lower estimate still needed from the quotient-basis argument of
Section 4 and Lemma 2.1. For each fixed cutoff, the total upper weight in
equation (weights) cannot stay below a negative multiple of log X.
The finite-place contribution is written as a double sum of logarithms. -/
def RelationWeightEstimate (A : Base) (J : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ T : Set ℕ, T.Infinite →
    ∀ (s : ℕ) (w : ℕ → Fin (s + 1) → ℤ),
    (∀ m ∈ T, Small A ε m (w m)) → (∀ m ∈ T, ∀ i, w m i ≠ 0) →
    ∀ G : Fin (s + 1) → Form J, G 0 ≠ 0 →
    (∀ d : Form J, (∀ i, d ∣ G i) → IsUnit d) →
    GeneratesRelations A T w G →
    ∀ M : ℕ, relationDegree G ≤ M → ∀ δ : ℝ, 0 < δ →
    ∃ (S : Finset Nat.Primes) (m : ℕ) (b : ℝ) (c : Nat.Primes → ℝ),
      m ∈ T ∧ 0 < m ∧ RelationWeightsAt A m S (w m) G b c ∧
      -δ * log (A.X m : ℝ) ≤
        monomialCount (floorWeights J) M *
          ((∑ i, log |(w m i : ℝ)|) + ∑ p ∈ S, ∑ i, finiteLog p (w m i)) -
        monomialCount (floorWeights J) (M - relationDegree G) * (b + ∑ p ∈ S, c p)

/-- The quotient estimate forces every entry of the primitive generator to
lie in the ring of errors. -/
theorem primitiveRelationBound_of_weightEstimate (h : RelationWeightEstimate A J) :
    PrimitiveRelationBound A J := by
  intro ε he T hT s w hsmall hnz G hG hp hrel i
  apply exists_expandErrors_of_degreeOf_zero
  by_contra hi
  have hw : ∀ j, 0 < floorWeights J j := by intro j; unfold floorWeights; positivity
  have he' : 0 < min 1 ε := lt_min zero_lt_one he
  obtain ⟨M, hM, hratio⟩ := exists_monomialCount_ratio hw (relationDegree G) he'
  have hN : 0 < (monomialCount (floorWeights J) M : ℝ) :=
    by exact_mod_cast monomialCount_pos hw M
  obtain ⟨S, m, b, c, hm, hm0, hlead, hbound⟩ :=
    h ε he T hT s w hsmall hnz G hG hp hrel M hM
      (min 1 ε / 2 * monomialCount (floorWeights J) M) (by positivity)
  apply hbound.not_gt
  exact relation_weight_saving (A.log_X_pos hm0) ((hsmall m hm).log_cost (hnz m hm))
    (sum_nonpos fun _ _ ↦ sum_nonpos fun _ _ ↦ finiteLog_int_nonpos _ _)
    (hlead.real_lower hm0 (hnz m hm) hi) (hlead.finite_lower hp)
    (Nat.cast_nonneg _) (Nat.cast_le.mpr (monomialCount_mono hw (Nat.sub_le _ _))) hratio

/-- Lemma 4.1, conditional only on fixed nonvanishing and the precise
lower estimate for the quotient weights. -/
theorem coefficientReduction_of_weightEstimate
    (hnv : ∀ p : Form J, p ≠ 0 → ∀ᶠ m in Filter.atTop, evalZ (original J (A.X m)) p ≠ 0)
    (h : RelationWeightEstimate A J) : CoefficientReduction A J t :=
  coefficientReduction_of_primitive hnv (primitiveRelationBound_of_weightEstimate h)

end FloorRigidity
