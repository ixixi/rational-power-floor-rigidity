module

public import FloorRigidity.IndependentHeight

/-! Local upper bounds for the two blocks of the divided vector. The fixed
extra exponent q compensates for the height of the congruence quotient and
of its archimedean representative, independently of the growing windows. -/

@[expose] public section
noncomputable section

namespace FloorRigidity.Independent
open Filter Topology Finset MvPolynomial FloorRigidity.Relation Adelic Real Height
open scoped Classical

variable {J s M N q m : ℕ} [Weights J] {A : Base} {v : ℕ → Fin s → ℤ} {G : Fin s → Form J}
  {F : Ultrafilter ℕ} {ε H : ℝ}

def localVec (A : Base) (v : ℕ → Fin s → ℤ) (G : Fin s → Form J)
    (q : ℕ) : Option Nat.Primes → Idx J s M N → ℕ → ℚ
  | none => arch A v G q
  | some _ => raw A v G q

omit [Weights J] in
private theorem av_mono_le {x : ℚ} {z : Vars J → ℚ} (a : Exp J) (p : Option Nat.Primes)
    (hz : z none = x) (hy : ∀ j, av p (z (some j)) ≤ 1) :
    av p (evalZ z (mono a)) ≤ av p x ^ a none := by
  rw [eval_mono, Fintype.prod_option, map_mul, map_pow, hz, map_prod]
  refine mul_le_of_le_one_right (pow_nonneg ((av p).nonneg _) _) ?_
  apply prod_le_one₀ (fun _ _ => (av p).nonneg _)
  intro i _
  rw [map_pow]
  exact pow_le_one₀ ((av p).nonneg _) (hy i)

private theorem finite_mono (a : Exp J) (x : ℚ) (p : Nat.Primes) :
    av (some p) (evalZ (original J x) (mono a)) ≤ av (some p) x ^ a none :=
  av_mono_le a _ rfl (fun j => int_integral ∅ (floors x j) p (by simp))

private theorem arch_mono (a : Exp J) (x : ℚ) :
    av none (evalZ (original J x) (shift J (-1) (mono a))) ≤ av none x ^ a none := by
  unfold FloorRigidity.Relation.shift
  rw [map_evalZ]
  refine av_mono_le a _ (evalZ_X _ _) ?_
  intro j
  simp only [point, map_add, map_pow, evalZ_X, map_neg, map_one, neg_mul, one_mul,
    original, floors, floorWeights, av_none]
  rw [← sub_eq_add_neg, ← neg_sub, ← Int.fract, Rat.cast_neg, abs_neg]
  have h : |Int.fract (x ^ (floorWeights J j))| ≤ 1 := by
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  exact_mod_cast h

private theorem rounded_av (x : ℚ) (j : Vars J) : av none (rounded J x j) ≤ 1 := by
  rw [av_none]
  suffices h : |rounded J x j| ≤ 1 by exact_mod_cast h
  have h0 := Int.fract_nonneg x
  have h1 := (Int.fract_lt_one x).le
  cases j with
  | none => exact (abs_of_nonneg h0).le.trans h1
  | some j =>
    change |(⌊x ^ (floorWeights J j)⌋ : ℚ) - x ^ (floorWeights J j) + Int.fract x ^ (floorWeights J j)| ≤ 1
    rw [← neg_sub, ← Int.fract, abs_le]
    have ha := Int.fract_nonneg (x ^ (floorWeights J j))
    have hb := Int.fract_lt_one (x ^ (floorWeights J j))
    have hc := pow_nonneg h0 (floorWeights J j)
    have hd := pow_le_one₀ (n := floorWeights J j) h0 h1
    constructor <;> linarith

private theorem rounded_extra (a : Exp J) (q : ℕ) (x : ℚ) :
    av none (evalZ (rounded J x) (extra a q)) ≤ 1 := by
  rw [extra, map_mul, map_mul, map_pow, evalZ_X, map_pow]
  have he := av_mono_le a none (x := rounded J x none) (z := rounded J x) rfl
    (fun j => rounded_av x (some j))
  exact (mul_le_of_le_one_left ((av _).nonneg _)
    (pow_le_one₀ ((av _).nonneg _) (rounded_av x none))).trans
      (he.trans (pow_le_one₀ ((av _).nonneg _) (rounded_av x none)))

private theorem finite_extra (a : Exp J) (q : ℕ) (x : ℚ) (p : Nat.Primes) :
    av (some p) (evalZ (original J x) (extra a q)) ≤ av (some p) x ^ (q + a none) := by
  rw [extra, map_mul, map_mul, map_pow, evalZ_X, map_pow, pow_add]
  exact mul_le_mul_of_nonneg_left (finite_mono a x p) (pow_nonneg ((av _).nonneg _) _)

/-- The first block costs at most the ordinary logarithm of its moving
coefficient, since the place contributions from powers of X sum to zero. -/
theorem first_sum (i : Fin s) (a : window J M)
    (hn : ∀ p ∈ places A.primes, localVec (N := N) A v G q p (.inl (i,a)) m ≠ 0) :
    (∑ p ∈ places A.primes,
      log (av p (localVec (N := N) A v G q p (.inl (i,a)) m))) ≤ log |(v m i : ℝ)| := by
  have hu (p : Option Nat.Primes) (hp : p ∈ places A.primes) :
      log (av p (localVec (N := N) A v G q p (.inl (i,a)) m)) ≤
        log (av p (v m i)) + a.val none * log (av p (A.X m)) := by
    rw [← log_pow, ← log_mul _ (pow_ne_zero _ ((av p).ne_zero (A.X_pos m).ne'))]
    · apply log_le_log ((av _).pos (hn p hp))
      cases p with
      | none =>
        rw [localVec, arch, map_mul]
        exact mul_le_mul_of_nonneg_left (arch_mono a.val _) ((av _).nonneg _)
      | some p =>
        rw [localVec, raw, map_mul]
        exact mul_le_mul_of_nonneg_left (finite_mono a.val _ _) ((av _).nonneg _)
    · apply (av p).ne_zero
      have h := hn none (none_mem_places _)
      exact left_ne_zero_of_mul h
  refine (sum_le_sum hu).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, ← logPart, ← logPart, A.logPart_X (Subset.refl _),
    mul_zero, add_zero]
  simpa using logPart_le (S := A.primes) (x := (v m i : ℚ))
    (fun p hp => int_integral ∅ _ p (by simp))

/-- One fixed exponent absorbs the two quotient heights at all places,
before either of the two window sizes is chosen. -/
def Covers (A : Base) (v : ℕ → Fin s → ℤ) (G : Fin s → Form J) (q m : ℕ) : Prop :=
  ∃ K : ℝ, logHeight₁ (block A v G (fun m => original J (A.X m)) m) ≤ K ∧
    logHeight₁ (block A v G (fun m => rounded J (A.X m)) m) ≤ K ∧
    (places A.primes).card * K ≤ ((q : ℝ) - 1) * log (A.X m : ℝ)

theorem exists_covers (hF : F.toFilter ≤ atTop) (A : Base) (G : Fin s → Form J)
    (hv : ∀ i, Growth F (fun m => (v m i : ℚ))) :
    ∃ q : ℕ, ∀ᶠ m in F.toFilter, Covers A v G q m := by
  obtain ⟨H, _, hh⟩ := Growth.blockOriginal (A := A) hF G hv
  obtain ⟨K, _, hk⟩ := Growth.blockRounded (A := A) hF G hv
  let L := log ((A.a : ℝ) / A.b)
  obtain ⟨q,hq⟩ := exists_nat_gt (((places A.primes).card : ℝ) * max H K / L)
  have hc := (div_lt_iff₀ A.rate_pos).mp hq
  refine ⟨q + 1, ?_⟩
  filter_upwards [hh, hk] with m hm hn
  refine ⟨max H K * m,
    hm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg m)),
    hn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg m)), ?_⟩
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, logX, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg _)

/-- The second block gains one copy of log X for each possible split
of the exponent between X and Y₀. -/
theorem second_sum (b : freeWindow J N) (hc : Covers A v G q m)
    (hn : ∀ p ∈ places A.primes, localVec (M := M) A v G q p (.inr b) m ≠ 0) :
    (∑ p ∈ places A.primes,
      log (av p (localVec (M := M) A v G q p (.inr b) m))) ≤
      -((b.val none : ℝ) + 1) * log (A.X m : ℝ) := by
  obtain ⟨K, hf, hr, hk⟩ := hc
  have hu (p : Option Nat.Primes) (hp : p ∈ places A.primes) :
      log (av p (localVec (M := M) A v G q p (.inr b) m)) ≤
        K + ((q + b.val none : ℕ) : ℝ) * log (av p (A.X m)) -
          (if p = none then ((q + b.val none : ℕ) : ℝ) * log (av p (A.X m)) else 0) := by
    have he := hn p hp
    cases p with
    | none =>
      simp only [ite_true, add_sub_cancel_right, localVec, arch] at he ⊢
      rw [map_mul, log_mul ((av _).ne_zero (left_ne_zero_of_mul he))
        ((av _).ne_zero (right_ne_zero_of_mul he))]
      exact (add_le_of_nonpos_right (log_nonpos ((av _).nonneg _)
        (rounded_extra b.val q _))).trans ((log_av_le _ (left_ne_zero_of_mul he)).trans hr)
    | some p =>
      simp only [reduceCtorEq, ite_false, sub_zero, localVec, raw] at he ⊢
      rw [map_mul, log_mul ((av _).ne_zero (left_ne_zero_of_mul he))
        ((av _).ne_zero (right_ne_zero_of_mul he)), ← log_pow]
      exact add_le_add ((log_av_le _ (left_ne_zero_of_mul he)).trans hf)
        (log_le_log ((av _).pos (right_ne_zero_of_mul he)) (finite_extra _ _ _ _))
  refine (sum_le_sum hu).trans ?_
  have hx : (0 : ℝ) < A.X m := by exact_mod_cast A.X_pos m
  rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← logPart, A.logPart_X (Subset.refl _), mul_zero, add_zero, sum_ite_eq',
    ite_eq_left (none_mem_places _), Nat.cast_add, av_none, abs_of_pos hx]
  linarith only [hk]

/-- The total cost has exactly the two cardinalities needed for the
negative linear margin. -/
theorem combined_sum (hsmall : Small A ε m (v m))
    (hv : ∀ i, v m i ≠ 0) (hc : Covers A v G q m) (hm : 0 < m)
    (hn : ∀ p ∈ places A.primes, ∀ i : Idx J s M N, localVec A v G q p i m ≠ 0) :
    (∑ p ∈ places A.primes, ∑ i : Idx J s M N, log (av p (localVec A v G q p i m))) ≤
      ((1 - min 1 ε) * monomialCount (floorWeights J) M -
        monomialCount (floorWeights J) N) * log (A.X m : ℝ) := by
  rw [sum_comm, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine (add_le_add (sum_le_sum (fun i _ => sum_le_sum (fun a _ =>
    first_sum i a (fun p hp => hn p hp _))))
    (sum_le_sum (fun b _ => second_sum b hc (fun p hp => hn p hp _)))).trans ?_
  simp only [sum_const, card_univ, Fintype.card_coe, window_card, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, sum_neg_distrib]
  have hc' : (monomialCount (floorWeights J) N : ℝ) ≤
      ∑ a : freeWindow J N, ((a.val none : ℝ) + 1) := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (count_le J N)
    rw [Nat.cast_sum, ← sum_coe_sort] at h
    simpa using h
  have h₁ := mul_le_mul_of_nonneg_left (hsmall.log_cost hv)
    (Nat.cast_nonneg (monomialCount (floorWeights J) M) (α := ℝ))
  have h₂ := mul_le_mul_of_nonneg_right hc' (A.log_X_pos hm).le
  linarith only [h₁,h₂]

end FloorRigidity.Independent
