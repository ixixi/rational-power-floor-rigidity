module

public import FloorRigidity.RelationsBasis
public import FloorRigidity.Controlled

/-! # Local upper bounds and the reference height bound -/

@[expose] public section

noncomputable section
namespace FloorRigidity.Relation

open Filter Finset MvPolynomial Adelic Height Real

variable {A : Base} {J s M m : ℕ} [Weights J] {F : Ultrafilter ℕ} {u : ℕ → Fin s → ℤ}

abbrev Place := Option Nat.Primes

def chart : Place → ℤ
  | none => 1
  | some _ => 0

def localX (A : Base) (v : Place) (m : ℕ) := log (av v (A.X m))

def localWeight (A : Base) (v : Place) (m : ℕ) (u : Fin s → ℤ) (x : Label J s) :=
  log (av v (u x.1)) + x.2 none * localX A v m

def localPoint (A : Base) (v : Place) (m : ℕ) (j : Fin (J + 1)) : ℚ :=
  floors (A.X m) j + (-chart v : ℤ) * A.X m ^ floorWeights J j

theorem localPoint_le (A : Base) (v : Place) (m : ℕ) (j : Fin (J + 1)) :
    av v (localPoint A v m j) ≤ 1 := by
  cases v with
  | some p =>
    simp only [localPoint, chart, neg_zero, Int.cast_zero, zero_mul, add_zero]
    exact int_integral ∅ _ p (by simp)
  | none =>
    rw [av_none]
    have h₁ := Int.floor_le (A.X m ^ floorWeights J j)
    have h₂ := Int.lt_floor_add_one (A.X m ^ floorWeights J j)
    have h : |(⌊A.X m ^ floorWeights J j⌋ : ℚ) + (-1 : ℚ) * A.X m ^ floorWeights J j| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    simp only [localPoint, chart, Int.cast_neg, Int.cast_one]
    exact_mod_cast h

theorem local_col (A : Base) (u : ℕ → Fin s → ℤ) (v : Place) (m : ℕ) (x : Label J s) :
    col A u (chart v) x m = (u m x.1 : ℚ) * (A.X m ^ x.2 none *
      ∏ j : Fin (J + 1), localPoint A v m j ^ x.2 (some j)) := by
  rw [col, monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  simp only [map_one, one_mul, map_prod, map_pow, shift_X, Fintype.prod_option, point, evalZ_X,
    original, map_add, map_mul]
  have hc (k : ℤ) : evalZ (original J (A.X m)) (C k) = (k : ℚ) := eval₂Hom_C _ _ _
  simp only [original] at hc
  simp only [hc, localPoint]

theorem local_col_le (v : Place) {x : Label J s} (hx : x ∈ rows J s M)
    (hn : data A J M u (chart v) x m ≠ 0) :
    log (av v (data A J M u (chart v) x m)) ≤ localWeight A v m (u m) x := by
  rw [data_eq hx, local_col] at hn ⊢
  let p := ∏ j : Fin (J + 1), localPoint A v m j ^ x.2 (some j)
  have hp : av v p ≤ 1 := by
    unfold p
    rw [map_prod]
    apply prod_le_one₀ (fun _ _ ↦ (av v).nonneg _)
    intro j _
    rw [map_pow]
    exact pow_le_one₀ ((av v).nonneg _) (localPoint_le _ _ _ _)
  have hn' := right_ne_zero_of_mul hn
  rw [map_mul, log_mul ((av v).ne_zero (left_ne_zero_of_mul hn)) ((av v).ne_zero hn'),
    map_mul, log_mul ((av v).ne_zero (left_ne_zero_of_mul hn'))
      ((av v).ne_zero (right_ne_zero_of_mul hn')), map_pow, log_pow]
  exact add_le_add_right (add_le_of_nonpos_right (log_nonpos ((av v).nonneg _) hp)) _

theorem controlled_coeff (hF : F.toFilter ≤ atTop) {ε : ℝ} (he : 0 < ε)
    (hsmall : ∀ᶠ m in F.toFilter, Small A ε m (u m)) (i : Fin s) :
    Controlled F A.primes (fun m ↦ (u m i : ℚ)) := by
  refine Controlled.of_integral A.rate_pos ?_ (Eventually.of_forall fun _ ↦ int_integral _ _)
  filter_upwards [hsmall, (eventually_gt_atTop 0).filter_mono hF] with m hm hm0
  let e : Fin 1 ↪ Fin s := ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hP : (1 : ℝ) ≤ A.P m := by exact_mod_cast (A.P_pos m : 1 ≤ A.P m)
  have hu : max (1 : ℝ) |(u m i : ℝ)| ≤ (A.P m : ℝ) ^ (1 - ε) := by
    have h : ∀ j, e j = i := fun _ ↦ rfl
    simpa [Small, cost, h] using hm.subtuple e
  rw [Rat.logHeight₁_eq_log_max, mul_comm]
  simp [Rat.num_intCast, Rat.den_intCast, Nat.cast_max, Nat.cast_one,
    max_comm _ (1 : ℝ)]
  have hpx : (A.P m : ℝ) ^ (1 - ε) ≤ A.P m := by
    simpa using rpow_le_rpow_of_exponent_le hP (sub_le_self 1 he.le)
  exact (log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (hu.trans hpx)).trans (A.log_P_bounds m).2

theorem controlled_X (A : Base) (F : Ultrafilter ℕ) : Controlled F A.primes A.X := by
  let h := logHeight₁ ((A.a : ℚ) / A.b)
  refine Controlled.of_integral (H := |h| + 1) (by positivity)
    (Eventually.of_forall fun m ↦ ?_)
    (Eventually.of_forall fun m ↦ away_integral A.b_pos.ne' A.right_primes (A.X_mem m))
  rw [Base.X, logHeight₁_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right ((le_abs_self h).trans (le_add_of_nonneg_right zero_le_one))
    (Nat.cast_nonneg _)

theorem controlled_floor (A : Base) (F : Ultrafilter ℕ) (j : Fin (J + 1)) :
    Controlled F A.primes (fun m ↦ (floors (A.X m) j : ℚ)) := by
  let d := floorWeights J j
  have hd : (0 : ℝ) < d := by exact_mod_cast floorWeights_pos J j
  refine Controlled.of_integral (mul_pos hd A.rate_pos) ?_
    (Eventually.of_forall fun _ ↦ int_integral _ _)
  apply Eventually.of_forall
  intro m
  have eq : floors (A.X m) j = A.P (m * d) := by simp [floors, Base.X, Base.P, pow_mul, d]
  rw [eq, A.height_P]
  refine (A.log_P_bounds _).2.trans_eq ?_
  rw [Nat.cast_mul]
  ring

theorem controlled_data (hF : F.toFilter ≤ atTop) {ε : ℝ} (he : 0 < ε)
    (hsmall : ∀ᶠ m in F.toFilter, Small A ε m (u m)) {x : Label J s}
    (hx : x ∈ rows J s M) : Controlled F A.primes (data A J M u 0 x) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [data_eq hx]
  have eq : col A u 0 x = fun m ↦ (u m x.1 : ℚ) * (A.X m ^ x.2 none *
      ∏ j : Fin (J + 1), (floors (A.X m) j : ℚ) ^ x.2 (some j)) := by
    funext m
    simpa [localPoint, chart] using local_col A u (some p) m x
  rw [eq]
  exact (controlled_coeff hF he hsmall _).mul
    (((controlled_X A F).pow _).mul (Controlled.prod fun j ↦ (controlled_floor A F j).pow _))

end FloorRigidity.Relation
