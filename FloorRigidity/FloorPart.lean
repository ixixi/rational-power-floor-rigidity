module

public import FloorRigidity.Adelic
public import FloorRigidity.ThreeStage
public import DiophantineApproximation.PrimeProducts

/-! Local sizes of the floor of a rational power from the two-dimensional
Subspace Theorem. The prime set may include primes outside the base. -/

@[expose] public section

noncomputable section
namespace FloorRigidity
open Filter Topology Height Real Module Finset Adelic

namespace Adelic

variable {S : Finset Nat.Primes} {b : ℕ}

theorem int_integral (S : Finset Nat.Primes) (n : ℤ) : SIntegral S n := by
  intro p _
  rw [av_some]
  exact_mod_cast (padicNorm.of_int (p := p.val) n)

theorem away_integral (hb : b ≠ 0) (hs : b.primesOf ⊆ S) {x : ℚ}
    (hx : x ∈ away b) : SIntegral S x := by
  obtain ⟨k, n, hn⟩ := hx
  intro p hp
  have hv : av (some p) b = 1 := by
    rw [av_some, (padicNorm.nat_eq_one_iff _).mpr
      (fun h ↦ hp (hs ((Nat.mem_primesOf_iff_dvd hb).mpr h))), Rat.cast_one]
  have h := int_integral S n p hp
  rw [← hn, map_mul, map_pow, hv, one_pow, one_mul] at h
  exact h

/-- Logarithm of the part remaining after removing the primes in S. -/
def logPart (S : Finset Nat.Primes) (x : ℚ) : ℝ :=
  ∑ v ∈ places S, log (av v x)

theorem logPart_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logPart S (x * y) = logPart S x + logPart S y := by
  rw [logPart, logPart, logPart, ← sum_add_distrib]
  exact sum_congr rfl fun v _ ↦ by rw [map_mul, log_mul ((av v).ne_zero hx) ((av v).ne_zero hy)]

theorem logPart_le {x : ℚ} (h : ∀ p ∈ S, av (some p) x ≤ 1) :
    logPart S x ≤ log |(x : ℝ)| := by
  rw [logPart, places, sum_insert (by simp), av_none]
  refine add_le_of_nonpos_right (sum_nonpos ?_)
  intro v hv
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
  exact log_nonpos ((av _).nonneg _) (h p hp)

theorem logPart_le_of_multiple (hb : b ≠ 0) (hs : b.primesOf ⊆ S) {P n : ℤ}
    (hn : n ≠ 0) (hd : LocalMultiple b P n) : logPart S P ≤ log |(n : ℝ)| := by
  obtain ⟨x, hx, he⟩ := hd
  have hne : (P : ℚ) * x ≠ 0 := he ▸ (by exact_mod_cast hn : (n : ℚ) ≠ 0)
  have h := logPart_le (S := S) (x := n) (fun p _ ↦ int_integral ∅ n p (by simp))
  rw [Rat.cast_intCast, he, logPart_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at h
  exact (le_add_of_nonneg_right (sum_log_nonneg (away_integral hb hs hx)
    (right_ne_zero_of_mul hne))).trans h

end Adelic

namespace Base

variable (A : Base)

def primes : Finset Nat.Primes := A.a.primesOf ∪ A.b.primesOf

theorem left_primes : A.a.primesOf ⊆ A.primes := subset_union_left
theorem right_primes : A.b.primesOf ⊆ A.primes := subset_union_right

theorem rate_pos : 0 < log ((A.a : ℝ) / A.b) :=
  log_pos ((one_lt_div (by exact_mod_cast A.b_pos : (0 : ℝ) < A.b)).mpr
    (by exact_mod_cast A.larger))

theorem X_pos (m : ℕ) : 0 < A.X m :=
  pow_pos (div_pos (by exact_mod_cast A.b_pos.trans A.larger)
    (by exact_mod_cast A.b_pos)) _

theorem P_lt_X {m : ℕ} (hm : m ≠ 0) : (A.P m : ℚ) < A.X m := by
  refine (Int.floor_le (A.X m)).lt_of_ne ?_
  intro h
  change (A.P m : ℚ) = A.X m at h
  rw [X, div_pow, eq_div_iff (pow_ne_zero _ (by exact_mod_cast A.b_pos.ne' :
    (A.b : ℚ) ≠ 0))] at h
  have hd : (A.b : ℤ) ^ m ∣ (A.a : ℤ) ^ m :=
    ⟨A.P m, by rw [mul_comm]; exact_mod_cast h.symm⟩
  have hu := Int.isUnit_iff.mp (A.reduced.symm.isCoprime.pow.isUnit_of_dvd hd)
  have hgt : 1 < (A.b : ℤ) ^ m := one_lt_pow₀ (by exact_mod_cast A.nonintegral) hm
  omega

theorem logPart_X {S : Finset Nat.Primes} (hs : A.primes ⊆ S) (m : ℕ) :
    logPart S (A.X m) = 0 := by
  have ha := (A.b_pos.trans A.larger).ne'
  have hin : (A.X m)⁻¹ ∈ away A.a := by
    rw [X, ← inv_pow, inv_div]
    exact rationalPower_mem _ ha _
  have h := sum_log_nonneg (away_integral ha (A.left_primes.trans hs) hin)
    (inv_ne_zero (A.X_pos m).ne')
  simp only [map_inv₀, Real.log_inv, sum_neg_distrib, neg_nonneg] at h
  exact le_antisymm h (sum_log_nonneg (away_integral A.b_pos.ne'
    (A.right_primes.trans hs) (A.X_mem m)) (A.X_pos m).ne')

theorem log_P_bounds (m : ℕ) :
    m * log ((A.a : ℝ) / A.b) - log 2 ≤ log (A.P m : ℝ) ∧
    log (A.P m : ℝ) ≤ m * log ((A.a : ℝ) / A.b) := by
  have hp : (1 : ℝ) ≤ A.P m := by exact_mod_cast (A.P_pos m : 1 ≤ A.P m)
  have h : (A.P m : ℝ) ≤ (A.X m : ℝ) := by exact_mod_cast Int.floor_le (A.X m)
  have h' : (A.X m : ℝ) < (A.P m : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one (A.X m)
  have he : log (A.X m : ℝ) = m * log ((A.a : ℝ) / A.b) := by simp [X, log_pow]
  rw [← he]
  have hp' := zero_lt_one.trans_le hp
  have hu := log_le_log (hp'.trans_le h)
    (show (A.X m : ℝ) ≤ 2 * A.P m by linarith)
  rw [log_mul (by norm_num) hp'.ne'] at hu
  exact ⟨by linarith, log_le_log hp' h⟩

theorem height_P (m : ℕ) : logHeight₁ (A.P m : ℚ) = log (A.P m : ℝ) := by
  have hp := A.P_pos m
  have h : 1 ≤ (A.P m).natAbs := by omega
  rw [Rat.logHeight₁_eq_log_max]
  simp [max_eq_left h, abs_of_pos (show (0 : ℝ) < A.P m by
    exact_mod_cast hp)]

private def pair (m : ℕ) : Fin 2 → ℚ := ![A.X m, A.P m]

theorem eventually_linear {c d : ℚ} (hcd : c ≠ 0 ∨ d ≠ 0) :
    ∀ᶠ m in atTop, c * A.X m + d * (A.P m : ℚ) ≠ 0 := by
  by_cases h : c + d = 0
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hd : d ≠ 0 := by intro he; simp [he] at h hcd; contradiction
    have he : c = -d := by linarith
    rw [he, neg_mul, neg_add_eq_sub, ← mul_sub]
    exact mul_ne_zero hd (sub_ne_zero.mpr (A.P_lt_X hm.ne').ne)
  have hr : (1 : ℚ) < A.a / (A.b : ℚ) :=
    (one_lt_div (by exact_mod_cast A.b_pos : (0 : ℚ) < A.b)).mpr (by exact_mod_cast A.larger)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hr).eventually_gt_atTop
    (|d| / |c + d|)] with m hm
  rw [div_lt_iff₀ (abs_pos.mpr h)] at hm
  intro he
  have e : A.X m * (c + d) = d * (A.X m - (A.P m : ℚ)) := by linarith
  have hh : |A.X m * (c + d)| ≤ |d| := by
    rw [e, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [P, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _)), sub_le_iff_le_add']
    exact (Int.lt_floor_add_one _).le
  rw [abs_mul, abs_of_pos (A.X_pos m)] at hh
  exact hm.not_ge hh

private theorem pair_avoids (l : Dual ℚ (Fin 2 → ℚ)) (hl : l ≠ 0) :
    ∀ᶠ m in atTop, l (A.pair m) ≠ 0 := by
  have expand (x : Fin 2 → ℚ) :
      l x = l ![1, 0] * x 0 + l ![0, 1] * x 1 := by
    have e : x = x 0 • ![1, (0 : ℚ)] + x 1 • ![0, (1 : ℚ)] := by
      funext i
      fin_cases i <;> simp
    calc
      l x = l (x 0 • ![1, 0] + x 1 • ![0, 1]) := congrArg l e
      _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have h : l ![1, 0] ≠ 0 ∨ l ![0, 1] ≠ 0 := by
    by_contra! h
    apply hl
    exact LinearMap.ext fun x ↦ by rw [expand, h.1, h.2]; simp
  filter_upwards [A.eventually_linear h] with m hm
  rwa [expand]

private def forms (v : Option Nat.Primes) : Fin 2 → Dual ℚ (Fin 2 → ℚ) :=
  let e : Fin 2 → Dual ℚ (Fin 2 → ℚ) := fun i ↦ LinearMap.proj i
  ![e 0, if v = none then e 0 - e 1 else e 1]

private theorem forms_indep (v : Option Nat.Primes) :
    LinearIndependent ℚ (forms v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have e (x : Fin 2 → ℚ) := LinearMap.congr_fun hc x
  have h₁ := e ![0, 1]
  have h₀ := e ![1, 0]
  cases v <;> simp [Fin.sum_univ_two, forms] at h₁ h₀ <;>
    fin_cases i <;> simp_all

private theorem forms_sum {S : Finset Nat.Primes} (hs : A.primes ⊆ S) (m : ℕ) :
    (∑ v ∈ places S, ∑ i, log (av v (forms v i (A.pair m)))) ≤
      logPart S (A.P m) - log (A.P m : ℝ) := by
  have h (v : Option Nat.Primes) :
      (∑ i, log (av v (forms v i (A.pair m)))) ≤
        log (av v (A.X m)) + log (av v (A.P m)) -
          (if v = none then log (A.P m : ℝ) else 0) := by
    cases v with
    | some p => simp [Fin.sum_univ_two, forms, pair]
    | none =>
      have hp : (0 : ℝ) < A.P m := by exact_mod_cast A.P_pos m
      have hf : (A.P m : ℝ) ≤ (A.X m : ℝ) := by exact_mod_cast Int.floor_le (A.X m)
      have ht : (A.X m : ℝ) < (A.P m : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one (A.X m)
      simp [Fin.sum_univ_two, forms, pair, av_none, abs_of_pos hp]
      exact log_nonpos (sub_nonneg.mpr hf) (by linarith)
  have he := sum_le_sum (s := places S) (fun v _ ↦ h v)
  rw [sum_sub_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left (none_mem_places S),
    ← logPart, A.logPart_X hs, zero_add] at he
  exact he

/-- Removing any fixed finite set of primes loses only o(m) in the logarithm
of the floor. The prime set here is enlarged to include the primes of a,b. -/
theorem logPart_P {S : Finset Nat.Primes} (hs : A.primes ⊆ S)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, log (A.P m : ℝ) - δ * m ≤ logPart S (A.P m) := by
  let h := logHeight₁ ((A.a : ℚ) / A.b)
  let r := log ((A.a : ℝ) / A.b)
  have hc : 0 < max h r := A.rate_pos.trans_le (le_max_right _ _)
  have hh (m : ℕ) (i : Fin 2) : logHeight₁ (A.pair m i) ≤ max h r * m := by
    fin_cases i
    · change logHeight₁ (A.X m) ≤ _
      rw [X, logHeight₁_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg m)
    · change logHeight₁ (A.P m : ℚ) ≤ _
      rw [height_P, mul_comm]
      exact (A.log_P_bounds m).2.trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg m))
  have hint (m : ℕ) (i : Fin 2) : SIntegral S (A.pair m i) := by
    fin_cases i
    · exact away_integral A.b_pos.ne' (A.right_primes.trans hs) (A.X_mem m)
    · exact int_integral S (A.P m)
  have est := changeOfBasis (N := fun m : ℕ ↦ (m : ℝ))
    (D := fun _ ↦ 1) (g := fun _ ↦ 1) tendsto_natCast_atTop_atTop S forms
    (fun v _ ↦ forms_indep v) A.pair_avoids hc (Eventually.of_forall hh)
    (by simp) (by simp) (by simp)
    (Eventually.of_forall fun _ p _ ↦ p.property.not_dvd_one)
    (by simpa using Eventually.of_forall (f := atTop) hint) hδ
  filter_upwards [est] with m hm
  rw [Nat.cast_one, Real.log_one, mul_zero] at hm
  linarith [A.forms_sum hs m]

theorem short_multiple {ε : ℝ} (he : 0 < ε) {K : ℝ} (hk : 0 < K) :
    ∀ᶠ m in atTop, ∀ n : ℤ, |(n : ℝ)| ≤ K * (A.P m : ℝ) ^ (1 - ε) →
      LocalMultiple A.b (A.P m) n → n = 0 := by
  let δ := ε * log ((A.a : ℝ) / A.b) / 2
  have hd : 0 < δ := half_pos (mul_pos he A.rate_pos)
  filter_upwards [A.logPart_P (Subset.refl _) hd,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
      ((log K + ε * log 2) / δ)] with m hm ht
  intro n hn hdvd
  by_contra hn0
  have hn' : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn0)
  have h := logPart_le_of_multiple A.b_pos.ne' A.right_primes hn0 hdvd
  have hp : 0 < (A.P m : ℝ) := by exact_mod_cast A.P_pos m
  have hu := log_le_log hn' hn
  rw [log_mul hk.ne' (Real.rpow_pos_of_pos hp _).ne', log_rpow hp] at hu
  rw [div_lt_iff₀ hd] at ht
  dsimp [δ] at hm ht
  linarith [mul_le_mul_of_nonneg_left (A.log_P_bounds m).1 he.le]

theorem transfer_constant : Transfers A constantForm := by
  intro ε he
  filter_upwards [A.short_multiple he zero_lt_one] with m hm
  intro u hu
  have h : |(u 0 : ℝ)| ≤ 1 * (A.P m : ℝ) ^ (1 - ε) := by
    simp [Small, cost] at hu
    simpa using hu.2
  simp only [weighted, constantForm, evalZ, map_one, mul_one, Finset.univ_unique,
    Finset.sum_singleton, Fin.default_eq_zero]
  constructor
  · exact fun hd ↦ by exact_mod_cast (hm _ h hd)
  · intro hz
    rw [hz]
    exact ⟨0, (away A.b).zero_mem, by simp⟩

end Base

/-- The exact error relation fails eventually for every pair of integers,
uniformly, for every reduced nonintegral rational base greater than one. -/
theorem eventual_error_gap_all (A : Base) :
    ∀ᶠ m in atTop, ∀ c d : ℤ,
      delta (A.X m) (A.P m) (U A m) 9 ≠
        (d : ℚ) * delta (A.X m) (A.P m) (Q A m) 3 + c := by
  filter_upwards [eventually_not_dvd A.transfer_constant (9 ^ 8) (by decide)] with m hm
  intro c d h
  exact hm (dvd_trans (dvd_pow_self _ (by decide : 8 ≠ 0)) (exact_identity_dvd m c d h))

end FloorRigidity
