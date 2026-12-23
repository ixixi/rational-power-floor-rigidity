module

public import FloorRigidity.FloorPart
public import FloorRigidity.ScaleComparison

/-! Local estimates for the two families of columns in separation of scales. -/

@[expose] public section

noncomputable section
namespace FloorRigidity
open Filter Topology Height Real Finset Adelic

namespace Adelic

theorem log_av_le (v : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) :
    log (av v x) ≤ logHeight₁ x := by
  have hd : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hd' : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  have hn : x.num ≠ 0 := Rat.num_ne_zero.mpr hx
  have e := congrArg (av v) x.den_mul_eq_num
  rw [map_mul] at e
  have h := congrArg Real.log e
  rw [log_mul ((av v).ne_zero hd') ((av v).ne_zero hx)] at h
  rw [Rat.logHeight₁_eq_log_max]
  cases v with
  | none =>
    simp only [av_none, Rat.cast_natCast, Rat.cast_intCast, abs_of_pos hd] at h ⊢
    have he : |(x.num : ℝ)| ≤ ((max x.num.natAbs x.den : ℕ) : ℝ) := by simp
    have hd1 : 0 ≤ log (x.den : ℝ) := log_nonneg (by exact_mod_cast x.den_pos)
    linarith [log_le_log (abs_pos.mpr (by exact_mod_cast hn)) he]
  | some p =>
    have hi : SIntegral {p} x.den := by simpa using int_integral {p} (x.den : ℤ)
    have hp := sum_log_nonneg hi hd'
    simp [places, av_none, abs_of_pos hd] at hp
    have hu := log_nonpos ((av (some p)).nonneg _) (int_integral ∅ x.num p (by simp))
    have he : (x.den : ℝ) ≤ ((max x.num.natAbs x.den : ℕ) : ℝ) := by simp
    linarith [log_le_log hd he]

variable {F : Ultrafilter ℕ} {N : ℕ → ℝ} {v : Option Nat.Primes}
  {x y : ℕ → ℚ} {s t : ℝ}

theorem SlopeBound.mul (hx : SlopeBound F N v x s) (hy : SlopeBound F N v y t) :
    SlopeBound F N v (fun m ↦ x m * y m) (s + t) := by
  intro δ hδ
  filter_upwards [hx _ (half_pos hδ), hy _ (half_pos hδ)] with m h₁ h₂
  intro he
  have hx0 := left_ne_zero_of_mul he
  have hy0 := right_ne_zero_of_mul he
  rw [map_mul, log_mul ((av v).ne_zero hx0) ((av v).ne_zero hy0)]
  linarith [h₁ hx0, h₂ hy0]

theorem SlopeBound.zero {x : ℕ → ℚ} (hF : F.toFilter ≤ atTop)
    (hx : ∀ m, av v (x m) ≤ 1) :
    SlopeBound F (fun m ↦ m) v x 0 := by
  intro δ hδ
  filter_upwards [hF (eventually_gt_atTop 0)] with m _
  intro _
  exact (log_nonpos ((av _).nonneg _) (hx m)).trans (by positivity)

theorem SlopeBound.pow (hF : F.toFilter ≤ atTop)
    (hx : SlopeBound F (fun m ↦ m) v x s) (n : ℕ) :
    SlopeBound F (fun m ↦ m) v (fun m ↦ x m ^ n) (n * s) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact SlopeBound.zero hF (fun _ ↦ by simp)
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

theorem SlopeBound.prod {ι : Type*} [Fintype ι] {f : ι → ℕ → ℚ} {a : ι → ℝ}
    (hF : F.toFilter ≤ atTop) (h : ∀ i, SlopeBound F (fun m ↦ m) v (f i) (a i)) :
    SlopeBound F (fun m ↦ m) v (fun m ↦ ∏ i, f i m) (∑ i, a i) := by
  classical
  generalize (univ : Finset ι) = S
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty]
    exact SlopeBound.zero hF (fun _ ↦ by simp)
  | @insert i S hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact (h i).mul ih

theorem SlopeBound.small (hF : F.toFilter ≤ atTop)
    (hx : Tendsto (fun m ↦ logHeight₁ (x m) / (m : ℝ)) F.toFilter (𝓝 0)) :
    SlopeBound F (fun m ↦ m) v x 0 := by
  intro δ hδ
  filter_upwards [hx.eventually (gt_mem_nhds hδ), hF (eventually_gt_atTop 0)] with m hm hp
  intro hn
  rw [zero_add]
  exact (log_av_le v hn).trans ((div_lt_iff₀ (by exact_mod_cast hp : (0 : ℝ) < m)).mp hm).le

end Adelic

namespace Base

variable (A : Base)

/-- Local rate for inverse powers. -/
def slope (v : Option Nat.Primes) : ℝ := log (av v ((A.a : ℚ) / A.b)⁻¹)

theorem slope_none : A.slope none = -log ((A.a : ℝ) / A.b) := by
  have ha : (0 : ℝ) < A.a := by exact_mod_cast A.b_pos.trans A.larger
  have hb : (0 : ℝ) < A.b := by exact_mod_cast A.b_pos
  rw [slope, map_inv₀, log_inv, av_none, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    abs_of_pos (div_pos ha hb)]

theorem disjoint_primes : Disjoint A.a.primesOf A.b.primesOf := by
  rw [Finset.disjoint_left]
  intro p hp hq
  have hd := Nat.dvd_gcd ((Nat.mem_primesOf_iff_dvd (A.b_pos.trans A.larger).ne').mp hp)
    ((Nat.mem_primesOf_iff_dvd A.b_pos.ne').mp hq)
  rw [A.reduced.gcd_eq_one] at hd
  exact p.property.not_dvd_one hd

private theorem sum_logs (n : ℕ) (hn : n ≠ 0) :
    (∑ p ∈ n.primesOf, log (av (some p) n)) = -log n := by
  rw [← log_prod (fun p _ ↦ (av (some p)).ne_zero
    (by exact_mod_cast hn : (n : ℚ) ≠ 0))]
  simp only [av_some, ← Rat.cast_prod, Rat.prod_padicNorm_natCast n.primesOf n hn
    (fun _ h ↦ (Nat.mem_primesOf_iff_dvd hn).mpr h), Rat.cast_inv, Rat.cast_natCast, log_inv]

theorem slope_some (p : Nat.Primes) :
    A.slope (some p) = log (av (some p) A.b) - log (av (some p) A.a) := by
  rw [slope, inv_div, map_div₀, Real.log_div
    ((av _).ne_zero (by exact_mod_cast A.b_pos.ne' : (A.b : ℚ) ≠ 0))
    ((av _).ne_zero (by exact_mod_cast (A.b_pos.trans A.larger).ne' : (A.a : ℚ) ≠ 0))]

private theorem av_unit (p : Nat.Primes) {n : ℕ} (hn : n ≠ 0) (hp : p ∉ n.primesOf) :
    av (some p) n = 1 := by
  rw [av_some, (padicNorm.nat_eq_one_iff _).mpr
    (fun h ↦ hp ((Nat.mem_primesOf_iff_dvd hn).mpr h)), Rat.cast_one]

theorem slope_left : (∑ p ∈ A.a.primesOf, A.slope (some p)) =
    log ((A.a : ℝ) / A.b) + log A.b := by
  have ha := (A.b_pos.trans A.larger).ne'
  rw [Real.log_div (by exact_mod_cast ha) (by exact_mod_cast A.b_pos.ne'), sub_add_cancel]
  have he : ∀ p ∈ A.a.primesOf, A.slope (some p) = -log (av (some p) A.a) := by
    intro p hp
    rw [A.slope_some, av_unit p A.b_pos.ne' (disjoint_left.mp A.disjoint_primes hp),
      log_one, zero_sub]
  rw [sum_congr rfl he, sum_neg_distrib, sum_logs A.a ha, neg_neg]

theorem slope_right : (∑ p ∈ A.b.primesOf, A.slope (some p)) = -log A.b := by
  have he : ∀ p ∈ A.b.primesOf, A.slope (some p) = log (av (some p) A.b) := by
    intro p hp
    rw [A.slope_some, av_unit p (A.b_pos.trans A.larger).ne'
      (disjoint_left.mp A.disjoint_primes.symm hp), log_one, sub_zero]
  rw [sum_congr rfl he, sum_logs A.b A.b_pos.ne']

variable {F : Ultrafilter ℕ} {n : ℕ → ℕ} {r : ℝ}

theorem invX_bound (v : Option Nat.Primes) (hF : F.toFilter ≤ atTop)
    (hn : Tendsto (fun m ↦ (n m : ℝ) / m) F.toFilter (𝓝 r)) :
    SlopeBound F (fun m ↦ m) v (fun m ↦ (A.X (n m))⁻¹) (r * A.slope v) := by
  intro δ hδ
  filter_upwards [(hn.mul_const (A.slope v)).eventually (gt_mem_nhds
    (lt_add_of_pos_right (r * A.slope v) hδ)), hF (eventually_gt_atTop 0)] with m hm hp
  intro _
  rw [X, ← inv_pow, map_pow, log_pow]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by exact_mod_cast hp : (0 : ℝ) < m)] at hm
  exact hm.le

theorem floor_ratio_bound (p : Nat.Primes) (hF : F.toFilter ≤ atTop)
    (hn : Tendsto (fun m ↦ (n m : ℝ) / m) F.toFilter (𝓝 r)) :
    SlopeBound F (fun m ↦ m) (some p)
      (fun m ↦ (A.P (n m) : ℚ) / A.X (n m)) (r * A.slope (some p)) := by
  have h := SlopeBound.zero (x := fun m ↦ (A.P (n m) : ℚ)) (v := some p) hF
    (fun m ↦ int_integral ∅ _ p (by simp))
  simpa only [zero_add, div_eq_mul_inv] using h.mul (A.invX_bound (some p) hF hn)

theorem shifted_bound (hF : F.toFilter ≤ atTop)
    (hn : Tendsto (fun m ↦ (n m : ℝ) / m) F.toFilter (𝓝 r)) :
    SlopeBound F (fun m ↦ m) none
      (fun m ↦ (A.P (n m) : ℚ) / A.X (n m) - 1) (r * A.slope none) := by
  have he (m : ℕ) : av none ((A.P (n m) : ℚ) - A.X (n m)) ≤ 1 := by
    rw [av_none, Rat.cast_sub, Rat.cast_intCast]
    have h : (A.P (n m) : ℝ) ≤ (A.X (n m) : ℝ) := by exact_mod_cast Int.floor_le (A.X (n m))
    have h' : (A.X (n m) : ℝ) < (A.P (n m) : ℝ) + 1 := by
      exact_mod_cast Int.lt_floor_add_one (A.X (n m))
    rw [abs_le]
    constructor <;> linarith
  have h := (SlopeBound.zero hF he).mul (A.invX_bound none hF hn)
  rw [zero_add] at h
  simpa only [sub_mul, mul_inv_cancel₀ (A.X_pos _).ne', div_eq_mul_inv] using h

end Base
end FloorRigidity
