module

public import FloorRigidity.FloorPart
public import FloorRigidity.ScaleComparison

/-! Height bounds and common denominators for the finite lists of Theorem 2.2.
The denominator may depend on the index of the sequence, and its logarithm
must be sublinear along the chosen ultrafilter. -/

@[expose] public section

noncomputable section
namespace FloorRigidity.Adelic
open Filter Finset Real Height Topology

variable {F : Ultrafilter ℕ} {S : Finset Nat.Primes} {x y : ℕ → ℚ}

/-- Linear growth of the logarithmic height, and integrality outside `S`
after multiplying by a positive integer of sublinear logarithmic height. -/
def Controlled (F : Ultrafilter ℕ) (S : Finset Nat.Primes) (x : ℕ → ℚ) : Prop :=
  ∃ (H : ℝ) (Q : ℕ → ℕ), 0 < H ∧
    (∀ᶠ m in F.toFilter, logHeight₁ (x m) ≤ H * m) ∧ (∀ m, 0 < Q m) ∧
    Tendsto (fun m => log (Q m) / m) F.toFilter (𝓝 0) ∧
    (∀ᶠ m in F.toFilter, SIntegral S ((Q m : ℚ) * x m))

theorem SIntegral.mul {u v : ℚ} (hu : SIntegral S u) (hv : SIntegral S v) :
    SIntegral S (u * v) := by
  intro p hp
  rw [map_mul]
  exact (mul_le_of_le_one_left ((av _).nonneg _) (hu p hp)).trans (hv p hp)

theorem SIntegral.nat (S : Finset Nat.Primes) (n : ℕ) : SIntegral S n := by
  simpa using int_integral S (n : ℤ)

namespace Controlled

/-- The reduced denominator clears any rational coefficient of small height. -/
theorem small (hF : F.toFilter ≤ atTop)
    (hx : Tendsto (fun m => logHeight₁ (x m) / (m : ℝ)) F.toFilter (𝓝 0)) :
    Controlled F S x := by
  refine ⟨1, fun m => (x m).den, zero_lt_one, ?_, fun _ => Rat.den_pos _, ?_, ?_⟩
  · filter_upwards [hx.eventually_lt_const zero_lt_one,
      (eventually_gt_atTop 0).filter_mono hF] with m hm hpos
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hpos)).mp hm |>.le
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx ?_ ?_
    · intro m
      exact div_nonneg (log_nonneg (by exact_mod_cast (Rat.den_pos (x m) : 1 ≤ (x m).den)))
        (Nat.cast_nonneg m)
    · intro m
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
      rw [Rat.logHeight₁_eq_log_max]
      exact log_le_log (Nat.cast_pos.mpr (Rat.den_pos _))
        (Nat.cast_le.mpr (le_max_right _ _))
  · exact Eventually.of_forall fun m => by
      rw [Rat.den_mul_eq_num]
      exact int_integral _ _

theorem of_integral {H : ℝ} (hH : 0 < H)
    (hh : ∀ᶠ m in F.toFilter, logHeight₁ (x m) ≤ H * m)
    (hint : ∀ᶠ m in F.toFilter, SIntegral S (x m)) : Controlled F S x :=
  ⟨H, fun _ => 1, hH, hh, fun _ => Nat.one_pos, by simp, by simpa using hint⟩

theorem one : Controlled F S (fun _ => 1) := by
  apply of_integral zero_lt_one
  · simp
  · exact Eventually.of_forall fun _ => by simpa using SIntegral.nat S 1

theorem mul (hx : Controlled F S x) (hy : Controlled F S y) :
    Controlled F S (fun m => x m * y m) := by
  obtain ⟨H, Q, hH, hh, hQ, ho, hq⟩ := hx
  obtain ⟨K, R, hK, hk, hR, hp, hr⟩ := hy
  refine ⟨H + K, fun m => Q m * R m, add_pos hH hK, ?_,
    fun m => Nat.mul_pos (hQ m) (hR m), ?_, ?_⟩
  · filter_upwards [hh, hk] with m hm hn
    rw [add_mul]
    exact (logHeight₁_mul_le _ _).trans (add_le_add hm hn)
  · have ht := ho.add hp
    rw [add_zero] at ht
    refine ht.congr fun m => ?_
    rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr (hQ m).ne')
      (Nat.cast_ne_zero.mpr (hR m).ne'), add_div]
  · filter_upwards [hq, hr] with m hm hn
    rw [Nat.cast_mul, mul_mul_mul_comm]
    exact hm.mul hn

theorem pow (hx : Controlled F S x) (k : ℕ) : Controlled F S (fun m => x m ^ k) := by
  induction k with
  | zero => simpa using (one (F := F) (S := S))
  | succ k ih => simpa only [pow_succ] using ih.mul hx

theorem prod_finset {ι : Type*} {x : ι → ℕ → ℚ} (s : Finset ι)
    (hx : ∀ i ∈ s, Controlled F S (x i)) :
    Controlled F S (fun m => ∏ i ∈ s, x i m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (F := F) (S := S))
  | @insert i s hi ih =>
    simpa only [prod_insert hi] using (hx i (mem_insert_self i s)).mul
      (ih fun j hj => hx j (mem_insert_of_mem hj))

theorem prod {ι : Type*} [Fintype ι] {x : ι → ℕ → ℚ}
    (hx : ∀ i, Controlled F S (x i)) : Controlled F S (fun m => ∏ i, x i m) :=
  prod_finset univ fun i _ => hx i

/-- A bound linear in an exponent is linear in the parameter
whenever their ratio has a finite limit. -/
private theorem of_scale (hF : F.toFilter ≤ atTop) {n : ℕ → ℕ} {r : ℝ}
    (hn : Tendsto (fun m => (n m : ℝ) / m) F.toFilter (𝓝 r))
    {K : ℝ} (hh : ∀ m, logHeight₁ (x m) ≤ (n m : ℝ) * K)
    (hint : ∀ m, SIntegral S (x m)) : Controlled F S x := by
  have hK : r * K < |r * K| + 1 := (le_abs_self _).trans_lt (lt_add_one _)
  refine of_integral (add_pos_of_nonneg_of_pos (abs_nonneg (r * K)) zero_lt_one)
    ?_ (Eventually.of_forall hint)
  filter_upwards [(hn.mul_const K).eventually_lt_const hK,
    (eventually_gt_atTop 0).filter_mono hF] with m hm hpos
  rw [div_mul_eq_mul_div, div_lt_iff₀ (Nat.cast_pos.mpr hpos)] at hm
  exact (hh m).trans hm.le

theorem invX (A : Base) (hF : F.toFilter ≤ atTop) {n : ℕ → ℕ} {r : ℝ}
    (hn : Tendsto (fun m => (n m : ℝ) / m) F.toFilter (𝓝 r)) :
    Controlled F A.primes (fun m => (A.X (n m))⁻¹) := by
  refine of_scale hF hn (K := logHeight₁ ((A.a : ℚ) / A.b)) ?_ ?_
  · intro m
    rw [logHeight₁_inv, Base.X, logHeight₁_pow]
  · intro m
    have ha := (A.b_pos.trans A.larger).ne'
    apply away_integral ha A.left_primes
    rw [Base.X, ← inv_pow, inv_div]
    exact rationalPower_mem _ ha _

theorem floorX (A : Base) (hF : F.toFilter ≤ atTop) {n : ℕ → ℕ} {r : ℝ}
    (hn : Tendsto (fun m => (n m : ℝ) / m) F.toFilter (𝓝 r)) :
    Controlled F A.primes (fun m => (A.P (n m) : ℚ)) := by
  refine of_scale hF hn (K := log ((A.a : ℝ) / A.b)) ?_ (fun _ => int_integral _ _)
  intro m
  rw [A.height_P]
  exact (A.log_P_bounds _).2

/-- A common height bound and denominator for a fixed finite list.
The empty list is permitted. -/
theorem uniform (hF : F.toFilter ≤ atTop) {ι : Type*} [Fintype ι] {x : ι → ℕ → ℚ}
    (hx : ∀ i, Controlled F S (x i)) :
    ∃ (H : ℝ) (Q : ℕ → ℕ), 0 < H ∧
      (∀ᶠ m in F.toFilter, ∀ i, logHeight₁ (x i m) ≤ H * m) ∧
      (∀ᶠ m in F.toFilter, 0 < Q m) ∧
      Tendsto (fun m => log (Q m) / m) F.toFilter (𝓝 0) ∧
      (∀ᶠ m in F.toFilter, ∀ i, SIntegral S ((Q m : ℚ) * x i m)) := by
  unfold Controlled at hx
  choose H Q hH hh hQ ho hint using hx
  refine ⟨(∑ i, H i) + 1, fun m => ∏ i, Q i m,
    add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => (hH i).le) zero_lt_one, ?_,
    Eventually.of_forall fun m => prod_pos fun i _ => hQ i m, ?_, ?_⟩
  · filter_upwards [eventually_all.mpr hh,
      (eventually_gt_atTop 0).filter_mono hF] with m hm hpos i
    have hle : H i ≤ (∑ j, H j) + 1 :=
      (single_le_sum (fun j _ => (hH j).le) (mem_univ i)).trans (le_add_of_nonneg_right
        zero_le_one)
    exact (hm i).trans (mul_le_mul_of_nonneg_right hle (Nat.cast_pos.mpr hpos).le)
  · have ht := tendsto_finsetSum univ (fun i _ => ho i)
    simp only [sum_const_zero] at ht
    refine ht.congr fun m => ?_
    rw [Nat.cast_prod, log_prod (fun i _ => Nat.cast_ne_zero.mpr (hQ i m).ne'), sum_div]
  · filter_upwards [eventually_all.mpr hint] with m hm i
    obtain ⟨d, hd⟩ := dvd_prod_of_mem (fun j => Q j m) (mem_univ i)
    rw [hd, Nat.cast_mul, mul_comm _ (d : ℚ), mul_assoc]
    exact (SIntegral.nat S d).mul (hm i)

end Controlled
end FloorRigidity.Adelic
