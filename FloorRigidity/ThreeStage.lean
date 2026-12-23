module

public import FloorRigidity.Transfer
public import FloorRigidity.Denominator
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-! The three-stage consequence uses only the list (Y₂,Y₁,1).
The last entry supplies the necessary information at primes dividing b. -/

@[expose] public section

namespace FloorRigidity

open Filter Topology

theorem exists_saving (A : Base) (C : ℝ) (hc : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop, C * (A.P m : ℝ) ^ δ ≤ (A.b : ℝ) ^ m := by
  let r : ℝ := A.a / (A.b : ℝ)
  have hb : (1 : ℝ) < A.b := by exact_mod_cast A.nonintegral
  have hr : 0 < r := div_pos (by exact_mod_cast A.b_pos.trans A.larger)
    (zero_lt_one.trans hb)
  have hlim : Tendsto (fun z : ℝ ↦ r ^ z) (𝓝[>] 0) (𝓝 (r ^ (0 : ℝ))) :=
    (Real.continuous_const_rpow hr.ne').continuousWithinAt
  have hlt := hlim.eventually (gt_mem_nhds (show r ^ (0 : ℝ) < A.b by simpa using hb))
  obtain ⟨δ, hδ, hδb⟩ := ((eventually_mem_set.mpr
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).and hlt).exists
  have hd := Real.rpow_pos_of_pos hr δ
  have hg : 1 < A.b / r ^ δ := (one_lt_div hd).mpr hδb
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hg).eventually_gt_atTop C] with m hm
  rw [div_pow, lt_div_iff₀ (pow_pos hd m)] at hm
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hm.le
  have hp : (A.P m : ℝ) ≤ r ^ m := by
    have he : ((A.P m : ℚ) : ℝ) ≤ ((A.X m : ℚ) : ℝ) := Rat.cast_le.mpr (Int.floor_le _)
    simpa [Base.X, r] using he
  rw [← Real.rpow_mul_natCast hr.le, mul_comm δ, Real.rpow_natCast_mul hr.le]
  exact Real.rpow_le_rpow (by exact_mod_cast (A.P_pos m).le : (0 : ℝ) ≤ A.P m) hp (Set.mem_Ioi.mp hδ).le

variable {A : Base}

/-- If b^m divides C P, its positive quotient would be a short integer multiple
of P in the localization. No assumption about gcd(P,b) is needed. -/
theorem eventually_not_dvd (h : Transfers A constantForm) (C : ℤ) (hc : 0 < C) :
    ∀ᶠ m in atTop, ¬ (A.b : ℤ) ^ m ∣ C * A.P m := by
  obtain ⟨δ, hd, hbound⟩ := exists_saving A C (by exact_mod_cast hc)
  filter_upwards [hbound, no_small_multiple h hd] with m hsize hsmall
  rintro ⟨N, hN⟩
  have hb : 0 < (A.b : ℤ) ^ m := pow_pos (by exact_mod_cast A.b_pos) m
  have hn : 0 < N := pos_of_mul_pos_right (hN ▸ mul_pos hc (A.P_pos m) :
    0 < (A.b : ℤ) ^ m * N) hb.le
  apply hsmall N hn
  · have hp : 0 < (A.P m : ℝ) := by exact_mod_cast A.P_pos m
    have he : (C : ℝ) * A.P m = (A.b : ℝ) ^ m * N := by exact_mod_cast hN
    rw [Real.rpow_sub hp, Real.rpow_one, le_div_iff₀ (Real.rpow_pos_of_pos hp δ)]
    apply (mul_le_mul_iff_right₀ (by exact_mod_cast hc : (0 : ℝ) < C)).mp
    rw [he, mul_comm (N : ℝ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsize (by exact_mod_cast hn.le : (0 : ℝ) ≤ N)
  · apply (localMultiple_int_iff A.b_pos.ne').mpr
    exact ⟨m, C, hN.symm.trans (mul_comm _ _)⟩

def Q (A : Base) (m : ℕ) : ℤ := ⌊A.X m ^ 3⌋
def U (A : Base) (m : ℕ) : ℤ := ⌊A.X m ^ 9⌋

theorem exact_identity_dvd (m : ℕ) (c d : ℤ)
    (he : delta (A.X m) (A.P m) (U A m) 9 =
      (d : ℚ) * delta (A.X m) (A.P m) (Q A m) 3 + c) :
    ((A.b : ℤ) ^ m) ^ 8 ∣ 9 ^ 8 * A.P m := by
  have h : A.X m = (((A.a : ℤ) ^ m : ℤ) : ℚ) / (((A.b : ℤ) ^ m : ℤ) : ℚ) := by
    simp [Base.X, div_pow]
  rw [h] at he
  have hb : (A.b : ℤ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast A.b_pos.ne')
  exact denominator_obstruction hb A.reduced.symm.isCoprime.pow
    (A.P m) (Q A m) (U A m) c d he

/-- For A < b^8, the exact error identity is eventually impossible for all c,d.
This statement concerns equality in ℚ and needs no transfer hypothesis. -/
theorem eventual_error_gap (hbase : A.a < A.b ^ 9) :
    ∀ᶠ m in atTop, ∀ c d : ℤ,
      delta (A.X m) (A.P m) (U A m) 9 ≠
        (d : ℚ) * delta (A.X m) (A.P m) (Q A m) 3 + c := by
  let r := (A.a : ℚ) / A.b
  have hb : (0 : ℚ) < A.b := by exact_mod_cast A.b_pos
  have hr : 0 < r := div_pos (by exact_mod_cast A.b_pos.trans A.larger) hb
  have hlt : 1 < (A.b : ℚ) ^ 8 / r := by
    rw [one_lt_div hr, show r = (A.a : ℚ) / A.b from rfl, div_lt_iff₀ hb, ← pow_succ]
    exact_mod_cast hbase
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hlt).eventually_gt_atTop (9 ^ 8)]
    with m hm
  intro c d he
  have hd := Int.le_of_dvd (mul_pos (by decide : (0 : ℤ) < 9 ^ 8) (A.P_pos m))
    (exact_identity_dvd m c d he)
  rw [div_pow, lt_div_iff₀ (pow_pos hr m), ← pow_mul, mul_comm 8 m, pow_mul] at hm
  have hu : (9 : ℚ) ^ 8 * A.P m ≤ 9 ^ 8 * r ^ m :=
    mul_le_mul_of_nonneg_left (Int.floor_le (A.X m)) (by norm_num)
  exact (not_lt_of_ge (by exact_mod_cast hd : ((A.b : ℚ) ^ m) ^ 8 ≤ 9 ^ 8 * A.P m))
    (hu.trans_lt hm)

theorem gap_of_not_dvd (m : ℕ) (hg : ¬ (A.b : ℤ) ^ m ∣ 9 ^ 8 * A.P m)
    (c d : ℤ) : weighted threeForms ![1, -d, -c] (rounded 2 (A.X m)) ≠ 0 := by
  rw [weighted_three, ne_eq, sub_eq_zero, sub_eq_iff_eq_add']
  intro he
  exact hg (dvd_trans (dvd_pow_self _ (by decide : 8 ≠ 0)) (exact_identity_dvd m c d he))

theorem transfers_constant (h : Transfers A threeForms) : Transfers A constantForm := by
  intro ε he
  filter_upwards [h ε he] with m hm
  intro u hs
  have hs' : Small A ε m ![0, 0, u 0] := by
    simpa [Small, cost, Fin.prod_univ_succ] using hs
  have eq (v : Option (Fin 3) → ℚ) :
      weighted threeForms ![0, 0, u 0] v = weighted constantForm u v := by
    simp [weighted, threeForms, constantForm, Fin.sum_univ_succ]
  simpa only [eq] using hm _ hs'

/-- A deduction from one instance of transfer, for every reduced nonintegral
rational base greater than one. The congruence in the premise is in ℤ. -/
theorem three_stage (h₃ : Transfers A threeForms)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ c d : ℤ, A.P m ∣ U A m - d * Q A m - c →
      (A.P m : ℝ) ^ (1 - ε) < ((max 1 |c| * max 1 |d| : ℤ) : ℝ) := by
  filter_upwards [eventually_not_dvd (transfers_constant h₃) (9 ^ 8) (by decide), h₃ ε he] with m hg ht
  intro c d hcong
  by_contra! h
  have hs : Small A ε m ![1, -d, -c] := by rwa [Small, cost_three]
  apply gap_of_not_dvd m hg c d
  apply (ht _ hs).mp
  rw [weighted_three]
  have hd : LocalMultiple A.b (A.P m) (↑(U A m - d * Q A m - c) : ℚ) :=
    localMultiple_of_dvd hcong
  push_cast at hd
  exact hd

end FloorRigidity
