module

public import FloorRigidity.MixedShift

/-! Upper bound in the mixed archimedean estimate. -/

@[expose] public section
noncomputable section
namespace FloorRigidity.Mixed

open Filter Height Finset Topology Real Adelic
open FixedBridge (Exponents supportBox support_subset)
open scoped Classical

variable {r D : ℕ}

def errorMonomial (A : Base) (d : Fin r → ℕ) (ν : Exponents r) (m : ℕ) : ℚ :=
  ∏ i, errors A d m i ^ ν i

theorem eval_error_sum (A : Base) (d : Fin r → ℕ) (m : ℕ)
    {Q : MvPolynomial (Option (Fin r)) ℚ} (h : Q.totalDegree ≤ D) :
    MvPolynomial.eval (errors A d m) Q =
      ∑ ν : supportBox r D, Q.coeff ν.val * errorMonomial A d ν.val m := by
  rw [MvPolynomial.eval_eq', sum_coe_sort (supportBox r D)
    (fun ν ↦ Q.coeff ν * errorMonomial A d ν m)]
  refine sum_subset (support_subset h) fun ν _ hν ↦ ?_
  rw [MvPolynomial.notMem_support_iff.mp hν, zero_mul]

private theorem error_bound (A : Base) (d : Fin r → ℕ) (m : ℕ) (j : Fin r) :
    av none (errors A d m (some j)) ≤ 1 := by
  let x := A.X m ^ d j
  have h₁ : ((⌊x⌋ : ℤ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast Int.floor_le x
  have h₂ : (x : ℝ) < ((⌊x⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one x
  change av none ((⌊x⌋ : ℚ) - x) ≤ 1
  rw [av_none, Rat.cast_sub, Rat.cast_intCast, abs_le]
  constructor <;> linarith

private theorem errorMonomial_le (A : Base) (d : Fin r → ℕ) (m : ℕ) (ν : Exponents r) :
    av none (errorMonomial A d ν m) ≤ av none (A.X m) ^ ν none := by
  rw [errorMonomial, Fintype.prod_option, map_mul, map_pow, map_prod]
  apply mul_le_of_le_one_right (pow_nonneg ((av _).nonneg _) _)
  have hprod : (∏ j, av none (errors A d m (some j) ^ ν (some j))) ≤
      ∏ _j : Fin r, (1 : ℝ) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (av _).nonneg _) fun j _ ↦ ?_
    rw [map_pow]
    exact pow_le_one₀ ((av _).nonneg _) (error_bound A d m j)
  simpa only [prod_const_one] using hprod

private theorem one_le_av_X (A : Base) (m : ℕ) : 1 ≤ av none (A.X m) := by
  rw [av_none, abs_of_pos (by exact_mod_cast A.X_pos m : (0 : ℝ) < A.X m)]
  have h : (1 : ℚ) ≤ A.X m := Int.floor_pos.mp (A.P_pos m)
  exact_mod_cast h

private theorem term_upper (A : Base) (d : Fin r → ℕ) (m : ℕ)
    (Q : MvPolynomial (Option (Fin r)) ℚ) (ν : Exponents r) {t : ℝ}
    (hh : logHeight₁ (Q.coeff ν) ≤ t) :
    av none (Q.coeff ν * errorMonomial A d ν m) ≤
      exp t * av none (A.X m) ^ Q.degreeOf none := by
  by_cases h : Q.coeff ν = 0
  · rw [h, zero_mul, map_zero]
    exact mul_nonneg (exp_pos _).le (pow_nonneg ((av _).nonneg _) _)
  rw [map_mul]
  refine mul_le_mul (le_exp_of_log_le ((log_av_le none h).trans hh)) ?_
    ((av _).nonneg _) (exp_pos _).le
  exact (errorMonomial_le A d m ν).trans (pow_le_pow_right₀ (one_le_av_X A m)
    (MvPolynomial.le_degreeOf_of_mem_support none (MvPolynomial.mem_support_iff.mpr h)))

theorem upper (A : Base) (d : Fin r → ℕ) {Q : ℕ → MvPolynomial (Option (Fin r)) ℚ}
    (hdeg : ∀ m, (Q m).totalDegree ≤ D)
    (hh : ∀ ν, Tendsto (fun m ↦ logHeight₁ ((Q m).coeff ν) / (m : ℝ)) atTop (𝓝 0))
    (hne : ∀ᶠ m in atTop, MvPolynomial.eval (errors A d m) (Q m) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, log (av none (MvPolynomial.eval (errors A d m) (Q m))) ≤
      ((Q m).degreeOf none : ℝ) * log (av none (A.X m)) + ε * m := by
  let L := Fintype.card (supportBox r D)
  have hL : (0 : ℝ) < L := by
    have : Nonempty (supportBox r D) := ⟨⟨0, by simp⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hc := (tendsto_const_div_atTop_nhds_zero_nat (log L)).eventually_lt_const (half_pos hε)
  have hs : ∀ᶠ m in atTop, ∀ ν : supportBox r D,
      logHeight₁ ((Q m).coeff ν.val) / (m : ℝ) < ε / 2 :=
    eventually_all.mpr fun ν ↦ (hh ν.val).eventually_lt_const (half_pos hε)
  filter_upwards [eventually_gt_atTop 0, hne, hc, hs] with m hm hq hcard hcoeff
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbound : av none (MvPolynomial.eval (errors A d m) (Q m)) ≤
      (L : ℝ) * (exp (ε / 2 * m) * av none (A.X m) ^ (Q m).degreeOf none) := by
    rw [eval_error_sum A d m (hdeg m)]
    have ht : ∀ ν : supportBox r D, av none ((Q m).coeff ν.val * errorMonomial A d ν.val m) ≤
        exp (ε / 2 * m) * av none (A.X m) ^ (Q m).degreeOf none :=
      fun ν ↦ term_upper A d m _ _ ((div_lt_iff₀ hm').mp (hcoeff ν)).le
    refine le_trans (b := ∑ ν : supportBox r D, av none
      ((Q m).coeff ν.val * errorMonomial A d ν.val m)) ?_ ?_
    · simp only [av_none, Rat.cast_sum]
      exact abs_sum_le_sum_abs _ _
    · simpa only [sum_const, card_univ, nsmul_eq_mul, L] using
        sum_le_sum (s := univ) (fun ν _ ↦ ht ν)
  have hx := zero_lt_one.trans_le (one_le_av_X A m)
  refine (log_le_log ((av _).pos hq) hbound).trans ?_
  rw [log_mul hL.ne' (by positivity), log_mul (exp_pos _).ne' (by positivity), log_exp, log_pow]
  linarith only [(div_lt_iff₀ hm').mp hcard]

end FloorRigidity.Mixed
