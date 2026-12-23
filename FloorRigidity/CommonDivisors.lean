module

public import FloorRigidity.GcdEvaluation
public import FloorRigidity.GcdFrame
public import FloorRigidity.GcdLift
public import FloorRigidity.GcdTransform
public import FloorRigidity.GeneralEvaluation

/-! The common-divisor theorem for two moving polynomials. -/

@[expose] public section
noncomputable section
namespace FloorRigidity
open Filter Topology Height Real Finset Adelic MvPolynomial
open scoped Classical
attribute [local instance] Base.germAlgebra
attribute [-instance] AddMonoidAlgebra.algebra

namespace Gcd
variable {σ τ : Type} {F : Ultrafilter ℕ}

theorem pow_mem (A : Base) (hF : F.toFilter ≤ atTop)
    {n : τ → ℕ → ℕ} {ρ : τ → ℝ}
    (hn : ∀ i, Tendsto (fun m ↦ (n i m : ℝ) / m) F.toFilter (𝓝 (ρ i)))
    (i : τ) (z : ℤ) :
    columns F (GcdColumns.U A n) i ^ z ∈ bounded A.primes hF := by
  have hu : columns F (GcdColumns.U A n) i ∈ bounded A.primes hF :=
    (mem_bounded hF).mpr (Controlled.invX A hF (hn i))
  have hv : (columns F (GcdColumns.U A n) i)⁻¹ ∈ bounded A.primes hF := by
    have e : (columns F (GcdColumns.U A n) i)⁻¹ =
        ((fun m ↦ A.X (n i m) : ℕ → ℚ) : K F) := by
      change ((fun m ↦ (A.X (n i m))⁻¹ : ℕ → ℚ) : K F)⁻¹ = _
      exact inv_inv ((fun m ↦ A.X (n i m) : ℕ → ℚ) : K F)
    rw [e, mem_bounded]
    let H := logHeight₁ ((A.a : ℚ) / A.b)
    refine Controlled.of_integral (H := |ρ i * H| + 1) (by positivity) ?_
      (Eventually.of_forall fun m ↦ away_integral A.b_pos.ne' A.right_primes (A.X_mem _))
    have ht := (hn i).mul_const H
    filter_upwards [ht.eventually_lt_const (show ρ i * H < |ρ i * H| + 1 by
      linarith [le_abs_self (ρ i * H)]), hF (eventually_gt_atTop 0)] with m hm hp
    rw [Base.X, logHeight₁_pow]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (Nat.cast_pos.mpr hp)] at hm
    exact hm.le
  cases z with
  | ofNat z => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact Subalgebra.pow_mem _ hu _
  | negSucc z =>
    rw [zpow_negSucc, ← inv_pow]
    exact Subalgebra.pow_mem _ hv _

variable [Fintype σ] [Nonempty σ] {k : σ → ℕ → ℕ} {r : σ → ℝ}
  {D : ℕ} {p q : ℕ → MvPolynomial σ ℚ} (A : Base)

/-- Passing the two polynomials to the field of germs and then changing
coordinates preserves coprimality and divisibility outside the primes of ab. -/
theorem outside_moving (hF : F.toFilter ≤ atTop)
    (hk : ∀ j, Tendsto (fun m ↦ (k j m : ℝ) / m) atTop (𝓝 (r j)))
    (hinj : Function.Injective r) (hr : ∀ j, 0 < r j)
    (hp : ∀ m, p m ≠ 0) (hq : ∀ m, q m ≠ 0)
    (hpd : ∀ m, (p m).totalDegree ≤ D) (hqd : ∀ m, (q m).totalDegree ≤ D)
    (hph : ∀ a, Tendsto (fun m ↦ logHeight₁ ((p m).coeff a) / (m : ℝ)) atTop (𝓝 0))
    (hqh : ∀ a, Tendsto (fun m ↦ logHeight₁ ((q m).coeff a) / (m : ℝ)) atTop (𝓝 0))
    (hpq : ∀ m, IsRelPrime (p m) (q m))
    {a b : ℕ → ℤ} (ha : ∀ m, General.value A k p m = a m)
    (hb : ∀ m, General.value A k q m = b m)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m in F.toFilter, log (outsidePart A.primes ((a m).gcd (b m))) ≤ ε * m := by
  obtain ⟨f, g, hf, hg, hfg, _, _, hfl, hgl, hval⟩ :=
    GcdLift.exists_pair hF hp hq hpd hqd hph hqh hpq
  obtain ⟨l, hl, n, ρ, w, c, hρ, _, hn, hc, hcl, hdec⟩ :=
    GcdFrame.exists_frame A hF hk hr
  have hcard : 2 ≤ Nat.card (Fin l ⊕ σ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    have hs := Fintype.card_pos (α := σ)
    omega
  let y := fun i m ↦ (A.P (k i m) : ℚ)
  obtain ⟨h₁, h₂⟩ := hval y
  have hmul (p : MvPolynomial σ (K F)) (u : ℕ → ℤ)
      (h : eval (columns F y) p = intGerm F u) :
      ∃ v ∈ bounded A.primes hF,
        eval (columns F (GcdColumns.point A n k)) (GcdTransform.transform w c p) =
          v * intGerm F u := by
    let U := columns F (GcdColumns.U A n)
    let V := columns F (GcdColumns.V A k)
    have hpoint : columns F (GcdColumns.point A n k) = Sum.elim U V := by
      funext i
      cases i <;> rfl
    refine ⟨∏ j, U j ^ GcdTransform.offset w p j,
      Subalgebra.prod_mem _ (fun j _ ↦ pow_mem A hF hn j _), ?_⟩
    rw [hpoint, GcdTransform.eval_transform w c p (GcdFrame.U_ne_zero A F n) V]
    exact congrArg (_ * ·) ((congrArg (fun z ↦ eval z p) (funext hdec)).trans h)
  refine outside_polynomials A hF hn hρ (fun j ↦ (hk j).mono_left hF) hinj hr hcard
    (GcdTransform.isRelPrime_transform w hc hf hfg) (GcdTransform.transform_ne_zero w hc hg)
    (GcdTransform.coeff_transform_mem (Coefficient.algebra F hF) w hcl hfl)
    (GcdTransform.coeff_transform_mem (Coefficient.algebra F hF) w hcl hgl)
    (hmul f a ?_) (hmul g b ?_) ε he
  · exact h₁.trans (Germ.coe_eq.mpr (Eventually.of_forall ha))
  · exact h₂.trans (Germ.coe_eq.mpr (Eventually.of_forall hb))

end Gcd

namespace General

variable {σ : Type} [Fintype σ] [DecidableEq σ] {k : σ → ℕ → ℕ} {r : σ → ℝ}
  {D : ℕ} {P Q : ℕ → MvPolynomial σ ℤ}

omit [Fintype σ] [DecidableEq σ] in
private theorem casts (A : Base) (k : σ → ℕ → ℕ) (hne : ∀ m, P m ≠ 0)
    (hd : ∀ m, (P m).totalDegree ≤ D)
    (hh : ∀ ν, Tendsto (fun m ↦ logHeight₁ (((P m).coeff ν : ℤ) : ℚ) / (m : ℝ)) atTop (𝓝 0)) :
    (∀ m, rationalize P m ≠ 0) ∧ (∀ m, (rationalize P m).totalDegree ≤ D) ∧
    (∀ ν, Tendsto (fun m ↦ logHeight₁ ((rationalize P m).coeff ν) / (m : ℝ)) atTop (𝓝 0)) ∧
    ∀ m, value A k (rationalize P) m = (eval (fun j ↦ A.P (k j m)) (P m) : ℤ) := by
  have hcast : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun ν ↦ ?_, fun m ↦ ?_⟩
  · rw [rationalize, ← map_zero (MvPolynomial.map (Int.castRingHom ℚ))]
    exact (MvPolynomial.map_injective _ hcast).ne (hne m)
  · rw [rationalize, totalDegree_eq, support_map_of_injective _ hcast]
    simpa only [totalDegree_eq] using hd m
  · simp only [rationalize, MvPolynomial.coeff_map]
    exact hh ν
  · rw [value, rationalize, MvPolynomial.eval_map]
    exact (MvPolynomial.eval₂_comp (Int.castRingHom ℚ) (fun j ↦ A.P (k j m)) (P m)).symm

/-- Theorem 3.2. A pair of moving integer polynomials, relatively prime
over the rationals at each index, has subexponential gcd on the floors. -/
theorem gcd_tendsto [Nonempty σ] (A : Base)
    (hk : ∀ j, Tendsto (fun m ↦ (k j m : ℝ) / m) atTop (𝓝 (r j)))
    (hinj : Function.Injective r) (hr : ∀ j, 0 < r j)
    (hp : ∀ m, P m ≠ 0) (hq : ∀ m, Q m ≠ 0)
    (hpd : ∀ m, (P m).totalDegree ≤ D) (hqd : ∀ m, (Q m).totalDegree ≤ D)
    (hph : ∀ ν, Tendsto (fun m ↦ logHeight₁ (((P m).coeff ν : ℤ) : ℚ) / (m : ℝ)) atTop (𝓝 0))
    (hqh : ∀ ν, Tendsto (fun m ↦ logHeight₁ (((Q m).coeff ν : ℤ) : ℚ) / (m : ℝ)) atTop (𝓝 0))
    (hpq : ∀ m, IsRelPrime (rationalize P m) (rationalize Q m)) :
    Tendsto (fun m ↦ log (Int.gcd (eval (fun i ↦ A.P (k i m)) (P m))
      (eval (fun i ↦ A.P (k i m)) (Q m)) : ℝ) / m) atTop (𝓝 0) := by
  obtain ⟨hp', hpd', hph', ha⟩ := casts A k hp hpd hph
  obtain ⟨hq', hqd', hqh', hb⟩ := casts A k hq hqd hqh
  have hnz : ∀ᶠ m in atTop, value A k (rationalize P) m ≠ 0 :=
    eventual_nonvanishing A hk hinj hr hp' hpd' hph'
  apply (Filter.tendsto_iff_ultrafilter _ _ _).mpr
  intro F hF
  refine tendsto_log_gcd_of_outside (S := A.primes) hF ?_ ?_
    (Gcd.outside_moving A hF hk hinj hr hp' hq' hpd' hqd' hph' hqh' hpq ha hb)
  · filter_upwards [hnz.filter_mono hF] with m hm
    rwa [ha, Ne, Int.cast_eq_zero] at hm
  · intro p _ δ hδ
    filter_upwards [(finite_lower A hk hinj hr hp' hpd' hph' p hδ).filter_mono hF] with m hm
    rwa [ha] at hm

end General
end FloorRigidity
