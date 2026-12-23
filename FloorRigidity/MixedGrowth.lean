module

public import FloorRigidity.MixedExpansion

/-! The archimedean size assertion in Corollary 3.1, with the varying
degree in X computed after the change of variables Tⱼ = Zⱼ + X^dⱼ. -/

@[expose] public section
noncomputable section
namespace FloorRigidity.Mixed

open Filter Topology Height Finset Real Adelic Filtration
open FixedBridge (Exponents supportBox bound tendsto_mul_div)
open scoped Classical

variable {r D : ℕ} {F : Ultrafilter ℕ} {Q : ℕ → MvPolynomial (Option (Fin r)) ℚ}
  {d : Fin r → ℕ} (A : Base)

private theorem log_av_X (m : ℕ) :
    log (av none (A.X m)) = -(m : ℝ) * A.slope none := by
  rw [A.slope_none, neg_mul_neg, av_none, abs_of_pos (by exact_mod_cast A.X_pos m :
    (0 : ℝ) < A.X m)]
  simp only [Base.X, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, log_pow]

private theorem lower_on_filter (hd : Function.Injective d) (hpos : ∀ j, 0 < d j)
    (hF : F.toFilter ≤ atTop) (hdeg : ∀ m, (Q m).totalDegree ≤ D)
    (hh : ∀ ν, Tendsto (fun m ↦ logHeight₁ ((Q m).coeff ν) / (m : ℝ)) atTop (𝓝 0))
    (hne : ∀ᶠ m in F.toFilter, MvPolynomial.eval (errors A d m) (Q m) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in F.toFilter, ((Q m).degreeOf none : ℝ) * log (av none (A.X m)) - ε * m ≤
      log (av none (MvPolynomial.eval (errors A d m) (Q m))) := by
  obtain ⟨B, hB⟩ := exists_extracted (Adelic.columns F (input D Q))
  let g := fun i : B ↦ input D Q i.val
  have hg (i : B) : Tendsto (fun m ↦ logHeight₁ (g i m) / (m : ℝ)) F.toFilter (𝓝 0) :=
    (hh i.val.val).mono_left hF
  have hi : LinearIndependent ℚ (Adelic.columns F g) := hB.indep
  have hq : ∀ᶠ m in F.toFilter, Q m ≠ 0 :=
    hne.mono fun m hm he ↦ hm (by rw [he, map_zero])
  obtain ⟨c, i, hci, he⟩ := expansion A d hq hdeg hB
  have hlo := A.localBox_lower (n := scaleIndex d D) (k := floorIndex d)
    (ρ := fun i ↦ ((i : ℕ) : ℝ)) (r := fun j ↦ (d j : ℝ)) hF hg hi
    (fun i ↦ tendsto_mul_div hF i.val) (fun _ _ h ↦ Fin.ext (Nat.cast_injective h))
    (fun j ↦ tendsto_mul_div hF (d j)) (fun _ _ h ↦ hd (Nat.cast_injective h))
    (fun j ↦ Nat.cast_pos.mpr (hpos j)) D none hci hε
  filter_upwards [hlo, he, hne] with m hm he' hn
  have hw : weight D (fun u : B × Fin (bound d D + 1) ↦ ((u.2 : ℕ) : ℝ))
      (fun j ↦ (d j : ℝ)) i = (bound d D : ℝ) - (Q m).degreeOf none :=
    eq_sub_of_add_eq he'.1
  have hX := inv_ne_zero (pow_ne_zero (bound d D) (A.X_pos m).ne')
  rw [hw, ← he'.2, map_mul, log_mul ((av _).ne_zero hX) ((av _).ne_zero hn),
    map_inv₀, log_inv, map_pow, log_pow, log_av_X] at hm
  rw [log_av_X]
  linarith only [hm]

/-- Lower bound using one leading term on each ultrafilter. -/
theorem lower (hd : Function.Injective d) (hpos : ∀ j, 0 < d j)
    (hdeg : ∀ m, (Q m).totalDegree ≤ D)
    (hh : ∀ ν, Tendsto (fun m ↦ logHeight₁ ((Q m).coeff ν) / (m : ℝ)) atTop (𝓝 0))
    (hne : ∀ᶠ m in atTop, MvPolynomial.eval (errors A d m) (Q m) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ((Q m).degreeOf none : ℝ) * log (av none (A.X m)) - ε * m ≤
      log (av none (MvPolynomial.eval (errors A d m) (Q m))) := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro F hF
  exact lower_on_filter A hd hpos hF hdeg hh (hne.filter_mono hF) hε

private theorem growth_in_errors (hd : Function.Injective d) (hpos : ∀ j, 0 < d j)
    (hdeg : ∀ m, (Q m).totalDegree ≤ D)
    (hh : ∀ ν, Tendsto (fun m ↦ logHeight₁ ((Q m).coeff ν) / (m : ℝ)) atTop (𝓝 0))
    (hne : ∀ᶠ m in atTop, MvPolynomial.eval (errors A d m) (Q m) ≠ 0) :
    Tendsto (fun m ↦ (log (av none (MvPolynomial.eval (errors A d m) (Q m))) -
      ((Q m).degreeOf none : ℝ) * log (av none (A.X m))) / m) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [lower A hd hpos hdeg hh hne (half_pos hε),
    upper A d hdeg hh hne (half_pos hε), eventually_gt_atTop 0] with m hlo hup hm
  rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast, div_lt_iff₀ (Nat.cast_pos.mpr hm), abs_lt]
  have hpos' := mul_pos hε (Nat.cast_pos.mpr hm)
  constructor <;> linarith only [hlo, hup, hpos']

/-- Corollary 3.1. For moving rational polynomials of bounded degree and
sublinear coefficient heights the logarithmic error, divided by m, tends
to zero. The X-degree is taken in the polynomial after substitution. -/
theorem log_growth (hd : Function.Injective d) (hpos : ∀ j, 0 < d j)
    {P : ℕ → MvPolynomial (Option (Fin r)) ℚ}
    (hne : ∀ m, P m ≠ 0) (hdeg : ∀ m, (P m).totalDegree ≤ D)
    (hh : ∀ ν, Tendsto (fun m ↦ logHeight₁ ((P m).coeff ν) / (m : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m ↦
      (log |(MvPolynomial.eval (point (A.X m) (fun j ↦ (⌊A.X m ^ d j⌋ : ℚ))) (P m) : ℝ)| -
        (xDegree d (P m) : ℝ) * log (A.X m : ℝ)) / m) atTop (𝓝 0) := by
  have hv : ∀ᶠ m in atTop, MvPolynomial.eval (errors A d m) (shift d (P m)) ≠ 0 := by
    simp only [eval_shift]
    exact ScaleBoxes.fixedNonvanishing (Base.scaleBoxes A) d hd hpos D P hne hdeg hh
  have h := growth_in_errors A hd hpos (fun m ↦ shift_totalDegree d (hdeg m))
    (shift_small d hdeg hh) hv
  refine h.congr fun m ↦ ?_
  rw [eval_shift, av_none, av_none, abs_of_pos (by exact_mod_cast A.X_pos m :
    (0 : ℝ) < A.X m)]
  rfl

end FloorRigidity.Mixed
