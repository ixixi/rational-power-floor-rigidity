module

public import FloorRigidity.IndependentShift

/-! Uniform height and integrality estimates for the two blocks of columns.
Only the height constants for the fixed tuple are used to choose the extra
power of X, before the size of the window is fixed. -/

@[expose] public section
noncomputable section

namespace FloorRigidity.Independent
open Filter Topology Finset MvPolynomial FloorRigidity.Relation Adelic Real Height
open scoped Classical

variable {J s M N q : ℕ} [Weights J] {A : Base} {v : ℕ → Fin s → ℤ} {G : Fin s → Form J}
  {F : Ultrafilter ℕ} {ε : ℝ} {x y : ℕ → ℚ}

def Growth (F : Ultrafilter ℕ) (x : ℕ → ℚ) : Prop :=
  ∃ H : ℝ, 0 < H ∧ ∀ᶠ m in F.toFilter, logHeight₁ (x m) ≤ H * m

theorem Growth.mul (hx : Growth F x) (hy : Growth F y) :
    Growth F (fun m => x m * y m) := by
  obtain ⟨H, hH, hh⟩ := hx
  obtain ⟨K, hK, hk⟩ := hy
  refine ⟨H + K, add_pos hH hK, ?_⟩
  filter_upwards [hh, hk] with m hm hn
  rw [add_mul]
  exact (logHeight₁_mul_le _ _).trans (add_le_add hm hn)

private theorem const_bound (hF : F.toFilter ≤ atTop) (a : ℝ) :
    ∀ᶠ m : ℕ in F.toFilter, a ≤ (|a| + 1) * m := by
  filter_upwards [(eventually_ge_atTop 1).filter_mono hF] with m hm
  exact (le_abs_self a).trans ((le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hm)))

theorem Growth.const (hF : F.toFilter ≤ atTop) (z : ℚ) : Growth F (fun _ => z) :=
  ⟨|logHeight₁ z| + 1, by positivity, const_bound hF _⟩

theorem Growth.add (hF : F.toFilter ≤ atTop) (hx : Growth F x) (hy : Growth F y) :
    Growth F (fun m => x m + y m) := by
  obtain ⟨H, hH, hh⟩ := hx
  obtain ⟨K, hK, hk⟩ := hy
  let a := Height.totalWeight ℚ * log 2
  refine ⟨|a| + 1 + H + K, by positivity, ?_⟩
  filter_upwards [hh, hk, const_bound hF a] with m hm hn ha
  rw [add_mul, add_mul]
  exact (logHeight₁_add_le _ _).trans (add_le_add (add_le_add ha hm) hn)

theorem Growth.sum {ι : Type*} (hF : F.toFilter ≤ atTop) (s : Finset ι)
    {z : ι → ℕ → ℚ} (hz : ∀ i, Growth F (z i)) : Growth F (fun m => ∑ i ∈ s, z i m) := by
  induction s using Finset.induction_on with
  | empty => simpa using Growth.const hF 0
  | @insert i s hi ih => simpa only [sum_insert hi] using (hz i).add hF ih

theorem Growth.div (hx : Growth F x) (hy : Growth F y) : Growth F (fun m => x m / y m) := by
  have h : Growth F (fun m => (y m)⁻¹) := by simpa [Growth, logHeight₁_inv] using hy
  simpa only [div_eq_mul_inv] using hx.mul h

theorem Growth.from_controlled {S : Finset Nat.Primes} (h : Controlled F S x) :
    Growth F x := by
  obtain ⟨H, _, hH, hh, _⟩ := h
  exact ⟨H, hH, hh⟩

theorem Growth.floor (A : Base) (hF : F.toFilter ≤ atTop) (k : ℕ) :
    Growth F (fun m => (A.P (m * k) : ℚ)) := by
  apply Growth.from_controlled (Controlled.floorX A hF (r := (k : ℝ)) ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(eventually_gt_atTop 0).filter_mono hF] with m hm
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm.ne')]

theorem Growth.P (A : Base) (hF : F.toFilter ≤ atTop) :
    Growth F (fun m => (A.P m : ℚ)) := by simpa using Growth.floor A hF 1

theorem Growth.eval (A : Base) (hF : F.toFilter ≤ atTop) (p : Form J) :
    Growth F (fun m => evalZ (original J (A.X m)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [evalZ, eval₂Hom_C]
    exact Growth.const hF _
  | add p r hp hr =>
    simp only [map_add]
    exact hp.add hF hr
  | mul_X p i hp =>
    simp only [map_mul, evalZ_X]
    apply hp.mul
    cases i with
    | none =>
      have h := Controlled.invX A hF (n := fun m => m) (r := 1) (by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(eventually_gt_atTop 0).filter_mono hF] with m hm
        exact (div_self (Nat.cast_ne_zero.mpr hm.ne')).symm)
      simpa only [Growth, logHeight₁_inv, original, point] using Growth.from_controlled h
    | some j =>
      simpa only [original, point, floors, Base.P, Base.X, pow_mul] using
        Growth.floor A hF (floorWeights J j)

theorem logX (A : Base) (m : ℕ) :
    log (A.X m : ℝ) = log ((A.a : ℝ) / A.b) * m := by
  simp [Base.X, log_pow, mul_comm]

theorem Growth.coefficient (hε : 0 < ε)
    (hs : ∀ᶠ m in F.toFilter, Small A ε m (v m))
    (hn : ∀ᶠ m in F.toFilter, ∀ i, v m i ≠ 0) (i : Fin s) :
    Growth F (fun m => (v m i : ℚ)) := by
  refine ⟨_, A.rate_pos, ?_⟩
  filter_upwards [hs, hn] with m hm hz
  have hab (i) : (1 : ℤ) ≤ |v m i| := abs_pos.mpr (hz i)
  have hp (i) : (1 : ℝ) ≤ |(v m i : ℝ)| := by exact_mod_cast hab i
  have hl := (single_le_sum (s := univ) (f := fun j => log |(v m j : ℝ)|)
    (fun j _ => log_nonneg (hp j)) (mem_univ i)).trans (hm.log_cost hz)
  have h : 1 ≤ (v m i).natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (hz i))
  rw [Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast, max_eq_left h]
  have hpabs : ((v m i).natAbs : ℝ) = |(v m i : ℝ)| := by simp
  rw [hpabs]
  rw [logX] at hl
  exact hl.trans (mul_le_of_le_one_left (mul_nonneg A.rate_pos.le (Nat.cast_nonneg _))
    (sub_le_self _ (le_min zero_le_one hε.le)))

theorem Growth.blockOriginal (hF : F.toFilter ≤ atTop) (G : Fin s → Form J)
    (hv : ∀ i, Growth F (fun m => (v m i : ℚ))) :
    Growth F (block A v G (fun m => original J (A.X m))) := by
  have hw := Growth.sum hF univ (fun i => (hv i).mul (Growth.eval A hF (G i)))
  exact hw.div (Growth.P A hF)

theorem Growth.blockRounded (hF : F.toFilter ≤ atTop) (G : Fin s → Form J)
    (hv : ∀ i, Growth F (fun m => (v m i : ℚ))) :
    Growth F (block A v G (fun m => rounded J (A.X m))) := by
  have h := Growth.blockOriginal (A := A) hF (fun i => reduce J (G i)) hv
  unfold block at h ⊢
  simpa only [weighted, eval_reduce] using h

theorem Growth.raw (A : Base) (hF : F.toFilter ≤ atTop) (G : Fin s → Form J)
    (hv : ∀ i, Growth F (fun m => (v m i : ℚ))) (q : ℕ) (i : Idx J s M N) :
    Growth F (Independent.raw A v G q i) := by
  rcases i with ⟨j,a⟩ | b
  · exact (hv j).mul (Growth.eval A hF (mono a.val))
  · exact (Growth.blockOriginal (A := A) hF G hv).mul (Growth.eval A hF (extra b.val q))

theorem Growth.uniform {ι : Type*} [Fintype ι] {z : ι → ℕ → ℚ} (hz : ∀ i, Growth F (z i)) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ m in F.toFilter, ∀ i, logHeight₁ (z i m) ≤ H * m := by
  unfold Growth at hz
  choose H hH hh using hz
  refine ⟨(∑ i, H i) + 1, add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => (hH i).le)
    zero_lt_one, ?_⟩
  filter_upwards [eventually_all.mpr hh] with m hm i
  have hle : H i ≤ (∑ j, H j) + 1 :=
    (single_le_sum (fun j _ => (hH j).le) (mem_univ i)).trans (le_add_of_nonneg_right
      zero_le_one)
  exact (hm i).trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))

theorem raw_integral (h : ∀ᶠ m in F.toFilter,
    LocalMultiple A.b (A.P m) (weighted G (v m) (original J (A.X m)))) (M N q : ℕ) :
    ∀ᶠ m in F.toFilter, ∀ i : Idx J s M N, SIntegral A.primes (raw A v G q i m) := by
  filter_upwards [h] with m hm
  have hpoly (p : Form J) := away_integral A.b_pos.ne' A.right_primes (original_mem (A.X_mem m) p)
  rintro (⟨j,a⟩ | b)
  · exact (int_integral _ _).mul (hpoly (mono a.val))
  · have hdiv : SIntegral A.primes (block A v G (fun m => original J (A.X m)) m) := by
      obtain ⟨r, hr, he⟩ := hm
      rw [block, he, mul_div_cancel_left₀ _ (by exact_mod_cast (A.P_pos m).ne' :
        (A.P m : ℚ) ≠ 0)]
      exact away_integral A.b_pos.ne' A.right_primes hr
    exact hdiv.mul (hpoly (extra b.val q))

end FloorRigidity.Independent
