module

public import FloorRigidity.GcdEstimate
public import FloorRigidity.Controlled

/-! Dividing by the part of an integer gcd supported outside S, and
recovering the full gcd by bounding the omitted finite places. -/

@[expose] public section
noncomputable section

namespace FloorRigidity.Adelic
open Filter Topology Finset Real Height
open scoped Classical

variable {S : Finset Nat.Primes} {n : ℕ}

theorem SIntegral.add {x y : ℚ} (hx : SIntegral S x) (hy : SIntegral S y) :
    SIntegral S (x + y) := by
  intro p hp
  refine le_trans ?_ (max_le (hx p hp) (hy p hp))
  simp only [av_some]
  exact_mod_cast (padicNorm.nonarchimedean (p := p.val) (q := x) (r := y))

theorem SIntegral.sum {ι : Type*} (s : Finset ι) {f : ι → ℚ}
    (hf : ∀ i ∈ s, SIntegral S (f i)) : SIntegral S (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact fun _ _ => by simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem logPart_nat (S : Finset Nat.Primes) (n : ℕ) :
    logPart S n = log n + ∑ p ∈ S, log (av (some p) n) := by
  rw [logPart, places, sum_insert (by simp), sum_image (fun _ _ _ _ h => Option.some.inj h),
    av_none, Rat.cast_natCast, Nat.abs_cast]

theorem logPart_prime {p : Nat.Primes} (hp : p ∈ S) : logPart S (p.val : ℚ) = 0 := by
  have h : ∑ q ∈ S, log (av (some q) (p.val : ℚ)) = -log (p.val : ℝ) := by
    rw [sum_eq_single_of_mem p hp]
    · rw [av_some, padicNorm.padicNorm_p_of_prime, Rat.cast_inv, Rat.cast_natCast, log_inv]
    · intro q _ hne
      rw [av_some, (padicNorm.nat_eq_one_iff _).mpr
        (fun hd => hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp hd))),
        Rat.cast_one, log_one]
  rw [logPart_nat, h, add_neg_cancel]

theorem exists_outside (S : Finset Nat.Primes) (n : ℕ) :
    ∃ g : ℕ, 0 < g ∧ g ∣ n ∧ (∀ p ∈ S, ¬ p.val ∣ g) ∧ log g = logPart S n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · refine ⟨1, Nat.one_pos, one_dvd _, fun p _ => p.property.not_dvd_one, ?_⟩
      simp [hn, logPart]
    have hn' := Nat.pos_of_ne_zero hn
    by_cases hu : ∀ p ∈ S, ¬ p.val ∣ n
    · refine ⟨n, hn', dvd_refl _, hu, ?_⟩
      rw [logPart_nat, sum_eq_zero, add_zero]
      intro p hp
      rw [av_some, (padicNorm.nat_eq_one_iff _).mpr (hu p hp), Rat.cast_one, log_one]
    push Not at hu
    obtain ⟨p,hp,hd⟩ := hu
    obtain ⟨g,hg,hgd,hgu,he⟩ := ih _ (Nat.div_lt_self hn' p.property.one_lt)
    refine ⟨g,hg,hgd.trans (Nat.div_dvd_of_dvd hd),hgu,he.trans ?_⟩
    have hdiv := Nat.div_pos (Nat.le_of_dvd hn' hd) p.property.pos
    have h := logPart_mul (S := S) (Nat.cast_ne_zero.mpr hdiv.ne')
      (Nat.cast_ne_zero.mpr p.property.ne_zero)
    rwa [← Nat.cast_mul, Nat.div_mul_cancel hd, logPart_prime hp, add_zero, eq_comm] at h

/-- The positive part supported away from S. Its value at zero is one. -/
def outsidePart (S : Finset Nat.Primes) (n : ℕ) : ℕ := (exists_outside S n).choose

theorem outsidePart_pos (S : Finset Nat.Primes) (n : ℕ) : 0 < outsidePart S n :=
  (exists_outside S n).choose_spec.1

theorem outsidePart_dvd (S : Finset Nat.Primes) (n : ℕ) : outsidePart S n ∣ n :=
  (exists_outside S n).choose_spec.2.1

theorem outsidePart_avoids (S : Finset Nat.Primes) (n : ℕ) :
    ∀ p ∈ S, ¬ p.val ∣ outsidePart S n := (exists_outside S n).choose_spec.2.2.1

theorem log_outsidePart (S : Finset Nat.Primes) (n : ℕ) :
    log (outsidePart S n) = logPart S n := (exists_outside S n).choose_spec.2.2.2

theorem div_outsidePart_integral {x : ℤ} (h : (n : ℤ) ∣ x) :
    SIntegral S ((x : ℚ) / outsidePart S n) := by
  obtain ⟨k, hk⟩ := (Int.natCast_dvd_natCast.mpr (outsidePart_dvd S n)).trans h
  rw [hk, Int.cast_mul, Int.cast_natCast,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (outsidePart_pos _ _).ne')]
  exact int_integral _ _

theorem SIntegral.div_gcd {a b : ℤ} {u v : ℚ} (hu : SIntegral S u) (hv : SIntegral S v) :
    SIntegral S ((u * a + v * b) / (outsidePart S (a.gcd b) : ℚ)) := by
  rw [add_div, mul_div_assoc, mul_div_assoc]
  exact (hu.mul (div_outsidePart_integral (Int.gcd_dvd_left a b))).add
    (hv.mul (div_outsidePart_integral (Int.gcd_dvd_right a b)))

/-- Only a lower bound at the omitted places for one of the two integers
is needed to pass from the prime-to-S estimate to the full gcd. -/
theorem log_gcd_le {a : ℤ} (ha : a ≠ 0) (b : ℤ) {E : ℝ}
    (hl : ∀ p ∈ S, -E ≤ log (av (some p) a)) :
    log (a.gcd b) ≤ log (outsidePart S (a.gcd b)) + S.card * E := by
  have ht (p : Nat.Primes) (hp : p ∈ S) : -E ≤ log (av (some p) (a.gcd b)) := by
    refine (hl p hp).trans (log_le_log ((av _).pos (Int.cast_ne_zero.mpr ha)) ?_)
    obtain ⟨d,hd⟩ := Int.gcd_dvd_left a b
    conv_lhs => rw [hd, Int.cast_mul, Int.cast_natCast, map_mul]
    exact mul_le_of_le_one_right ((av _).nonneg _) (int_integral ∅ _ p (by simp))
  have h := sum_le_sum ht
  rw [sum_const, nsmul_eq_mul] at h
  rw [log_outsidePart, logPart_nat]
  linarith only [h]

theorem tendsto_log_gcd_of_outside {a b : ℕ → ℤ} {F : Ultrafilter ℕ}
    (hF : F.toFilter ≤ atTop) (ha : ∀ᶠ m in F.toFilter, a m ≠ 0)
    (hl : ∀ p ∈ S, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ m in F.toFilter, -δ * m ≤ log (av (some p) (a m)))
    (ho : ∀ δ : ℝ, 0 < δ → ∀ᶠ m in F.toFilter,
      log (outsidePart S ((a m).gcd (b m))) ≤ δ * m) :
    Tendsto (fun m => log ((a m).gcd (b m)) / (m : ℝ)) F.toFilter (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / ((S.card : ℝ) + 1) / 2
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ * ((S.card : ℝ) + 1) = ε / 2 := by
    unfold δ
    field_simp
  filter_upwards [ha, ho δ hδ, (eventually_all_finset S).mpr (fun p hp => hl p hp δ hδ),
    (eventually_gt_atTop 0).filter_mono hF] with m hm hq hp hm0
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hg : 1 ≤ ((a m).gcd (b m) : ℝ) := by
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left (b m) hm : 1 ≤ (a m).gcd (b m))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (log_nonneg hg) hm'.le),
    div_lt_iff₀ hm']
  have ht := log_gcd_le (S := S) hm (b m) (E := δ * m)
    (fun p h => by rw [← neg_mul]; exact hp p h)
  apply lt_of_le_of_lt (ht.trans (add_le_add_left hq _))
  calc
    _ = δ * ((S.card : ℝ) + 1) * m := by ring
    _ < _ := by rw [he]; exact mul_lt_mul_of_pos_right (half_lt_self hε) hm'

/-- If the subspace columns are linear combinations of the two integer
values with controlled multipliers, one common small denominator makes
every quotient by their prime-to-S gcd integral outside S. -/
theorem clear_gcd {κ : Type*} [Fintype κ] {F : Ultrafilter ℕ} {a b : ℕ → ℤ}
    {u v z : κ → ℕ → ℚ} (hF : F.toFilter ≤ atTop)
    (hu : ∀ i, Controlled F S (u i)) (hv : ∀ i, Controlled F S (v i))
    (he : ∀ᶠ m in F.toFilter, ∀ i, z i m = u i m * a m + v i m * b m) :
    ∃ Q : ℕ → ℕ, (∀ᶠ m in F.toFilter, 0 < Q m) ∧
      Tendsto (fun m => log (Q m) / m) F.toFilter (𝓝 0) ∧
      (∀ᶠ m in F.toFilter, ∀ i,
        SIntegral S ((Q m : ℚ) * z i m / outsidePart S ((a m).gcd (b m)))) := by
  have hc (j : κ ⊕ κ) : Controlled F S (Sum.elim u v j) := by
    cases j with
    | inl i => exact hu i
    | inr i => exact hv i
  obtain ⟨_,Q,_,_,hQ,ho,hint⟩ := Controlled.uniform hF hc
  refine ⟨Q,hQ,ho,?_⟩
  filter_upwards [he,hint] with m hm hi i
  rw [hm, mul_add, ← mul_assoc, ← mul_assoc]
  exact (hi (.inl i)).div_gcd (hi (.inr i))

end FloorRigidity.Adelic
