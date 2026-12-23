module

public import DiophantineApproximation.SubspaceAffine
public import DiophantineApproximation.RationalPlaces

/-! The change-of-basis estimate, Lemma 2.1. The parameter filter is arbitrary
so that the result applies unchanged after restricting to a subsequence. -/

@[expose] public section

noncomputable section
namespace FloorRigidity.Adelic
open NumberField IsDedekindDomain Real Finset Module Filter Height Topology
open scoped Classical

/-- The archimedean place and the indicated finite places of the rationals. -/
def places (S : Finset Nat.Primes) : Finset (Option Nat.Primes) :=
  insert none (S.image some)

/-- Absolute values with the normalization `|p|ₚ = 1/p`. -/
def av : Option Nat.Primes → AbsoluteValue ℚ ℝ
  | none => Rat.infinitePlace.1
  | some p => Rat.AbsoluteValue.padic p.val

@[simp] theorem none_mem_places (S : Finset Nat.Primes) : none ∈ places S := by
  simp [places]

@[simp] theorem some_mem_places {S : Finset Nat.Primes} {p : Nat.Primes} :
    some p ∈ places S ↔ p ∈ S := by
  simp [places]

theorem av_none (x : ℚ) : av none x = |(x : ℝ)| := by
  rw [av, ← InfinitePlace.coe_apply, Rat.infinitePlace_apply, Rat.cast_abs]

theorem av_some (p : Nat.Primes) (x : ℚ) :
    av (some p) x = (padicNorm p.val x : ℝ) := rfl

/-- Integrality at the finite places outside `S`. -/
def SIntegral (S : Finset Nat.Primes) (x : ℚ) : Prop :=
  ∀ p : Nat.Primes, p ∉ S → av (some p) x ≤ 1

private abbrev PrimeIdeal := HeightOneSpectrum (𝓞 ℚ)

private def ideal (p : Nat.Primes) : PrimeIdeal := (Rat.finitePlace p).maximalIdeal

private theorem ideal_injective : Function.Injective ideal :=
  FinitePlace.maximalIdeal_injective.comp Rat.finitePlace_injective

private theorem finite_av (p : Nat.Primes) : (FinitePlace.mk (ideal p)).1 = av (some p) := by
  rw [ideal, FinitePlace.mk_maximalIdeal, Rat.finitePlace_val]
  rfl

theorem av_injective : Function.Injective av := by
  rintro (_ | p) (_ | q) h
  · rfl
  · exact (Rat.infinitePlace_val_ne_padic q h).elim
  · exact (Rat.infinitePlace_val_ne_padic p h.symm).elim
  · have he : Rat.finitePlace p = Rat.finitePlace q := by
      apply Subtype.ext
      rw [Rat.finitePlace_val, Rat.finitePlace_val]
      exact h
    exact congrArg some (Rat.finitePlace_injective he)

private theorem mem_integer {S : Finset Nat.Primes} {x : ℚ} (hx : SIntegral S x) :
    x ∈ (S.image ideal : Set PrimeIdeal).integer ℚ := by
  intro v hv
  apply (FinitePlace.mk_apply_le_one_iff v x).mp
  obtain ⟨p, hp, he⟩ := Rat.exists_prime_padic_eq (FinitePlace.mk v)
  let q : Nat.Primes := ⟨p,hp.out⟩
  have heq : FinitePlace.mk v = Rat.finitePlace q := by
    apply Subtype.ext
    rw [Rat.finitePlace_val]
    exact he
  have hvq : v = ideal q := by
    rw [ideal, ← heq, FinitePlace.maximalIdeal_mk]
  rw [hvq, FinitePlace.coe_apply, finite_av]
  exact hx q fun h => hv (mem_image.mpr ⟨q,h,hvq.symm⟩)

private theorem prod_places (S : Finset Nat.Primes) (f : AbsoluteValue ℚ ℝ → ℝ) :
    (∏ v ∈ places S, f (av v)) =
      (∏ v : InfinitePlace ℚ, f v.1 ^ v.mult) *
        ∏ v ∈ S.image ideal, f (FinitePlace.mk v).1 := by
  rw [places, prod_insert (by simp), prod_image (fun _ _ _ _ h => Option.some.inj h),
    Fintype.prod_unique, Subsingleton.elim (default : InfinitePlace ℚ) Rat.infinitePlace,
    InfinitePlace.IsReal.mult_eq_one Rat.isReal_infinitePlace, pow_one,
    prod_image ideal_injective.injOn]
  simp only [finite_av, av]

/-- The product formula with the factors outside the chosen places discarded. -/
theorem sum_log_nonneg {S : Finset Nat.Primes} {x : ℚ} (hint : SIntegral S x)
    (hx : x ≠ 0) : 0 ≤ ∑ v ∈ places S, log (av v x) := by
  rw [← Real.log_prod (fun v _ => (av v).ne_zero hx)]
  apply Real.log_nonneg
  rw [prod_places S (fun v => v x)]
  have h := mulHeight_le_prod_of_forall_mem_integer (S.image ideal) (x := fun _ : Unit => x)
    (fun e => hx (congrFun e ())) (fun _ => mem_integer hint)
  simpa only [mulHeight_eq_one_of_subsingleton, ciSup_const,
    FinitePlace.coe_apply, InfinitePlace.coe_apply] using h

variable {α ι : Type*} [Fintype ι]

/-- Every coordinate occurs in the multiplication table of the pairs `[xᵢ:1]`. -/
theorem logHeight_le_sum (x : ι → ℚ) : logHeight x ≤ ∑ i, logHeight₁ (x i) := by
  let t (i : ι) : Fin 2 → ℚ := ![x i, 1]
  have ht (i : ι) : t i ≠ 0 := by
    intro h
    simpa [t] using congrFun h 1
  let f (i j : ι) : Fin 2 := if j = i then 0 else 1
  have he : (fun I : ι → Fin 2 => ∏ j, t j (I j)) ∘ f = x := by
    funext i
    simp only [Function.comp_apply]
    rw [prod_eq_single_of_mem i (mem_univ _) (fun j _ hj => by simp [f, hj, t])]
    simp [f, t]
  have h := logHeight_comp_le f (fun I : ι → Fin 2 => ∏ j, t j (I j))
  rw [he, logHeight_fun_prod_eq (x := t) ht] at h
  simpa only [logHeight₁_eq_logHeight, t] using h

/-- Express the affine subspace theorem using just rational primes.
The extensions of the systems away from the selected places are immaterial. -/
private theorem cover [Nontrivial ι] (S : Finset Nat.Primes)
    (L : Option Nat.Primes → ι → Dual ℚ (ι → ℚ))
    (hL : ∀ v ∈ places S, LinearIndependent ℚ (L v)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : Finset (Submodule ℚ (ι → ℚ)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → ℚ, x ≠ 0 → (∀ i, SIntegral S (x i)) →
        (∏ v ∈ places S, ∏ i, av v (L v i x)) ≤ mulHeight x ^ (-δ) →
          ∃ W ∈ T, x ∈ W := by
  let K (v : AbsoluteValue ℚ ℝ) := L (Function.invFun av v)
  have he (v) : K (av v) = L v := congrArg L (Function.leftInverse_invFun av_injective v)
  have hi (v : InfinitePlace ℚ) : LinearIndependent ℚ (K v.1) := by
    rw [Subsingleton.elim v Rat.infinitePlace]
    change LinearIndependent ℚ (K (av none))
    rw [he]
    exact hL _ (none_mem_places S)
  have hf : ∀ v ∈ S.image ideal, LinearIndependent ℚ (K (FinitePlace.mk v).1) := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
    rw [finite_av, he]
    exact hL _ (some_mem_places.mpr hp)
  obtain ⟨T, hT, hcov⟩ := exists_finset_submodule_of_integer_of_affineProd_le
    (K := ℚ) (F := ℚ) (S.image ideal) (fun v => v)
    (fun _ => ⟨AbsoluteValue.ext fun _ => rfl⟩) (fun _ _ => ⟨AbsoluteValue.ext fun _ => rfl⟩)
    K hi hf hδ
  refine ⟨T, hT, fun x hx hint hp => hcov x hx (fun i => mem_integer (hint i)) ?_⟩
  have heq := prod_places S (fun v => ∏ i, v (K v i x))
  simp only [he] at heq
  rw [heq] at hp
  exact hp

/-- Scaling acts by the same additive term for every form at a given place. -/
theorem sum_log_smul (S : Finset Nat.Primes) (L : Option Nat.Primes → ι → Dual ℚ (ι → ℚ))
    {x : ι → ℚ} (hx : ∀ v ∈ places S, ∀ i, L v i x ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    (∑ v ∈ places S, ∑ i, log (av v (L v i (c • x)))) =
      (Fintype.card ι : ℝ) * (∑ v ∈ places S, log (av v c)) +
        ∑ v ∈ places S, ∑ i, log (av v (L v i x)) := by
  rw [Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  simp only [map_smul, smul_eq_mul, map_mul, Real.log_mul ((av v).ne_zero hc)
    ((av v).ne_zero (hx v hv _)), sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]

variable {F : Filter α} {N : α → ℝ} {x : α → ι → ℚ}

private theorem eventually_values_ne_zero (S : Finset Nat.Primes)
    (L : Option Nat.Primes → ι → Dual ℚ (ι → ℚ))
    (hL : ∀ v ∈ places S, LinearIndependent ℚ (L v))
    (hx : ∀ l : Dual ℚ (ι → ℚ), l ≠ 0 → ∀ᶠ m in F, l (x m) ≠ 0) :
    ∀ᶠ m in F, ∀ v ∈ places S, ∀ i, L v i (x m) ≠ 0 :=
  (eventually_all_finset _).mpr fun v hv => eventually_all.mpr fun i =>
    hx _ ((hL v hv).ne_zero i)

/-- In dimension one the entire dependence on the forms is a constant. -/
private theorem integral_one [Subsingleton ι] [Nonempty ι] (hN : Tendsto N F atTop)
    (S : Finset Nat.Primes) (L : Option Nat.Primes → ι → Dual ℚ (ι → ℚ))
    (hL : ∀ v ∈ places S, LinearIndependent ℚ (L v))
    (hx : ∀ l : Dual ℚ (ι → ℚ), l ≠ 0 → ∀ᶠ m in F, l (x m) ≠ 0)
    (hint : ∀ᶠ m in F, ∀ i, SIntegral S (x m i)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in F, -(ε * N m) ≤ ∑ v ∈ places S, ∑ i, log (av v (L v i (x m))) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hdim (y : ι → ℚ) : y = y j • (1 : ι → ℚ) := by
    funext k
    simp [Subsingleton.elim k j]
  have h1 (v) (hv : v ∈ places S) (i : ι) : L v i 1 ≠ 0 := by
    intro h
    apply (hL v hv).ne_zero i
    exact LinearMap.ext fun y => by rw [hdim y, map_smul, h, smul_zero, LinearMap.zero_apply]
  have hj : (LinearMap.proj j : Dual ℚ (ι → ℚ)) ≠ 0 :=
    fun h => one_ne_zero (α := ℚ) (LinearMap.congr_fun h 1)
  let B := ∑ v ∈ places S, ∑ i, log (av v (L v i 1))
  filter_upwards [hx _ hj, hint, (hN.const_mul_atTop hε).eventually (eventually_ge_atTop (-B))]
    with m hm hmS hmB
  change x m j ≠ 0 at hm
  rw [hdim (x m), sum_log_smul S L h1 hm]
  exact le_trans (neg_le.mp hmB) (le_add_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg _) (sum_log_nonneg (hmS j) hm)))

/-- Logarithmic lower bound for integral vectors with linearly bounded projective height. -/
theorem integral [Nonempty ι] (hN : Tendsto N F atTop)
    (S : Finset Nat.Primes) (L : Option Nat.Primes → ι → Dual ℚ (ι → ℚ))
    (hL : ∀ v ∈ places S, LinearIndependent ℚ (L v))
    (hx : ∀ l : Dual ℚ (ι → ℚ), l ≠ 0 → ∀ᶠ m in F, l (x m) ≠ 0)
    {C : ℝ} (hC : 0 < C) (hh : ∀ᶠ m in F, logHeight (x m) ≤ C * N m)
    (hint : ∀ᶠ m in F, ∀ i, SIntegral S (x m i)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in F, -(ε * N m) ≤ ∑ v ∈ places S, ∑ i, log (av v (L v i (x m))) := by
  rcases subsingleton_or_nontrivial ι with h | h
  · exact integral_one hN S L hL hx hint hε
  obtain ⟨T, hT, hcov⟩ := cover S L hL (div_pos hε hC)
  have avoid : ∀ᶠ m in F, ∀ W ∈ T, x m ∉ W := by
    refine (eventually_all_finset T).mpr fun W hW => ?_
    obtain ⟨f, hf, hker⟩ := W.exists_le_ker_of_lt_top (hT W hW).lt_top
    exact (hx f hf).mono fun _ hm hmem => hm (LinearMap.mem_ker.mp (hker hmem))
  filter_upwards [avoid, hh, hint, eventually_values_ne_zero S L hL hx] with m ha hm hi hn
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hx0 : x m ≠ 0 := fun e => hn none (none_mem_places S) j (by rw [e, map_zero])
  have hp (v : Option Nat.Primes) (hv : v ∈ places S) :
      0 < ∏ i, av v (L v i (x m)) :=
    prod_pos fun i _ => (av v).pos (hn v hv i)
  have hbig : mulHeight (x m) ^ (-(ε / C)) < ∏ v ∈ places S, ∏ i, av v (L v i (x m)) := by
    by_contra! hbad
    obtain ⟨W, hW, hmem⟩ := hcov (x m) hx0 hi hbad
    exact ha W hW hmem
  have hlog := log_le_log (rpow_pos_of_pos (mulHeight_pos _) _) hbig.le
  rw [log_rpow (mulHeight_pos _), Real.log_prod (fun v hv => (hp v hv).ne')] at hlog
  calc
    _ = -(ε / C) * (C * N m) := by field_simp
    _ ≤ -(ε / C) * logHeight (x m) :=
      mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr (div_pos hε hC).le)
    _ ≤ _ := hlog.trans_eq (sum_congr rfl fun v hv =>
      Real.log_prod fun i _ => (av v).ne_zero (hn v hv i))

/-- A positive numerator contributes at most its ordinary logarithm.
The denominator contributes exactly its negative logarithm when supported outside `S`. -/
theorem sum_log_div_le (S : Finset Nat.Primes) {D g : ℕ}
    (hu : ∀ p ∈ S, ¬ p.val ∣ g) (hD : 0 < D) (hg : 0 < g) :
    (∑ v ∈ places S, log (av v ((D : ℚ) / g))) ≤ log D - log g := by
  rw [places, sum_insert (by simp), av_none, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    abs_of_nonneg (by positivity), log_div (by positivity) (by positivity)]
  refine add_le_of_nonpos_right (sum_nonpos fun v hv => ?_)
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
  apply Real.log_nonpos ((av _).nonneg _)
  rw [av_some, padicNorm.div, (padicNorm.nat_eq_one_iff _).mpr (hu p hp), div_one]
  exact_mod_cast (padicNorm.of_nat (p := p.val) D)

/-- Lemma 2.1, for a fixed system of bases at the selected places. The error
is expressed as an eventual estimate for each positive linear margin. -/
theorem changeOfBasis [Nonempty ι] (hN : Tendsto N F atTop)
    (S : Finset Nat.Primes) (L : Option Nat.Primes → ι → Dual ℚ (ι → ℚ))
    (hL : ∀ v ∈ places S, LinearIndependent ℚ (L v)) {z : α → ι → ℚ}
    (hz : ∀ l : Dual ℚ (ι → ℚ), l ≠ 0 → ∀ᶠ m in F, l (z m) ≠ 0)
    {C : ℝ} (hC : 0 < C) (hh : ∀ᶠ m in F, ∀ i, logHeight₁ (z m i) ≤ C * N m)
    {D g : α → ℕ} (hD : ∀ᶠ m in F, 0 < D m) (hg : ∀ᶠ m in F, 0 < g m)
    (ho : Tendsto (fun m => log (D m) / N m) F (𝓝 0))
    (hu : ∀ᶠ m in F, ∀ p ∈ S, ¬ p.val ∣ g m)
    (hint : ∀ᶠ m in F, ∀ i, SIntegral S ((D m : ℚ) * z m i / g m))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in F, (Fintype.card ι : ℝ) * log (g m) ≤
      (∑ v ∈ places S, ∑ i, log (av v (L v i (z m)))) + ε * N m := by
  let c (m : α) : ℚ := D m / (g m : ℚ)
  let y (m : α) := c m • z m
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hc : ∀ᶠ m in F, c m ≠ 0 := by
    filter_upwards [hD, hg] with m hdm hgm
    exact div_ne_zero (by positivity) (by positivity)
  have hy (l : Dual ℚ (ι → ℚ)) (hl : l ≠ 0) : ∀ᶠ m in F, l (y m) ≠ 0 := by
    filter_upwards [hc, hz l hl] with m hcm hlm
    rw [show y m = c m • z m by rfl, map_smul, smul_eq_mul]
    exact mul_ne_zero hcm hlm
  have hh' : ∀ᶠ m in F, logHeight (y m) ≤ n * C * N m := by
    filter_upwards [hc, hh] with m hcm hhm
    rw [show y m = c m • z m by rfl, logHeight_smul_eq_logHeight _ hcm, mul_assoc]
    exact (logHeight_le_sum _).trans ((sum_le_sum (fun i _ => hhm i)).trans_eq
      (by rw [sum_const, card_univ, nsmul_eq_mul]))
  have hint' : ∀ᶠ m in F, ∀ i, SIntegral S (y m i) := by
    filter_upwards [hint] with m hm i
    simpa only [y, c, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div] using hm i
  have hi := integral hN S L hL hy (mul_pos hn hC) hh' hint' (half_pos hε)
  have hsmall := ho.eventually (gt_mem_nhds (div_pos (half_pos hε) hn))
  filter_upwards [hi, hc, hD, hg, hu, hsmall, hN.eventually (eventually_gt_atTop 0),
    eventually_values_ne_zero S L hL hz] with m hm hcm hdm hgm hum hsm hnm hzm
  have hd : n * log (D m) ≤ ε / 2 * N m := by
    have h := (div_lt_iff₀ hnm).mp hsm
    rw [div_mul_eq_mul_div] at h
    exact ((lt_div_iff₀' hn).mp h).le
  rw [show y m = c m • z m by rfl, sum_log_smul S L hzm hcm] at hm
  have hub := mul_le_mul_of_nonneg_left (sum_log_div_le S hum hdm hgm) hn.le
  change -(ε / 2 * N m) ≤ n * (∑ v ∈ places S, log (av v ((D m : ℚ) / g m))) + _ at hm
  change n * log (g m) ≤ _
  linarith only [hm, hub, hd]

/-- Lemma 2.1 with a finite choice of systems. The threshold is uniform, so
the system used at each parameter may be chosen after seeing the point. -/
theorem changeOfBasis_finite [Nonempty ι] {β : Type*} [Finite β] (hN : Tendsto N F atTop)
    (S : Finset Nat.Primes) (L : β → Option Nat.Primes → ι → Dual ℚ (ι → ℚ))
    (hL : ∀ b, ∀ v ∈ places S, LinearIndependent ℚ (L b v)) {z : α → ι → ℚ}
    (hz : ∀ l : Dual ℚ (ι → ℚ), l ≠ 0 → ∀ᶠ m in F, l (z m) ≠ 0)
    {C : ℝ} (hC : 0 < C) (hh : ∀ᶠ m in F, ∀ i, logHeight₁ (z m i) ≤ C * N m)
    {D g : α → ℕ} (hD : ∀ᶠ m in F, 0 < D m) (hg : ∀ᶠ m in F, 0 < g m)
    (ho : Tendsto (fun m => log (D m) / N m) F (𝓝 0))
    (hu : ∀ᶠ m in F, ∀ p ∈ S, ¬ p.val ∣ g m)
    (hint : ∀ᶠ m in F, ∀ i, SIntegral S ((D m : ℚ) * z m i / g m))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in F, ∀ b, (Fintype.card ι : ℝ) * log (g m) ≤
      (∑ v ∈ places S, ∑ i, log (av v (L b v i (z m)))) + ε * N m :=
  eventually_all.mpr fun b =>
    changeOfBasis hN S (L b) (hL b) hz hC hh hD hg ho hu hint hε

end FloorRigidity.Adelic
