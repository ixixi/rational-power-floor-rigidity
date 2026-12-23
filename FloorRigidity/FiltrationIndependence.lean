module

public import FloorRigidity.FiltrationBox
import Mathlib.Tactic.Linarith

/-! Finite differences for the separation of scales.
A homogeneous relation of positive maximal floor degree has a nonzero
coefficient one degree lower after translation. Its weight component is
a relation of strictly smaller degree in the other list. Induction handles
the two lists simultaneously, entirely over the rationals. -/

@[expose] public section

namespace FloorRigidity.Filtration

open Finset

variable {I σ A : Type*} [Fintype σ] {N : ℕ} {d : I → ℝ} {r : σ → ℝ}
variable {α β γ : Box σ N}

/-- Total degree in the floor variables only. -/
def floorDegree (α : Box σ N) : ℕ := ∑ j, (α j : ℕ)

theorem floorDegree_strictMono : StrictMono (floorDegree (σ := σ) (N := N)) := by
  intro α β h
  obtain ⟨hle, j, hj⟩ := Pi.lt_def.mp h
  exact sum_lt_sum (fun i _ ↦ show (α i : ℕ) ≤ (β i : ℕ) from hle i)
    ⟨j, mem_univ _, hj⟩

theorem weight_strictMono (hr : ∀ j, 0 < r j) (d : I → ℝ) (i : I) :
    StrictMono (fun α : Box σ N ↦ weight N d r (i, α)) := by
  intro α β h
  obtain ⟨hle, j, hj⟩ := Pi.lt_def.mp h
  apply add_lt_add_right
  exact sum_lt_sum (fun u _ ↦ mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hle u)) (hr u).le)
    ⟨j, mem_univ _, mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hj) (hr j)⟩

variable [DecidableEq σ]

private theorem exists_predecessor (h : 0 < floorDegree α) :
    ∃ β : Box σ N, β < α ∧ floorDegree α = floorDegree β + 1 := by
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h)
  let β : Box σ N := fun u ↦
    ⟨(α u : ℕ) - (if u = j then 1 else 0), lt_of_le_of_lt (Nat.sub_le _ _) (α u).isLt⟩
  have hβ (u : σ) : (α u : ℕ) = (β u : ℕ) + (if u = j then 1 else 0) := by
    by_cases hu : u = j
    · subst u
      simp only [β, ↓reduceIte]
      omega
    · simp [β, hu]
  refine ⟨β, Pi.lt_def.mpr ⟨fun u ↦ Nat.sub_le _ _, j, ?_⟩, ?_⟩
  · change (α j : ℕ) - (if j = j then 1 else 0) < (α j : ℕ)
    simp only [↓reduceIte]
    omega
  · unfold floorDegree
    rw [sum_congr rfl (fun u _ ↦ hβ u), sum_add_distrib]
    simp

/-- A strict increase of at most one in total degree adds a single
coordinate vector. Its weight increment determines that coordinate. -/
private theorem one_step (d : I → ℝ) (r : σ → ℝ) (i : I)
    (h : β < α) (hdeg : floorDegree α ≤ floorDegree β + 1) :
    ∃ j, (∀ u, (α u : ℕ) = (β u : ℕ) + (if u = j then 1 else 0)) ∧
      weight N d r (i, α) = weight N d r (i, β) + r j := by
  obtain ⟨hle, j, hj⟩ := Pi.lt_def.mp h
  have hlow (u : σ) (_ : u ∈ univ) :
      (β u : ℕ) + (if u = j then 1 else 0) ≤ (α u : ℕ) := by
    by_cases hu : u = j
    · subst u
      simpa using (Nat.succ_le_of_lt hj)
    · simpa [hu] using (show (β u : ℕ) ≤ (α u : ℕ) from hle u)
  have hsum := le_antisymm (sum_le_sum hlow)
    (by simpa [sum_add_distrib, floorDegree] using hdeg)
  have hstep (u : σ) := ((sum_eq_sum_iff_of_le hlow).mp hsum u (mem_univ _)).symm
  refine ⟨j, hstep, ?_⟩
  simp only [weight]
  conv_lhs => arg 2; enter [2, u]; rw [hstep u]
  simp [add_mul, sum_add_distrib, ite_mul, add_assoc]

private theorem unique_parent (hinj : Function.Injective r) {i : I}
    (ha : β < α) (ha' : floorDegree α = floorDegree β + 1)
    (hg : β < γ) (hg' : floorDegree γ ≤ floorDegree α)
    (he : weight N d r (i, γ) = weight N d r (i, α)) : γ = α := by
  obtain ⟨j, hj, hwj⟩ := one_step d r i ha ha'.le
  obtain ⟨u, hu, hwu⟩ := one_step d r i hg (hg'.trans ha'.le)
  rw [hwj, hwu] at he
  have huj := hinj (add_left_cancel he)
  funext l
  exact Fin.ext (by rw [hu l, hj l, huj])

variable {k : ℚ} {c : I × Box σ N → ℚ}

/-- At the chosen predecessor of a top degree monomial, there can be no
cancellation in the translation of a homogeneous coefficient vector. -/
private theorem translate_predecessor_ne_zero (hr : ∀ j, 0 < r j)
    (hinj : Function.Injective r) (hk : k ≠ 0) {i : I} (hi : c (i, α) ≠ 0)
    (hdeg : ∀ p, c p ≠ 0 → floorDegree p.2 ≤ floorDegree α)
    (hwt : ∀ p, c p ≠ 0 → weight N d r p = weight N d r (i, α))
    (ha : β < α) (ha' : floorDegree α = floorDegree β + 1) :
    translate k c (i, β) ≠ 0 := by
  unfold translate
  rw [Fintype.sum_eq_single α]
  · exact mul_ne_zero hi ((translateEntry_ne_zero hk).mpr ha.le)
  · intro γ hγ
    by_contra h
    obtain ⟨hc, ht⟩ := mul_ne_zero_iff.mp h
    have he := hwt (i, γ) hc
    have hg : β < γ := lt_of_le_of_ne ((translateEntry_ne_zero hk).mp ht) (by
      rintro rfl
      exact (weight_strictMono hr d i ha).ne he)
    exact hγ (unique_parent hinj ha ha' hg (hdeg _ hc) he)

/-- Every weight other than the starting one comes from strictly lower
degree terms of the binomial expansions. -/
private theorem translated_degree_lt (hk : k ≠ 0) {q : ℝ} {n : ℕ}
    (hdeg : ∀ p, c p ≠ 0 → floorDegree p.2 ≤ n)
    (hwt : ∀ p, c p ≠ 0 → weight N d r p = q)
    {p : I × Box σ N} (ht : translate k c p ≠ 0) (hne : weight N d r p ≠ q) :
    floorDegree p.2 < n := by
  obtain ⟨γ, _, hγ⟩ := exists_ne_zero_of_sum_ne_zero ht
  obtain ⟨hc, he⟩ := mul_ne_zero_iff.mp hγ
  have hlt : p.2 < γ := lt_of_le_of_ne ((translateEntry_ne_zero hk).mp he) (by
    rintro rfl
    exact hne (hwt _ hc))
  exact lt_of_lt_of_le (floorDegree_strictMono hlt) (hdeg _ hc)

variable [Fintype I] [CommRing A] [Algebra ℚ A] {G : I → A} {V W : σ → A}

/-- Linear independence restricted to relations of total floor degree at most `n`. -/
private def IndependentUpTo (N : ℕ) (G : I → A) (V : σ → A) (n : ℕ) : Prop :=
  ∀ c : I × Box σ N → ℚ, (∑ p, c p • columns N G V p) = 0 →
    (∀ p, c p ≠ 0 → floorDegree p.2 ≤ n) → ∀ p, c p = 0

private theorem independentUpTo_zero (hG : LinearIndependent ℚ G) (V : σ → A) (N : ℕ) :
    IndependentUpTo N G V 0 := by
  intro c hc hdeg
  have hzero (i : I) (α : Box σ N) (ha : α ≠ 0) : c (i, α) = 0 := by
    by_contra h
    have hd := hdeg (i, α) h
    apply ha
    funext j
    apply Fin.ext
    exact Nat.eq_zero_of_le_zero ((single_le_sum
      (f := fun u ↦ (α u : ℕ)) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)).trans hd)
  have he : (∑ i, c (i, 0) • G i) = 0 := by
    rw [Fintype.sum_prod_type] at hc
    refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) hc
    rw [Fintype.sum_eq_single (0 : Box σ N) (fun α ha ↦ by rw [hzero i α ha, zero_smul]),
      columns_zero]
  rintro ⟨i, α⟩
  by_cases ha : α = 0
  · subst α
    exact Fintype.linearIndependent_iff.mp hG _ he i
  · exact hzero i α ha

/-- To increase the degree bound, project at a top monomial's weight and
translate. The predecessor term gives a relation in the other list at a
strictly lower weight, hence of lower degree. -/
private theorem independentUpTo_succ (hr : ∀ j, 0 < r j) (hinj : Function.Injective r)
    (hk : k ≠ 0) (hVW : ∀ j, V j = W j + algebraMap ℚ A k)
    (hv : Splits (columns N G V) (weight N d r))
    (hw : Splits (columns N G W) (weight N d r))
    {n : ℕ} (ihv : IndependentUpTo N G V n) (ihw : IndependentUpTo N G W n) :
    IndependentUpTo N G V (n + 1) := by
  intro c hc hdeg
  refine ihv c hc ?_
  rintro ⟨i, α⟩ hi
  by_contra! h
  have hd : floorDegree α = n + 1 := le_antisymm (hdeg _ hi) h
  obtain ⟨β, ha, ha'⟩ := exists_predecessor (show 0 < floorDegree α by omega)
  let D := weight N d r
  let f : I × Box σ N → ℚ := fun p ↦ if D p = D (i, α) then c p else 0
  have hf : ∀ p, f p ≠ 0 → D p = D (i, α) ∧ c p ≠ 0 := by
    intro p hp
    by_cases he : D p = D (i, α)
    · exact ⟨he, by simpa [f, he] using hp⟩
    · exact (hp (ite_eq_right he)).elim
  have hfdeg : ∀ p, f p ≠ 0 → floorDegree p.2 ≤ floorDegree α :=
    fun p hp ↦ (hdeg p (hf p hp).2).trans hd.ge
  have hfw : ∀ p, f p ≠ 0 → D p = D (i, α) := fun p hp ↦ (hf p hp).1
  have hfi : f (i, α) ≠ 0 := by simpa [f] using hi
  have ht := translate_predecessor_ne_zero hr hinj hk hfi hfdeg hfw ha ha'
  have hrel : (∑ p, translate k f p • columns N G W p) = 0 :=
    (sum_translate G hVW f).trans (hv.project hc (D (i, α)))
  have hwzero := ihw _ (hw.project hrel (D (i, β)))
  have hwdeg : ∀ p, (if D p = D (i, β) then translate k f p else 0) ≠ 0 →
      floorDegree p.2 ≤ n := by
    intro p hp
    split at hp
    · rename_i he
      have hne : D p ≠ D (i, α) := he ▸ (weight_strictMono hr d i ha).ne
      have hlt := translated_degree_lt hk hfdeg hfw hp hne
      omega
    · exact (hp rfl).elim
  exact ht (by simpa [D] using hwzero hwdeg (i, β))

private theorem independentUpTo_all
    (h : IndependentUpTo N G V (Fintype.card σ * N)) :
    LinearIndependent ℚ (columns N G V) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ h c hc fun p _ ↦ ?_
  simpa only [floorDegree, card_univ, smul_eq_mul] using
    sum_le_card_nsmul univ (fun j ↦ (p.2 j : ℕ)) N (fun j _ ↦ Nat.le_of_lt_succ (p.2 j).isLt)

/-- For nonzero rational translations, weight splitting on both lists
upgrades independence of the degree-zero columns to independence on the
whole box. The proof uses no scalar extension to the reals. -/
theorem linearIndependent_pair_of_splits (hG : LinearIndependent ℚ G)
    (hr : ∀ j, 0 < r j) (hinj : Function.Injective r)
    (hk : k ≠ 0) (hVW : ∀ j, V j = W j + algebraMap ℚ A k)
    (hv : Splits (columns N G V) (weight N d r))
    (hw : Splits (columns N G W) (weight N d r)) :
    LinearIndependent ℚ (columns N G V) ∧ LinearIndependent ℚ (columns N G W) := by
  have hWV (j : σ) : W j = V j + algebraMap ℚ A (-k) := by
    rw [hVW j, map_neg, add_neg_cancel_right]
  have h (n : ℕ) : IndependentUpTo N G V n ∧ IndependentUpTo N G W n := by
    induction n with
    | zero => exact ⟨independentUpTo_zero hG V N, independentUpTo_zero hG W N⟩
    | succ n ih =>
      exact ⟨independentUpTo_succ hr hinj hk hVW hv hw ih.1 ih.2,
        independentUpTo_succ hr hinj (neg_ne_zero.mpr hk) hWV hw hv ih.2 ih.1⟩
  exact ⟨independentUpTo_all (h _).1, independentUpTo_all (h _).2⟩

/-- The separation step for the two lists in Theorem 2.2. -/
theorem linearIndependent_of_splits (hG : LinearIndependent ℚ G)
    (hr : ∀ j, 0 < r j) (hinj : Function.Injective r)
    (hv : Splits (columns N G V) (weight N d r))
    (hw : Splits (columns N G (fun j ↦ V j - 1)) (weight N d r)) :
    LinearIndependent ℚ (columns N G V) :=
  (linearIndependent_pair_of_splits hG hr hinj one_ne_zero (by intro j; simp) hv hw).1

/-- Combining the filtration and finite difference arguments, the only
required inputs are the comparison from heights, independence of the
coefficient-scale columns and the hypotheses on the limiting exponents. -/
theorem linearIndependent_of_comparison (hG : LinearIndependent ℚ G)
    (hr : ∀ j, 0 < r j) (hinj : Function.Injective r) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hcmp : Comparison (columns N G V) (columns N G (fun j ↦ V j - 1)) (weight N d r) a b) :
    LinearIndependent ℚ (columns N G V) := by
  obtain ⟨hv, hw⟩ := splits_of_comparison ha hb (lowerSpan_shift hr G V d N) hcmp
  exact linearIndependent_of_splits hG hr hinj hv hw

end FloorRigidity.Filtration
