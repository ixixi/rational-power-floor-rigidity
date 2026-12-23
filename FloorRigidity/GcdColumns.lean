module

public import FloorRigidity.GcdDimension
public import FloorRigidity.LocalSize

/-! # Full systems of columns for the gcd estimate

A column consists of a moving coefficient times a monomial of total degree at
most D. At infinity only the floor variables are translated. The two systems
span the same rational space, and the sum of local slopes is zero. -/

@[expose] public section
noncomputable section
namespace FloorRigidity.GcdColumns

open Filter Topology Height Finset Submodule Adelic GcdDimension
open scoped Classical
attribute [local instance] Base.germAlgebra

variable {I τ σ : Type} [Fintype τ] [Fintype σ] (A : Base)
    {F : Ultrafilter ℕ} {g : I → ℕ → ℚ} {n : τ → ℕ → ℕ} {k : σ → ℕ → ℕ}
    {ρ : τ → ℝ} {r : σ → ℝ} {D : ℕ}

abbrev Index (I τ σ : Type) [Fintype τ] [Fintype σ] (D : ℕ) := I × ↥(exponents (τ ⊕ σ) D)

def U (n : τ → ℕ → ℕ) (i : τ) (m : ℕ) : ℚ := (A.X (n i m))⁻¹

def V (k : σ → ℕ → ℕ) (j : σ) (m : ℕ) : ℚ := (A.P (k j m) : ℚ) / A.X (k j m)

def point (n : τ → ℕ → ℕ) (k : σ → ℕ → ℕ) : τ ⊕ σ → ℕ → ℚ :=
  Sum.elim (U A n) (V A k)

def data (g : I → ℕ → ℚ) (x : τ ⊕ σ → ℕ → ℚ) (D : ℕ) (i : Index I τ σ D) (m : ℕ) : ℚ :=
  g i.1 m * ∏ j, x j m ^ i.2.val j

def regular (g : I → ℕ → ℚ) (n : τ → ℕ → ℕ) (k : σ → ℕ → ℕ) (D : ℕ) :=
  data g (point A n k) D

def W (g : I → ℕ → ℚ) (n : τ → ℕ → ℕ) (k : σ → ℕ → ℕ) (D : ℕ)
    (v : Option Nat.Primes) : Index I τ σ D → ℕ → ℚ :=
  data g (Sum.elim (U A n) (fun j m ↦ V A k j m - if v = none then 1 else 0)) D

theorem data_columns (F : Ultrafilter ℕ) (g : I → ℕ → ℚ) (x : τ ⊕ σ → ℕ → ℚ)
    (D : ℕ) (i : Index I τ σ D) :
    columns F (data g x D) i = columns F g i.1 * ∏ j, columns F x j ^ i.2.val j := by
  have he : data g x D i = g i.1 * ∏ j, x j ^ i.2.val j := by
    ext m
    simp [data, Finset.prod_apply]
  unfold columns
  rw [he]
  change Germ.coeRingHom F.toFilter (g i.1 * ∏ j, x j ^ i.2.val j) = _
  simp only [map_mul, map_prod, map_pow]
  rfl

private def left (e : exponents (τ ⊕ σ) D) : Filtration.Box τ D :=
  fun j ↦ ⟨e.val (.inl j), Nat.lt_succ_of_le
    ((Finsupp.le_degree _ _).trans (mem_exponents.mp e.property))⟩

private def right (e : exponents (τ ⊕ σ) D) : Filtration.Box σ D :=
  fun j ↦ ⟨e.val (.inr j), Nat.lt_succ_of_le
    ((Finsupp.le_degree _ _).trans (mem_exponents.mp e.property))⟩

private def embed (i : Index I τ σ D) : (I × Filtration.Box τ D) × Filtration.Box σ D :=
  ((i.1, left i.2), right i.2)

private theorem embed_injective :
    Function.Injective (embed (I := I) (τ := τ) (σ := σ) (D := D)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  simp only [embed, Prod.mk.injEq] at h
  refine Prod.ext h.1.1 (Subtype.ext (Finsupp.ext ?_))
  rintro (u | v)
  · exact congrArg Fin.val (congrFun h.1.2 u)
  · exact congrArg Fin.val (congrFun h.2 v)

section pack


private def packed (n : τ → ℕ → ℕ) (α : Filtration.Box τ D) (m : ℕ) : ℕ :=
  ∑ j, (α j : ℕ) * n j m

private def rate (ρ : τ → ℝ) (α : Filtration.Box τ D) : ℝ :=
  ∑ j, (α j : ℕ) * ρ j

private theorem packed_limit (hn : ∀ i, Tendsto (fun m ↦ (n i m : ℝ) / m) F.toFilter (𝓝 (ρ i)))
    (α : Filtration.Box τ D) :
    Tendsto (fun m ↦ (packed n α m : ℝ) / m) F.toFilter (𝓝 (rate ρ α)) := by
  simpa only [packed, rate, Nat.cast_sum, Nat.cast_mul, sum_div, mul_div_assoc] using
    tendsto_finsetSum univ (fun j _ ↦ (hn j).const_mul ((α j : ℕ) : ℝ))

private theorem rate_injective (hρ : LinearIndependent ℚ ρ) :
    Function.Injective (rate (D := D) ρ) := by
  intro α β h
  have eq := Fintype.linearIndependent_iffₛ.mp hρ (fun j ↦ ((α j : ℕ) : ℚ))
    (fun j ↦ ((β j : ℕ) : ℚ)) (by simpa only [rate, Rat.smul_def, Rat.cast_natCast] using h)
  ext j
  exact_mod_cast eq j

private theorem packed_product (n : τ → ℕ → ℕ) (α : Filtration.Box τ D) (m : ℕ) :
    (∏ j, U A n j m ^ (α j : ℕ)) = (A.X (packed n α m))⁻¹ := by
  simp only [U, Base.X, packed, inv_pow, prod_inv_distrib, ← pow_mul, mul_comm (n _ m),
    prod_pow_eq_pow_sum]

end pack

/-- Distinct monomials in the inverse powers have distinct limiting rates.
Thus the total-degree array embeds into a box covered by separation. -/
theorem regular_independent [Fintype I] (hF : F.toFilter ≤ atTop)
    (hg : ∀ i, Tendsto (fun m ↦ logHeight₁ (g i m) / (m : ℝ)) F.toFilter (𝓝 0))
    (hi : LinearIndependent ℚ (columns F g))
    (hn : ∀ i, Tendsto (fun m ↦ (n i m : ℝ) / m) F.toFilter (𝓝 (ρ i)))
    (hρ : LinearIndependent ℚ ρ)
    (hk : ∀ j, Tendsto (fun m ↦ (k j m : ℝ) / m) F.toFilter (𝓝 (r j)))
    (hki : Function.Injective r) (hr : ∀ j, 0 < r j) (D : ℕ) :
    LinearIndependent ℚ (columns F (regular A g n k D)) := by
  let G := fun i : I × Filtration.Box τ D ↦ fun m ↦ g i.1 m * (A.X (packed n i.2 m))⁻¹
  have h : LinearIndependent ℚ (columns F (Base.box D G (V A k))) := by
    rw [Base.box_columns]
    exact A.scaleBoxes F hF g (packed (D := D) n) k (rate ρ) r hg hi
      (packed_limit hn) (rate_injective hρ) hk hki hr D
  have he : regular A g n k D = Base.box D G (V A k) ∘ embed := by
    funext i m
    simp only [regular, data, point, Function.comp_apply, Base.box, G, embed, Fintype.prod_sum_type,
      Sum.elim_inl, Sum.elim_inr, ← mul_assoc, ← packed_product]
    rfl
  rw [he]
  exact h.comp embed embed_injective

/-- Translating only the floor variables preserves the total-degree bound. -/
private theorem translate_le {u : τ → ℕ → ℚ} {v w : σ → ℕ → ℚ} {c : ℚ}
    (hc : c ≠ 0) (he : ∀ j, columns F v j =
      columns F w j + algebraMap ℚ (Germ F.toFilter ℚ) c) (g : I → ℕ → ℚ) (D : ℕ) :
    span ℚ (Set.range (columns F (data g (Sum.elim u v) D))) ≤
      span ℚ (Set.range (columns F (data g (Sum.elim u w) D))) := by
  apply span_le.mpr
  rintro _ ⟨⟨i, e⟩, rfl⟩
  let G := fun _ : Unit ↦ columns F g i * ∏ j, columns F u j ^ e.val (.inl j)
  rw [data_columns, Fintype.prod_sum_type, ← mul_assoc]
  change Filtration.columns D G (columns F v) ((), right e) ∈
    span ℚ (Set.range (columns F (data g (Sum.elim u w) D)))
  rw [Filtration.columns_translate G he]
  apply Submodule.sum_mem
  intro β _
  by_cases h : Filtration.translateEntry c (right e) β = 0
  · rw [h, zero_smul]
    exact zero_mem _
  have hb := (Filtration.translateEntry_ne_zero hc).mp h
  let a : τ ⊕ σ →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (Sum.elim (fun j ↦ e.val (.inl j)) (fun j ↦ (β j : ℕ)))
  have ha : a ≤ e.val := by
    rintro (j | j)
    · exact le_rfl
    · exact hb j
  have hd : a ∈ exponents (τ ⊕ σ) D :=
    mem_exponents.mpr ((Finsupp.degree_mono ha).trans (mem_exponents.mp e.property))
  apply Submodule.smul_mem
  apply subset_span
  refine ⟨(i, ⟨a, hd⟩), ?_⟩
  rw [data_columns, Fintype.prod_sum_type, ← mul_assoc]
  rfl

theorem span_eq (F : Ultrafilter ℕ) (g : I → ℕ → ℚ) (n : τ → ℕ → ℕ)
    (k : σ → ℕ → ℕ) (D : ℕ) (v : Option Nat.Primes) :
    span ℚ (Set.range (columns F (regular A g n k D))) =
      span ℚ (Set.range (columns F (W A g n k D v))) := by
  cases v with
  | some p => simp [regular, point, W]
  | none =>
    simp only [regular, point, W, ite_true]
    apply le_antisymm
    · refine translate_le (c := 1) one_ne_zero (fun j ↦ ?_) g D
      rw [map_one]
      exact (sub_add_cancel (columns F (V A k) j) 1).symm
    · refine translate_le (c := -1) (neg_ne_zero.mpr one_ne_zero) (fun j ↦ ?_) g D
      rw [map_neg, map_one, ← sub_eq_add_neg]
      rfl

/-- The weight of each column at a place. -/
def s (ρ : τ → ℝ) (r : σ → ℝ) (D : ℕ) (v : Option Nat.Primes) (i : Index I τ σ D) : ℝ :=
  (∑ j, (i.2.val j : ℝ) * Sum.elim ρ r j) * A.slope v

theorem slope_bound (hF : F.toFilter ≤ atTop)
    (hg : ∀ i, Tendsto (fun m ↦ logHeight₁ (g i m) / (m : ℝ)) F.toFilter (𝓝 0))
    (hn : ∀ i, Tendsto (fun m ↦ (n i m : ℝ) / m) F.toFilter (𝓝 (ρ i)))
    (hk : ∀ j, Tendsto (fun m ↦ (k j m : ℝ) / m) F.toFilter (𝓝 (r j)))
    (D : ℕ) (v : Option Nat.Primes) (i : Index I τ σ D) :
    SlopeBound F (fun m ↦ m) v (W A g n k D v i) (s A ρ r D v i) := by
  let x := Sum.elim (U A n) (fun j m ↦ V A k j m - if v = none then 1 else 0)
  have hx (j : τ ⊕ σ) : SlopeBound F (fun m ↦ m) v (x j) (Sum.elim ρ r j * A.slope v) := by
    cases j with
    | inl j => exact A.invX_bound v hF (hn j)
    | inr j =>
      cases v with
      | none => exact A.shifted_bound hF (hk j)
      | some p =>
        simp only [x, Sum.elim_inr, reduceCtorEq, ite_false, sub_zero]
        exact A.floor_ratio_bound p hF (hk j)
  have h := (SlopeBound.small hF (hg i.1)).mul
    (SlopeBound.prod hF (fun j ↦ (hx j).pow hF (i.2.val j)))
  unfold W data
  simpa only [s, x, zero_add, sum_mul, mul_assoc] using h

/-- The uniform constant depends on the base and the rates only. -/
def constant (ρ : τ → ℝ) (r : σ → ℝ) : ℝ :=
  (∑ j, |Sum.elim ρ r j|) * (∑ v ∈ places A.primes, |A.slope v|) + 1

theorem constant_pos (ρ : τ → ℝ) (r : σ → ℝ) : 0 < constant A ρ r := by
  unfold constant
  positivity

theorem abs_s_le (ρ : τ → ℝ) (r : σ → ℝ) (D : ℕ) (v : Option Nat.Primes)
    (hv : v ∈ places A.primes) (i : Index I τ σ D) :
    |s A ρ r D v i| ≤ constant A ρ r * D := by
  have h : |∑ j, (i.2.val j : ℝ) * Sum.elim ρ r j| ≤ (∑ j, |Sum.elim ρ r j|) * D := by
    rw [sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun j _ ↦ ?_
    rw [abs_mul, Nat.abs_cast, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact_mod_cast (Finsupp.le_degree j i.2.val).trans (mem_exponents.mp i.2.property)
  have hv' : |A.slope v| ≤ ∑ u ∈ places A.primes, |A.slope u| :=
    single_le_sum (fun u _ ↦ abs_nonneg (A.slope u)) hv
  rw [s, abs_mul]
  apply (mul_le_mul h hv' (abs_nonneg _) (by positivity)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

theorem slope_sum [Fintype I] (ρ : τ → ℝ) (r : σ → ℝ) (D : ℕ) :
    (∑ v ∈ places A.primes, ∑ i : Index I τ σ D, s A ρ r D v i) = 0 := by
  rw [sum_comm]
  simp only [s, ← mul_sum, A.slope_sum (Subset.refl _), mul_zero, sum_const_zero]

end FloorRigidity.GcdColumns
