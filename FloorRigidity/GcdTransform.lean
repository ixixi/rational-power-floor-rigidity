module

public import FloorRigidity.GcdTransformWeight
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic.Ring

/-! Normalized Laurent substitution for Theorem 3.2. We work directly with
the ordinary polynomial obtained by clearing the exponents of U. Every
factor is homogeneous for each signed U grading, so setting U to one and
undoing the coefficients on V never merges two terms of a factor. -/

@[expose] public section
noncomputable section

namespace FloorRigidity.GcdTransform
open Finset MvPolynomial
open scoped Classical

variable {K L τ σ : Type*} [Field K] [Fintype τ] [Fintype σ]
  {w : σ → τ → ℤ} {c : σ → K} {f g : MvPolynomial σ K}

/-- The row sum in a term of exponent a before negating the powers of U. -/
def rowSum (w : σ → τ → ℤ) (a : σ →₀ ℕ) (j : τ) : ℤ :=
  ∑ i, w i j * (a i : ℤ)

/-- A signed normalization. Even if all powers of a variable started
positive, its smallest exponent is reduced to zero. -/
def offset (w : σ → τ → ℤ) (f : MvPolynomial σ K) (j : τ) : ℤ :=
  if h : f.support.Nonempty then f.support.sup' h (fun a => rowSum w a j) else 0

def exponent (w : σ → τ → ℤ) (f : MvPolynomial σ K) (a : σ →₀ ℕ) :
    (τ ⊕ σ) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (Sum.elim (fun j => (offset w f j - rowSum w a j).toNat) a)

@[simp] theorem exponent_right (w : σ → τ → ℤ) (f : MvPolynomial σ K)
    (a : σ →₀ ℕ) (i : σ) : exponent w f a (.inr i) = a i := rfl

theorem exponent_left (w : σ → τ → ℤ) {a : σ →₀ ℕ} (ha : a ∈ f.support) (j : τ) :
    (exponent w f a (.inl j) : ℤ) = offset w f j - rowSum w a j := by
  change ((offset w f j - rowSum w a j).toNat : ℤ) = _
  exact Int.toNat_of_nonneg (sub_nonneg.mpr (by
    rw [offset, dite_eq_left (show f.support.Nonempty from ⟨a,ha⟩)]
    exact le_sup' (fun a => rowSum w a j) ha))

theorem exponent_injective (w : σ → τ → ℤ) (f : MvPolynomial σ K) :
    Function.Injective (exponent w f) :=
  fun _ _ h => Finsupp.ext fun i => DFunLike.congr_fun h (.inr i)

/-- The ordinary polynomial in U and V corresponding to
`U^offset f(cᵢ U^(-wᵢ) Vᵢ)`. -/
def transform (w : σ → τ → ℤ) (c : σ → K) (f : MvPolynomial σ K) :
    MvPolynomial (τ ⊕ σ) K :=
  ∑ a ∈ f.support, monomial (exponent w f a) (f.coeff a * ∏ i, c i ^ a i)

theorem coeff_exponent (w : σ → τ → ℤ) (c : σ → K) {a : σ →₀ ℕ}
    (ha : a ∈ f.support) :
    (transform w c f).coeff (exponent w f a) = f.coeff a * ∏ i, c i ^ a i := by
  rw [transform, coeff_sum, sum_eq_single_of_mem a ha, coeff_monomial, ite_eq_left rfl]
  intro b _ hba
  rw [coeff_monomial, ite_eq_right ((exponent_injective w f).ne hba)]

theorem mem_transform (w : σ → τ → ℤ) (hc : ∀ i, c i ≠ 0) {a : σ →₀ ℕ}
    (ha : a ∈ f.support) : exponent w f a ∈ (transform w c f).support := by
  rw [mem_support_iff, coeff_exponent w c ha]
  exact mul_ne_zero (mem_support_iff.mp ha)
    (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc i))

theorem exists_exponent {d : (τ ⊕ σ) →₀ ℕ} (hd : d ∈ (transform w c f).support) :
    ∃ a ∈ f.support, exponent w f a = d := by
  rw [mem_support_iff, transform, coeff_sum] at hd
  obtain ⟨a,ha,he⟩ := exists_ne_zero_of_sum_ne_zero hd
  exact ⟨a,ha,by_contra fun h => he (by rw [coeff_monomial, ite_eq_right h])⟩

theorem transform_ne_zero (w : σ → τ → ℤ) (hc : ∀ i, c i ≠ 0) (hf : f ≠ 0) :
    transform w c f ≠ 0 := by
  obtain ⟨a,ha⟩ := support_nonempty.mpr hf
  exact support_nonempty.mp ⟨_,mem_transform w hc ha⟩

theorem normalized (w : σ → τ → ℤ) (hc : ∀ i, c i ≠ 0) (hf : f ≠ 0) (j : τ) :
    ∃ d ∈ (transform w c f).support, d (.inl j) = 0 := by
  have h := support_nonempty.mpr hf
  obtain ⟨a,ha,he⟩ := exists_mem_eq_sup' h (fun a => rowSum w a j)
  refine ⟨_,mem_transform w hc ha,Int.natCast_inj.mp ?_⟩
  rw [exponent_left w ha, offset, dite_eq_left h, he, sub_self, Int.natCast_zero]

theorem not_dvd_transform (w : σ → τ → ℤ) (hc : ∀ i, c i ≠ 0) (hf : f ≠ 0) (j : τ) :
    ¬ X (.inl j) ∣ transform w c f := by
  obtain ⟨d,hd,he⟩ := normalized w hc hf j
  rintro ⟨p,hp⟩
  rw [mem_support_iff, hp, mul_comm, coeff_mul_X'] at hd
  simp [Finsupp.mem_support_iff, he] at hd

/-- The Uⱼ exponent plus the signed weights of the V variables. -/
def grade (w : σ → τ → ℤ) (j : τ) (d : (τ ⊕ σ) →₀ ℕ) : ℤ :=
  d (.inl j) + ∑ i, w i j * (d (.inr i) : ℤ)

omit [Fintype τ] in
theorem grade_add (w : σ → τ → ℤ) (j : τ) (a b : (τ ⊕ σ) →₀ ℕ) :
    grade w j (a+b) = grade w j a + grade w j b := by
  simp only [grade, Finsupp.add_apply, Int.natCast_add, mul_add, sum_add_distrib]
  ring

theorem grade_transform (j : τ) {d : (τ ⊕ σ) →₀ ℕ}
    (hd : d ∈ (transform w c f).support) : grade w j d = offset w f j := by
  obtain ⟨a,ha,rfl⟩ := exists_exponent hd
  simp only [grade, exponent_left w ha, exponent_right, rowSum, sub_add_cancel]

/-- Forgetting the U coordinates of a monomial. -/
def right (d : (τ ⊕ σ) →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => d (.inr i))

theorem right_injOn (hc : ∀ i, c i ≠ 0) (hf : f ≠ 0)
    {p : MvPolynomial (τ ⊕ σ) K} (hp : p ∣ transform w c f) :
    Set.InjOn right (p.support : Set ((τ ⊕ σ) →₀ ℕ)) := by
  intro a ha b hb h
  have hv (i : σ) : a (.inr i) = b (.inr i) := DFunLike.congr_fun h i
  ext x
  cases x with
  | inr i => exact hv i
  | inl j =>
    have hm := homogeneous_factor (grade_add w j) (transform_ne_zero w hc hf)
      (fun _ => grade_transform j) hp ha hb
    simpa only [grade, hv, add_left_inj, Int.natCast_inj] using hm

/-- Specialize U to one, undo the scaling on V. -/
def specialize (τ : Type*) (c : σ → K) :
    MvPolynomial (τ ⊕ σ) K →ₐ[K] MvPolynomial σ K :=
  aeval (Sum.elim (fun _ => 1) (fun i => C (c i)⁻¹ * X i))

theorem specialize_monomial (c : σ → K) (d : (τ ⊕ σ) →₀ ℕ) (r : K) :
    specialize τ c (monomial d r) =
      monomial (right d) (r * ∏ i, (c i)⁻¹ ^ d (.inr i)) := by
  rw [specialize, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type,
    monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  simp only [Sum.elim_inl, Sum.elim_inr, one_pow, prod_const_one, one_mul, mul_pow,
    prod_mul_distrib, map_mul, map_prod, map_pow, algebraMap_eq]
  rw [mul_assoc]
  rfl

theorem specialize_transform (w : σ → τ → ℤ) (hc : ∀ i, c i ≠ 0) (f : MvPolynomial σ K) :
    specialize τ c (transform w c f) = f := by
  rw [transform, map_sum]
  refine (sum_congr rfl fun a _ => ?_).trans f.as_sum.symm
  rw [specialize_monomial, mul_assoc, ← prod_mul_distrib]
  have he : (∏ i, c i ^ a i * (c i)⁻¹ ^ exponent w f a (.inr i)) = 1 := by
    apply prod_eq_one
    intro i _
    rw [exponent_right, ← mul_pow, mul_inv_cancel₀ (hc i), one_pow]
  rw [he, mul_one]
  rw [show right (exponent w f a) = a from Finsupp.ext fun i => exponent_right w f a i]

theorem specialize_support (hc : ∀ i, c i ≠ 0) (hf : f ≠ 0)
    {p : MvPolynomial (τ ⊕ σ) K} (hp : p ∣ transform w c f)
    {d : (τ ⊕ σ) →₀ ℕ} (hd : d ∈ p.support) :
    right d ∈ (specialize τ c p).support := by
  have he := p.as_sum
  rw [mem_support_iff, he, map_sum, coeff_sum, sum_eq_single_of_mem d hd,
      specialize_monomial, coeff_monomial, ite_eq_left rfl]
  · exact mul_ne_zero (mem_support_iff.mp hd)
      (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (inv_ne_zero (hc i)))
  intro b hb hne
  rw [specialize_monomial, coeff_monomial, ite_eq_right (fun h => hne
    (right_injOn hc hf hp hb hd h))]

/-- A common factor specializes to a unit. Since its support injects under
specialization it is a single monomial, and normalization rules out every
variable U appearing in that monomial. -/
theorem isRelPrime_transform (w : σ → τ → ℤ) (hc : ∀ i, c i ≠ 0) (hf : f ≠ 0)
    (hfg : IsRelPrime f g) : IsRelPrime (transform w c f) (transform w c g) := by
  intro p hp hpg
  have hsp : IsUnit (specialize τ c p) := hfg
    (by simpa only [specialize_transform w hc] using map_dvd (specialize τ c) hp)
    (by simpa only [specialize_transform w hc] using map_dvd (specialize τ c) hpg)
  obtain ⟨r,_,he⟩ := isUnit_iff_eq_C_of_isReduced.mp hsp
  have hz (d) (hd : d ∈ p.support) : right d = 0 := by
    have hs := specialize_support hc hf hp hd
    rw [he, mem_support_iff, coeff_C] at hs
    by_contra h
    exact hs (ite_eq_right (Ne.symm h))
  obtain ⟨d,hd⟩ := support_nonempty.mpr (ne_zero_of_dvd_ne_zero (transform_ne_zero w hc hf) hp)
  have hsingle : p = monomial d (p.coeff d) := by
    refine p.as_sum.trans (sum_eq_single_of_mem d hd fun b hb hne => ?_)
    exact (hne (right_injOn hc hf hp hb hd ((hz b hb).trans (hz d hd).symm))).elim
  have hd0 : d = 0 := by
    ext x
    cases x with
    | inr i => exact DFunLike.congr_fun (hz d hd) i
    | inl j =>
      by_contra h
      apply not_dvd_transform w hc hf j
      refine dvd_trans ?_ hp
      rw [hsingle, X_dvd_monomial]
      exact Or.inr h
  subst d
  rw [hsingle, monomial_zero']
  exact (isUnit_iff_ne_zero.mpr (mem_support_iff.mp hd)).map C

/-- The construction preserves any specified algebra of coefficients,
without requiring the inverses of the scaling constants in this algebra. -/
theorem coeff_transform_mem {R : Type*} [CommSemiring R] [Algebra R K]
    (B : Subalgebra R K) (w : σ → τ → ℤ) (hc : ∀ i, c i ∈ B) (hf : ∀ a, f.coeff a ∈ B)
    (d : (τ ⊕ σ) →₀ ℕ) : (transform w c f).coeff d ∈ B := by
  rw [transform, coeff_sum]
  apply B.sum_mem
  intro a _
  rw [coeff_monomial]
  split
  · exact B.mul_mem (hf a) (B.prod_mem fun i _ => B.pow_mem (hc i) _)
  · exact B.zero_mem

variable [Field L] {U : τ → L}

private theorem prod_left (w : σ → τ → ℤ) (hU : ∀ j, U j ≠ 0)
    {a : σ →₀ ℕ} (ha : a ∈ f.support) :
    (∏ j, U j ^ exponent w f a (.inl j)) =
      (∏ j, U j ^ offset w f j) * ∏ i, (∏ j, U j ^ (-w i j)) ^ a i := by
  simp only [← Finset.prod_pow]
  rw [Finset.prod_comm, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have hprod (s : Finset σ) :
      (∏ i ∈ s, (U j ^ (-w i j)) ^ a i) = U j ^ (-(∑ i ∈ s, w i j * (a i : ℤ))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, sum_insert hi, neg_add, zpow_add₀ (hU j), ih, ← neg_mul, zpow_mul,
        zpow_natCast]
  rw [hprod, ← zpow_add₀ (hU j), ← sub_eq_add_neg, ← rowSum, ← exponent_left w ha, zpow_natCast]

/-- Evaluation at a point where all the U coordinates are nonzero. -/
theorem aeval_transform [Algebra K L] (w : σ → τ → ℤ) (c : σ → K) (f : MvPolynomial σ K)
    (hU : ∀ j, U j ≠ 0) (V : σ → L) :
    aeval (Sum.elim U V) (transform w c f) =
      (∏ j, U j ^ offset w f j) *
        aeval (fun i => algebraMap K L (c i) * (∏ j, U j ^ (-w i j)) * V i) f := by
  rw [transform, map_sum]
  conv_rhs => rhs; rw [f.as_sum, map_sum]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, exponent_right, map_mul, map_prod, map_pow,
    mul_pow, prod_mul_distrib]
  rw [prod_left w hU ha]
  ring

/-- The same identity in the coefficient field. -/
theorem eval_transform (w : σ → τ → ℤ) (c : σ → K) (f : MvPolynomial σ K)
    {U : τ → K} (hU : ∀ j, U j ≠ 0) (V : σ → K) :
    eval (Sum.elim U V) (transform w c f) =
      (∏ j, U j ^ offset w f j) *
        eval (fun i => c i * (∏ j, U j ^ (-w i j)) * V i) f :=
  aeval_transform w c f hU V

end FloorRigidity.GcdTransform
