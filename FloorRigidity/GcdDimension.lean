module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # The rational dimension estimate of Theorem 3.2

The kernel projection can be chosen explicitly. If u f + v g = 0, then
u = g h. Record the coefficients of u at the leading monomial of g times
each allowed monomial of h. The leading monomial of the product proves
injectivity. These coordinates belong to the original coefficient space B,
even though h itself need not have coefficients in B. -/

@[expose] public section

noncomputable section
namespace FloorRigidity.GcdDimension

open Finset MvPolynomial Module
open scoped Classical


variable {σ K : Type*} [Finite σ] [Field K] [Algebra ℚ K] {D : ℕ}

def exponents (σ : Type*) [Finite σ] (D : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le D).toFinset

theorem mem_exponents {a : σ →₀ ℕ} : a ∈ exponents σ D ↔ a.degree ≤ D :=
  Set.Finite.mem_toFinset _

def count (σ : Type*) [Finite σ] (D : ℕ) := (exponents σ D).card

/-- Identify a finite array of coefficients in B with its polynomial over K. -/
def polynomial (σ : Type*) [Finite σ] (B : Submodule ℚ K) (D : ℕ) :
    (exponents σ D → B) →ₗ[ℚ] MvPolynomial σ K :=
  AddMonoidHom.toRatLinearMap {
    toFun := fun c ↦ ∑ a : exponents σ D, monomial a.val (c a : K)
    map_zero' := by simp
    map_add' := by intro c d; simp [sum_add_distrib] }

variable {B : Submodule ℚ K} {f g : MvPolynomial σ K}

theorem polynomial_apply (c : exponents σ D → B) :
    polynomial σ B D c = ∑ a : exponents σ D, monomial a.val (c a : K) := rfl

theorem coeff_polynomial (c : exponents σ D → B) (a : exponents σ D) :
    (polynomial σ B D c).coeff a.val = (c a : K) := by
  simp [polynomial_apply, coeff_monomial]

theorem polynomial_injective : Function.Injective (polynomial σ B D) := by
  intro c d h
  funext a
  apply Subtype.ext
  rw [← coeff_polynomial, ← coeff_polynomial, h]

theorem polynomial_totalDegree (c : exponents σ D → B) :
    (polynomial σ B D c).totalDegree ≤ D := by
  rw [polynomial_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ ↦ ?_)
  exact (totalDegree_monomial_le _ _).trans (mem_exponents.mp a.property)

abbrev Domain (B : Submodule ℚ K) (f g : MvPolynomial σ K) (D : ℕ) :=
  (exponents σ (D - f.totalDegree) → B) × (exponents σ (D - g.totalDegree) → B)

/-- The map (u,v) ↦ uf + vg with the degree and coefficient restrictions
of the GCD argument. Its range is W. -/
def combine (B : Submodule ℚ K) (f g : MvPolynomial σ K) (D : ℕ) :
    Domain B f g D →ₗ[ℚ] MvPolynomial σ K :=
  AddMonoidHom.toRatLinearMap {
    toFun := fun c ↦ polynomial σ B _ c.1 * f + polynomial σ B _ c.2 * g
    map_zero' := by simp
    map_add' := by intro c d; simp [add_mul]; abel }

theorem combine_apply (c : Domain B f g D) :
    combine B f g D c = polynomial σ B _ c.1 * f + polynomial σ B _ c.2 * g := rfl

abbrev space (B : Submodule ℚ K) (f g : MvPolynomial σ K) (D : ℕ) :=
  (combine B f g D).range

theorem totalDegree_le_of_mem_space (hD : f.totalDegree + g.totalDegree ≤ D)
    {P : MvPolynomial σ K} (h : P ∈ space B f g D) : P.totalDegree ≤ D := by
  obtain ⟨c, rfl⟩ := h
  rw [combine_apply]
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_)
  · have := polynomial_totalDegree c.1
    omega
  · have := polynomial_totalDegree c.2
    omega

omit [Finite σ] [Algebra ℚ K] in
/-- The relation in K[X] is a multiple of (g,-f). -/
theorem syzygy (hg : g ≠ 0) (hfg : IsRelPrime f g)
    {u v : MvPolynomial σ K} (hz : u * f + v * g = 0) :
    ∃ h : MvPolynomial σ K, u = g * h ∧ v = -(f * h) := by
  have hd : g ∣ u * f := by
    rw [eq_neg_of_add_eq_zero_left hz]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  obtain ⟨h, rfl⟩ := hfg.symm.dvd_of_dvd_mul_right hd
  refine ⟨h, rfl, mul_right_cancel₀ hg ?_⟩
  rw [eq_neg_of_add_eq_zero_right hz]
  ring

def translated (o : MonomialOrder σ) (hg : g ≠ 0) (hD : f.totalDegree + g.totalDegree ≤ D)
    (a : exponents σ (D - f.totalDegree - g.totalDegree)) :
    exponents σ (D - f.totalDegree) :=
  ⟨o.degree g + a.val, mem_exponents.mpr (by
    rw [map_add]
    have h₁ : (o.degree g).degree ≤ g.totalDegree := le_totalDegree (o.degree_mem_support hg)
    have h₂ := mem_exponents.mp a.property
    omega)⟩

/-- Select exactly N_(D-d-e) coordinates of the first multiplier. -/
def projection (B : Submodule ℚ K) (o : MonomialOrder σ) (hg : g ≠ 0)
    (hD : f.totalDegree + g.totalDegree ≤ D) :
    (combine B f g D).ker →ₗ[ℚ] (exponents σ (D - f.totalDegree - g.totalDegree) → B) where
  toFun c a := c.val.1 (translated o hg hD a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem projection_injective (B : Submodule ℚ K) (o : MonomialOrder σ) (hg : g ≠ 0)
    (hfg : IsRelPrime f g) (hD : f.totalDegree + g.totalDegree ≤ D) :
    Function.Injective (projection B o hg hD) := by
  suffices hz : ∀ c, projection B o hg hD c = 0 → c = 0 by
    intro c d h
    exact sub_eq_zero.mp (hz (c - d) (funext fun a ↦ sub_eq_zero.mpr (congrFun h a)))
  intro c hc
  have he := LinearMap.mem_ker.mp c.property
  rw [combine_apply] at he
  obtain ⟨h, hu, hv⟩ := syzygy hg hfg he
  have hz : h = 0 := by
    by_contra hn
    have hd := polynomial_totalDegree c.val.1
    rw [hu, totalDegree_mul_of_isDomain hg hn] at hd
    have hh : (o.degree h).degree ≤ h.totalDegree := le_totalDegree (o.degree_mem_support hn)
    let a : exponents σ (D - f.totalDegree - g.totalDegree) :=
      ⟨o.degree h, mem_exponents.mpr (by omega)⟩
    have hcoeff : (polynomial σ B _ c.val.1).coeff (o.degree g + o.degree h) = 0 := by
      change (polynomial σ B _ c.val.1).coeff (translated o hg hD a).val = 0
      rw [coeff_polynomial]
      exact congrArg Subtype.val (congrFun hc a)
    rw [hu, ← o.degree_mul hg hn] at hcoeff
    exact (mem_support_iff.mp (o.degree_mem_support (mul_ne_zero hg hn))) hcoeff
  rw [hz, mul_zero] at hu
  rw [hz, mul_zero, neg_zero] at hv
  apply Subtype.ext
  exact Prod.ext (polynomial_injective (hu.trans (map_zero _).symm))
    (polynomial_injective (hv.trans (map_zero _).symm))



theorem finrank_coefficients (σ : Type*) [Finite σ] (B : Submodule ℚ K)
    [FiniteDimensional ℚ B] (D : ℕ) :
    finrank ℚ (exponents σ D → B) = finrank ℚ B * count σ D := by
  simp [Module.finrank_pi_fintype, count, mul_comm]

theorem finrank_kernel_le (B : Submodule ℚ K) [FiniteDimensional ℚ B]
    (hg : g ≠ 0) (hfg : IsRelPrime f g) (hD : f.totalDegree + g.totalDegree ≤ D) :
    finrank ℚ (combine B f g D).ker ≤
      finrank ℚ B * count σ (D - f.totalDegree - g.totalDegree) := by
  cases exists_wellFoundedGT σ
  rw [← finrank_coefficients]
  exact LinearMap.finrank_le_finrank_of_injective
    (projection_injective B MonomialOrder.lex hg hfg hD)

/-- Rational dimension of the polynomial space in Theorem 3.2. -/
theorem finrank_space_ge (B : Submodule ℚ K) [FiniteDimensional ℚ B]
    (hg : g ≠ 0) (hfg : IsRelPrime f g) (hD : f.totalDegree + g.totalDegree ≤ D) :
    finrank ℚ B * (count σ (D - f.totalDegree) + count σ (D - g.totalDegree) -
      count σ (D - f.totalDegree - g.totalDegree)) ≤ finrank ℚ (space B f g D) := by
  have hk := finrank_kernel_le B hg hfg hD
  have he := (combine B f g D).finrank_range_add_finrank_ker
  rw [finrank_prod, finrank_coefficients, finrank_coefficients] at he
  rw [Nat.mul_sub, Nat.mul_add, space]
  omega

abbrev Labels (ι : Type*) (f g : MvPolynomial σ K) (D : ℕ) :=
  (Σ _ : exponents σ (D - f.totalDegree), ι) ⊕
  (Σ _ : exponents σ (D - g.totalDegree), ι)

variable {ι : Type*}

/-- A concrete family of generators: each polynomial is multiplied by
one monomial and one basis coefficient. -/
def generators (b : Basis ι ℚ B) (f g : MvPolynomial σ K) (D : ℕ) :
    Labels ι f g D → MvPolynomial σ K
  | .inl ⟨a, j⟩ => monomial a.val (b j : K) * f
  | .inr ⟨a, j⟩ => monomial a.val (b j : K) * g

theorem polynomial_single (a : exponents σ D) (t : B) :
    polynomial σ B D (Pi.single a t) = monomial a.val (t : K) := by
  rw [polynomial_apply, Finset.sum_eq_single_of_mem a (mem_univ a)]
  · rw [Pi.single_eq_same]
  intro i _ hi
  simp [hi]

theorem span_generators (b : Basis ι ℚ B) (f g : MvPolynomial σ K) (D : ℕ) :
    Submodule.span ℚ (Set.range (generators b f g D)) = space B f g D := by
  let a := Pi.basis fun _ : exponents σ (D - f.totalDegree) ↦ b
  let c := Pi.basis fun _ : exponents σ (D - g.totalDegree) ↦ b
  have he : generators b f g D = combine B f g D ∘ a.prod c := by
    funext x
    rcases x with (⟨i,j⟩ | ⟨i,j⟩)
    · simp only [Function.comp_apply, combine_apply, Basis.prod_apply_inl_fst,
        Basis.prod_apply_inl_snd, map_zero, zero_mul, add_zero, a, Pi.basis_apply,
        polynomial_single, generators]
    · simp only [Function.comp_apply, combine_apply, Basis.prod_apply_inr_fst,
        Basis.prod_apply_inr_snd, map_zero, zero_mul, zero_add, c, Pi.basis_apply,
        polynomial_single, generators]
  rw [he, Set.range_comp, Submodule.span_image, (a.prod c).span_eq, Submodule.map_top]

theorem finrank_span_generators_ge [FiniteDimensional ℚ B] (b : Basis ι ℚ B)
    (hg : g ≠ 0) (hfg : IsRelPrime f g) (hD : f.totalDegree + g.totalDegree ≤ D) :
    finrank ℚ B * (count σ (D - f.totalDegree) + count σ (D - g.totalDegree) -
      count σ (D - f.totalDegree - g.totalDegree)) ≤
      finrank ℚ (Submodule.span ℚ (Set.range (generators b f g D))) := by
  rw [span_generators]
  exact finrank_space_ge B hg hfg hD

end FloorRigidity.GcdDimension
