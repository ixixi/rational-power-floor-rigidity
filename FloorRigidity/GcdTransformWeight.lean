module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Algebra.Order.Monoid.Prod

/-! An integer grading of a polynomial need not give a monomial well-order.
For a finite support, refining the weight lexicographically suffices to show
that the weights of the extreme terms add under multiplication. Consequently
each factor of a homogeneous nonzero polynomial is homogeneous. -/

@[expose] public section
noncomputable section
namespace FloorRigidity.GcdTransform

open Finset MvPolynomial
open scoped Classical

variable {K ι : Type*} [Field K] [Fintype ι]

private abbrev OrderKey (ι : Type*) [Fintype ι] :=
  ℤ ×ₗ Lex (Fin (Fintype.card ι) → ℤ)

private def orderKey (d : (ι →₀ ℕ) → ℤ) (a : ι →₀ ℕ) : OrderKey ι :=
  toLex (d a, toLex fun i => (a ((Fintype.equivFin ι).symm i) : ℤ))

private theorem orderKey_injective (d : (ι →₀ ℕ) → ℤ) : Function.Injective (orderKey d) := by
  intro a b h
  have he := toLex.injective (congrArg Prod.snd (toLex.injective h))
  ext j
  obtain ⟨i, rfl⟩ := (Fintype.equivFin ι).symm.surjective j
  exact Int.ofNat_injective (congrFun he i)

private theorem orderKey_add {d : (ι →₀ ℕ) → ℤ} (hd : ∀ a b, d (a + b) = d a + d b)
    (a b : ι →₀ ℕ) : orderKey d (a + b) = orderKey d a + orderKey d b := by
  unfold orderKey
  rw [← toLex_add]
  apply toLex.injective
  refine Prod.ext (hd a b) ?_
  change toLex _ = toLex _ + toLex _
  rw [← toLex_add]
  apply congrArg toLex
  funext i
  simp

variable {p q : MvPolynomial ι K} {d : (ι →₀ ℕ) → ℤ} {D : ℤ}

private theorem max_sum_mem (hd : ∀ a b, d (a + b) = d a + d b)
    {a b : ι →₀ ℕ} (ha : a ∈ p.support) (hb : b ∈ q.support)
    (hmax : ∀ i ∈ p.support, orderKey d i ≤ orderKey d a)
    (hmax' : ∀ j ∈ q.support, orderKey d j ≤ orderKey d b) :
    a + b ∈ (p * q).support := by
  rw [mem_support_iff, coeff_mul, sum_eq_single_of_mem (a,b) (mem_antidiagonal.mpr rfl)]
  · exact mul_ne_zero (mem_support_iff.mp ha) (mem_support_iff.mp hb)
  rintro ⟨i,j⟩ hij hne
  have he : i + j = a + b := mem_antidiagonal.mp hij
  change p.coeff i * q.coeff j = 0
  by_contra hn
  have hi := mem_support_iff.mpr (left_ne_zero_of_mul hn)
  have hj := mem_support_iff.mpr (right_ne_zero_of_mul hn)
  have hia : i ≠ a := by
    rintro rfl
    exact hne (Prod.ext rfl (add_left_cancel he))
  have ht := add_lt_add_of_lt_of_le
    (lt_of_le_of_ne (hmax i hi) ((orderKey_injective d).ne hia)) (hmax' j hj)
  rw [← orderKey_add hd, ← orderKey_add hd, he] at ht
  exact lt_irrefl _ ht

private theorem weight_le_of_product (hd : ∀ a b, d (a + b) = d a + d b)
    (hu : ∀ e ∈ (p * q).support, d e = D)
    {i j : ι →₀ ℕ} (hi : i ∈ p.support) (hj : j ∈ q.support) :
    d i + d j ≤ D := by
  obtain ⟨a,ha,hm⟩ := p.support.exists_max_image (orderKey d) ⟨i,hi⟩
  obtain ⟨b,hb,hn⟩ := q.support.exists_max_image (orderKey d) ⟨j,hj⟩
  rw [← hu _ (max_sum_mem hd ha hb hm hn), hd]
  exact add_le_add (Prod.Lex.monotone_fst _ _ (hm _ hi))
    (Prod.Lex.monotone_fst _ _ (hn _ hj))

/-- Any divisor of a nonzero polynomial homogeneous for an additive integer
weight is homogeneous for that same grading, including signed weights. -/
theorem homogeneous_factor (hd : ∀ a b, d (a + b) = d a + d b)
    (hp : p ≠ 0) (hu : ∀ e ∈ p.support, d e = D) (h : q ∣ p)
    {a b : ι →₀ ℕ} (ha : a ∈ q.support) (hb : b ∈ q.support) : d a = d b := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨j,hj⟩ := support_nonempty.mpr (right_ne_zero_of_mul hp)
  have he (i) (hi : i ∈ q.support) : d i + d j = D := by
    refine le_antisymm (weight_le_of_product hd hu hi hj) ?_
    have h := weight_le_of_product (d := fun a => -d a) (D := -D)
      (fun u v => by rw [hd, neg_add]) (fun e he => congrArg Neg.neg (hu e he)) hi hj
    simpa only [← neg_add, neg_le_neg_iff] using h
  exact add_right_cancel ((he _ ha).trans (he _ hb).symm)

end FloorRigidity.GcdTransform
