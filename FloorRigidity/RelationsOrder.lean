module

public import FloorRigidity.RelationsWeights
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Algebra.Order.Monoid.Prod

/-! # Leading exponents for possibly negative weights

Only finite supports are compared. No well-order assumption is needed.
Lexicographic tie breaking makes every leading exponent unique and is
compatible with multiplying all terms by the same monomial. -/

@[expose] public section

noncomputable section
namespace FloorRigidity.Relation

open Finset MvPolynomial
open scoped Pointwise

abbrev Vars (J : ℕ) := Option (Fin (J + 1))
abbrev Exp (J : ℕ) := Vars J →₀ ℕ
abbrev Key (J : ℕ) := ℝ ×ₗ Lex (Fin (J + 2) → ℤ)

variable {J s M D : ℕ} [Weights J] {p q : Form J} {a b : Exp J}

def key (w : Exp J → ℝ) (a : Exp J) : Key J :=
  toLex (w a, toLex (fun i ↦ (a (_root_.finSuccEquiv (J + 1) i) : ℤ)))

omit [Weights J] in
theorem key_injective (w : Exp J → ℝ) : Function.Injective (key w) := by
  intro a b h
  have he := toLex.injective (congrArg Prod.snd (toLex.injective h))
  ext j
  obtain ⟨i, rfl⟩ := (_root_.finSuccEquiv (J + 1)).surjective j
  exact Int.ofNat_injective (congrFun he i)

omit [Weights J] in
theorem key_add {w : Exp J → ℝ} (h : ∀ a b, w (a + b) = w a + w b) (a b : Exp J) :
    key w (a + b) = key w a + key w b := by
  unfold key
  rw [← toLex_add]
  apply toLex.injective
  refine Prod.ext (h a b) ?_
  change toLex _ = toLex _ + toLex _
  rw [← toLex_add]
  apply congrArg toLex
  funext i
  simp

def Leads (w : Exp J → ℝ) (p : Form J) (a : Exp J) : Prop :=
  a ∈ p.support ∧ ∀ b ∈ p.support, key w b ≤ key w a

variable {w : Exp J → ℝ}

omit [Weights J] in
theorem exists_leads (w : Exp J → ℝ) (hp : p ≠ 0) : ∃ a, Leads w p a := by
  obtain ⟨a, ha, h⟩ := p.support.exists_max_image (key w) (support_nonempty.mpr hp)
  exact ⟨a, ha, h⟩

omit [Weights J] in
theorem Leads.max (h : Leads w p a) (hb : b ∈ p.support) : w b ≤ w a :=
  Prod.Lex.monotone_fst _ _ (h.2 b hb)

omit [Weights J] in
theorem Leads.strict (h : Leads w p a) (hb : b ∈ p.support) (hne : b ≠ a) :
    key w b < key w a :=
  lt_of_le_of_ne (h.2 b hb) ((key_injective w).ne hne)

omit [Weights J] in
theorem Leads.add_mem (hw : ∀ a b, w (a + b) = w a + w b)
    (ha : Leads w p a) (hb : Leads w q b) : a + b ∈ (p * q).support := by
  rw [mem_support_iff, coeff_mul, sum_eq_single_of_mem (a, b) (mem_antidiagonal.mpr rfl)]
  · exact mul_ne_zero (mem_support_iff.mp ha.1) (mem_support_iff.mp hb.1)
  rintro ⟨i, j⟩ hij hne
  have he : i + j = a + b := mem_antidiagonal.mp hij
  change p.coeff i * q.coeff j = 0
  by_contra hn
  have hi := mem_support_iff.mpr (left_ne_zero_of_mul hn)
  have hj := mem_support_iff.mpr (right_ne_zero_of_mul hn)
  have hia : i ≠ a := by
    rintro rfl
    exact hne (Prod.ext rfl (add_left_cancel he))
  have ht := add_lt_add_of_lt_of_le (ha.strict hi hia) (hb.2 _ hj)
  rw [← key_add hw, ← key_add hw, he] at ht
  exact lt_irrefl _ ht

def wt (a : Exp J) : ℕ := monomialWeight (floorWeights J) a

theorem wt_add (a b : Exp J) : wt (a + b) = wt a + wt b := by
  simp only [wt, monomialWeight, Finsupp.add_apply, mul_add, sum_add_distrib]
  omega

def window (J M : ℕ) [Weights J] : Finset (Exp J) :=
  (monomialWindow (floorWeights J) M).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem window_card (J M : ℕ) [Weights J] : (window J M).card = monomialCount (floorWeights J) M :=
  card_map _

theorem mem_window : a ∈ window J M ↔ wt a ≤ M := by
  have hw : ∀ j, 0 < floorWeights J j := floorWeights_pos J
  simp only [window, mem_map, Equiv.toEmbedding_apply, Equiv.symm_apply_eq,
    exists_eq_right, mem_monomialWindow hw]
  rfl

def Fits (p : Form J) (M : ℕ) : Prop := ∀ a ∈ p.support, wt a ≤ M

theorem fits_relationDegree (G : Fin s → Form J) (i : Fin s) :
    Fits (G i) (relationDegree G) := by
  intro a ha
  exact le_trans (le_sup (f := fun ν : Exp J ↦ wt ν) ha)
    (le_sup (f := fun j ↦ (G j).support.sup wt) (mem_univ i))

/-- Any polynomial multiplier of a primitive generator fitting the large
window lies in the smaller window. -/
theorem multiplier_fits {G : Fin s → Form J} (hG : ∃ i, G i ≠ 0)
    (h : ∀ i, Fits (q * G i) M) : Fits q (M - relationDegree G) := by
  by_cases hq : q = 0
  · simp [Fits, hq]
  let w : Exp J → ℝ := fun a ↦ wt a
  have hw : ∀ a b, w (a + b) = w a + w b := by simp [w, wt_add]
  obtain ⟨a, ha⟩ := exists_leads w hq
  have hbound (i : Fin s) (hi : G i ≠ 0) :
      wt a + ((G i).support.sup wt) ≤ M := by
    obtain ⟨b, hb⟩ := exists_leads w hi
    have hle := h i (a + b) (Leads.add_mem hw ha hb)
    rw [wt_add] at hle
    apply le_trans _ hle
    exact Nat.add_le_add_left (Finset.sup_le_iff.mpr fun _ hm ↦ Nat.cast_le.mp (hb.max hm)) _
  obtain ⟨i, hi⟩ := hG
  have hle : wt a ≤ M := (Nat.le_add_right ..).trans (hbound i hi)
  have hd : relationDegree G ≤ M - wt a := by
    apply Finset.sup_le_iff.mpr
    intro j _
    by_cases hj : G j = 0
    · simp [hj]
    exact Nat.le_sub_of_add_le' (hbound j hj)
  intro b hb
  have hba : wt b ≤ wt a := Nat.cast_le.mp (ha.max hb)
  omega

end FloorRigidity.Relation
