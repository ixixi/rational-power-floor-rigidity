module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! The finite linear algebra in the separation of scales argument.
The two column lists can have repeated or zero columns. We therefore work
with sets of indices throughout, in a possibly infinite-dimensional space. -/

@[expose] public section

namespace FloorRigidity.Filtration

open Finset Submodule

variable {ι V : Type*} [AddCommGroup V] [Module ℚ V]
variable {v w : ι → V} {B C F : Finset ι} {D : ι → ℝ}

/-- A basis of the column space extracted from the given list. -/
structure Extracted (v : ι → V) (B : Finset ι) : Prop where
  indep : LinearIndepOn ℚ v (B : Set ι)
  spans : span ℚ (v '' (B : Set ι)) = span ℚ (Set.range v)

/-- The filtration on the column space, indexed by the upper weight cutoff. -/
noncomputable def lowerSpan (v : ι → V) (D : ι → ℝ) (d : ℝ) : Submodule ℚ V :=
  span ℚ (v '' {i | D i ≤ d})

/-- A basis minimizing the sum of the weights. -/
structure Minimizing (v : ι → V) (D : ι → ℝ) (B : Finset ι) : Prop extends Extracted v B where
  minimal : ∀ C, Extracted v C → ∑ i ∈ B, D i ≤ ∑ i ∈ C, D i

theorem exists_extracted [Finite ι] (v : ι → V) : ∃ B, Extracted v B := by
  classical
  obtain ⟨s, _, _, hs, hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ v) (Set.empty_subset (Set.univ : Set ι))
  rw [Set.image_univ] at hs
  refine ⟨(Set.toFinite s).toFinset, ?_⟩
  constructor <;> rw [Set.Finite.coe_toFinset]
  · exact hi
  · exact le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr hs)

theorem exists_minimizing [Fintype ι] (v : ι → V) (D : ι → ℝ) :
    ∃ B, Minimizing v D B := by
  classical
  obtain ⟨s, hs⟩ := exists_extracted v
  let bases := univ.filter (Extracted v)
  obtain ⟨B, hB, hmin⟩ := bases.exists_min_image (fun B ↦ ∑ i ∈ B, D i)
    ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
  exact ⟨B, (mem_filter.mp hB).2, fun C hC ↦ hmin C (mem_filter.mpr ⟨mem_univ _, hC⟩)⟩

theorem Extracted.mem_span (hB : Extracted v B) (i : ι) :
    v i ∈ span ℚ (v '' (B : Set ι)) := by
  rw [hB.spans]
  exact subset_span (Set.mem_range_self _)

private theorem span_insert_erase [DecidableEq ι] {j : ι} (hj : j ∈ B) :
    span ℚ (insert (v j) (v '' (↑(B.erase j) : Set ι))) = span ℚ (v '' (B : Set ι)) := by
  rw [← Set.image_insert_eq, ← Finset.coe_insert, insert_erase hj]

/-- If removing a basis index prevents representing column `i`, this index
can be exchanged for `i`. -/
theorem Extracted.exchange [DecidableEq ι] (hB : Extracted v B) {i j : ι} (hj : j ∈ B)
    (hi : v i ∉ span ℚ (v '' (↑(B.erase j) : Set ι))) :
    Extracted v (insert i (B.erase j)) := by
  have hj' := mem_span_insert_exchange (y := v j)
    (by rw [span_insert_erase hj]; exact hB.mem_span i) hi
  constructor
  · rw [Finset.coe_insert]
    exact (hB.indep.mono (coe_subset.mpr (erase_subset _ _))).insert hi
  · rw [Finset.coe_insert, Set.image_insert_eq]
    apply le_antisymm
    · rw [← Set.image_insert_eq]
      exact span_mono (Set.image_subset_range _ _)
    · rw [← hB.spans, ← span_insert_erase hj]
      exact span_le.mpr (Set.insert_subset_iff.mpr
        ⟨hj', fun _ hx ↦ subset_span (Set.mem_insert_of_mem _ hx)⟩)

/-- A column belongs to the span of those basis columns with which it can
be exchanged. A minimal support certifies all the required exchanges. -/
theorem Extracted.mem_span_filter [DecidableEq ι] (hB : Extracted v B) (i : ι)
    (p : ι → Prop) [DecidablePred p]
    (hp : ∀ j ∈ B, v i ∉ span ℚ (v '' (↑(B.erase j) : Set ι)) → p j) :
    v i ∈ span ℚ (v '' (↑(B.filter p) : Set ι)) := by
  classical
  let supports := B.powerset.filter fun S : Finset ι ↦ v i ∈ span ℚ (v '' (S : Set ι))
  obtain ⟨S, hS, hmin⟩ := supports.exists_min_image Finset.card
    ⟨B, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hB.mem_span i⟩⟩
  obtain ⟨hsub, hmem⟩ := mem_filter.mp hS
  replace hsub := mem_powerset.mp hsub
  refine span_mono (Set.image_mono ?_) hmem
  intro j hj
  have hjB := hsub hj
  have hsmall : v i ∉ span ℚ (v '' (↑(S.erase j) : Set ι)) := by
    intro h
    exact (card_lt_card (erase_ssubset hj)).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset j S).trans hsub), h⟩))
  have hlarge : v i ∉ span ℚ (v '' (↑(B.erase j) : Set ι)) := by
    intro h
    have hj' := mem_span_insert_exchange (y := v j)
      (by rw [span_insert_erase hj]; exact hmem) hsmall
    apply hB.indep.notMem_span hjB
    rw [← Finset.coe_erase]
    refine span_le.mpr (Set.insert_subset_iff.mpr ⟨h, ?_⟩) hj'
    exact fun _ hx ↦ subset_span ((Set.image_mono
      (coe_subset.mpr (erase_subset_erase j hsub))) hx)
  exact mem_filter.mpr ⟨hjB, hp j hjB hlarge⟩

/-- Comparing the weights of two bases related by an exchange cancels
all common columns. -/
theorem Extracted.exchange_weight [DecidableEq ι] (hB : Extracted v B) {i j : ι} (hj : j ∈ B)
    (hi : v i ∉ span ℚ (v '' (↑(B.erase j) : Set ι))) (D : ι → ℝ) :
    ∃ C, Extracted v C ∧ (∑ k ∈ C, D k) + D j = (∑ k ∈ B, D k) + D i := by
  refine ⟨_, hB.exchange hj hi, ?_⟩
  have hi' : i ∉ B.erase j := fun h ↦ hi (subset_span (Set.mem_image_of_mem v h))
  rw [sum_insert hi', add_assoc, sum_erase_add _ _ hj, add_comm]

/-- At every cutoff, the part of a minimizing basis below the cutoff spans
the entire filtered piece. Otherwise an exchange would lower its weight. -/
theorem Minimizing.lowerSpan_le (hB : Minimizing v D B) (d : ℝ) :
    lowerSpan v D d ≤ span ℚ (v '' (↑(B.filter fun i ↦ D i ≤ d) : Set ι)) := by
  classical
  apply span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  refine hB.toExtracted.mem_span_filter i _ fun j hj h ↦ ?_
  obtain ⟨C, hC, he⟩ := hB.toExtracted.exchange_weight hj h D
  change D i ≤ d at hi
  linarith only [hi, he, hB.minimal C hC]

/-- Equality of the cutoffs gives equality of the cardinalities of all
lower parts of two minimizing bases. We use open and closed cuts. -/
private theorem Minimizing.span_filter_le
    (hfil : ∀ d, lowerSpan v D d = lowerSpan w D d) (hF : Minimizing w D F)
    (B : Finset ι) (p : ℝ → Prop) [DecidablePred p]
    (hp : ∀ {x y}, x ≤ y → p y → p x) :
    span ℚ (v '' (↑(B.filter fun i ↦ p (D i)) : Set ι)) ≤
      span ℚ (w '' (↑(F.filter fun i ↦ p (D i)) : Set ι)) := by
  apply span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  have h : v i ∈ lowerSpan v D (D i) := subset_span (Set.mem_image_of_mem v (le_refl (D i)))
  rw [hfil] at h
  refine span_mono (Set.image_mono ?_) (hF.lowerSpan_le _ h)
  intro j hj
  obtain ⟨hjF, hjD⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hjF, hp hjD (mem_filter.mp hi).2⟩

theorem Extracted.finrank_span (hB : Extracted v B) (hC : C ⊆ B) :
    Module.finrank ℚ (span ℚ (v '' (C : Set ι))) = C.card := by
  rw [Set.image_eq_range, finrank_span_eq_card (hB.indep.mono (coe_subset.mpr hC))]
  exact Fintype.card_coe C

theorem Minimizing.card_filter_eq (hB : Minimizing v D B) (hF : Minimizing w D F)
    (hfil : ∀ d, lowerSpan v D d = lowerSpan w D d)
    (p : ℝ → Prop) [DecidablePred p] (hp : ∀ {x y}, x ≤ y → p y → p x) :
    (B.filter fun i ↦ p (D i)).card = (F.filter fun i ↦ p (D i)).card := by
  have hspan := le_antisymm (hF.span_filter_le hfil B p hp)
    (hB.span_filter_le (fun d ↦ (hfil d).symm) F p hp)
  rw [← hB.toExtracted.finrank_span (filter_subset _ _),
    ← hF.toExtracted.finrank_span (filter_subset _ _), hspan]

private theorem card_le_cut_eq (B : Finset ι) (D : ι → ℝ) (d : ℝ) :
    (B.filter fun i ↦ D i < d).card + (B.filter fun i ↦ D i = d).card =
      (B.filter fun i ↦ D i ≤ d).card := by
  have h := card_filter_add_card_filter_not (s := B.filter fun i ↦ D i ≤ d)
    (fun i ↦ D i < d)
  rw [filter_filter, filter_filter] at h
  simpa only [and_iff_right_of_imp (show ∀ {x : ℝ}, x < d → x ≤ d from fun h ↦ h.le),
    not_lt, le_antisymm_iff.symm] using h

/-- The two bases have exactly the same multiplicity at each weight. -/
theorem Minimizing.card_weight_eq (hB : Minimizing v D B) (hF : Minimizing w D F)
    (hfil : ∀ d, lowerSpan v D d = lowerSpan w D d) (d : ℝ) :
    (B.filter fun i ↦ D i = d).card = (F.filter fun i ↦ D i = d).card := by
  have hlt := hB.card_filter_eq hF hfil (· < d) (fun h₁ h₂ ↦ lt_of_le_of_lt h₁ h₂)
  have hle := hB.card_filter_eq hF hfil (· ≤ d) (fun h₁ h₂ ↦ h₁.trans h₂)
  rw [← card_le_cut_eq, ← card_le_cut_eq, hlt] at hle
  exact Nat.add_left_cancel hle

/-- The minimum weight of an extracted basis depends only on the filtered
column space. -/
theorem Minimizing.sum_eq [Fintype ι] (hB : Minimizing v D B) (hF : Minimizing w D F)
    (hfil : ∀ d, lowerSpan v D d = lowerSpan w D d) :
    ∑ i ∈ B, D i = ∑ i ∈ F, D i := by
  have hsum (C : Finset ι) : ∑ i ∈ C, D i =
      ∑ d ∈ univ.image D, (C.filter fun i ↦ D i = d).card • d := by
    have h := sum_fiberwise_of_maps_to' (s := C) (t := univ.image D)
      (g := D) (fun i _ ↦ mem_image_of_mem D (mem_univ i)) id
    simpa only [id_eq, Finset.sum_const] using h.symm
  rw [hsum, hsum]
  exact sum_congr rfl fun d _ ↦ by rw [hB.card_weight_eq hF hfil]

/-- The height comparison after division by the scale, with
`a = log A` and `b = log b₀` for the denominator `b₀` of `A`. -/
def Comparison (v w : ι → V) (D : ι → ℝ) (a b : ℝ) : Prop :=
  ∀ B C F, Extracted v B → Extracted v C → Extracted w F →
    0 ≤ (∑ i ∈ B, D i) * (a + b) - (∑ i ∈ C, D i) * b - (∑ i ∈ F, D i) * a

variable [Fintype ι] {a b : ℝ}

/-- All bases of either list have the same weight. Taking the minimum on
each side suffices, since the comparison holds for every extracted basis. -/
theorem equal_weights_of_comparison (ha : 0 < a) (hb : 0 < b)
    (hfil : ∀ d, lowerSpan v D d = lowerSpan w D d)
    (hcmp : Comparison v w D a b) :
    ∃ L : ℝ, (∀ C, Extracted v C → ∑ i ∈ C, D i = L) ∧
      (∀ F, Extracted w F → ∑ i ∈ F, D i = L) := by
  obtain ⟨B, hB⟩ := exists_minimizing v D
  obtain ⟨F, hF⟩ := exists_minimizing w D
  have he := hB.sum_eq hF hfil
  refine ⟨∑ i ∈ B, D i, ?_, ?_⟩
  · intro C hC
    have h := hcmp B C F hB.toExtracted hC hF.toExtracted
    rw [← he] at h
    refine le_antisymm ((mul_le_mul_iff_left₀ hb).mp ?_) (hB.minimal C hC)
    linarith only [h]
  · intro C hC
    have h := hcmp B B C hB.toExtracted hB.toExtracted hC
    refine le_antisymm ((mul_le_mul_iff_left₀ ha).mp ?_) (he.le.trans (hF.minimal C hC))
    linarith only [h]

/-- Every rational relation restricts to a relation in each weight. -/
def Splits (v : ι → V) (D : ι → ℝ) : Prop :=
  ∀ c : ι → ℚ, (∑ i, c i • v i) = 0 → ∀ d : ℝ, (∑ i with D i = d, c i • v i) = 0

/-- If the weight of a basis is constant, any column is spanned by basis
columns of its own weight. Hence the relations split weight by weight. -/
theorem splits_of_equal_weights {L : ℝ} (he : ∀ C, Extracted v C → ∑ i ∈ C, D i = L) :
    Splits v D := by
  classical
  obtain ⟨B, hB⟩ := exists_extracted v
  intro c hc d
  have hsum (p : ℝ → Prop) [DecidablePred p] :
      (∑ i with p (D i), c i • v i) ∈
        span ℚ (v '' (↑(B.filter fun i ↦ p (D i)) : Set ι)) := by
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.smul_mem
    refine hB.mem_span_filter i _ fun j hj h ↦ ?_
    obtain ⟨C, hC, hex⟩ := hB.exchange_weight hj h D
    rw [he C hC, he B hB] at hex
    rw [add_left_cancel hex]
    exact (mem_filter.mp hi).2
  let s := (↑(B.filter fun i ↦ D i = d) : Set ι)
  let t := (↑(B.filter fun i ↦ ¬ D i = d) : Set ι)
  have hst : Disjoint s t := Set.disjoint_left.mpr fun _ hs ht ↦
    (mem_filter.mp ht).2 (mem_filter.mp hs).2
  have hi : LinearIndepOn ℚ v (s ∪ t) := hB.indep.mono fun _ h ↦
    h.elim (fun h ↦ (mem_filter.mp h).1) (fun h ↦ (mem_filter.mp h).1)
  have hd := ((linearIndepOn_union_iff hst).mp hi).2.2
  apply Submodule.disjoint_def.mp hd _ (hsum (· = d))
  have hs := (sum_filter_add_sum_filter_not univ (fun i ↦ D i = d)
    (fun i ↦ c i • v i)).trans hc
  rw [eq_neg_of_add_eq_zero_left hs]
  exact neg_mem (hsum (fun x ↦ ¬ x = d))

/-- The finite linear algebra step of Theorem 2.2 for both column lists. -/
theorem splits_of_comparison (ha : 0 < a) (hb : 0 < b)
    (hfil : ∀ d, lowerSpan v D d = lowerSpan w D d)
    (hcmp : Comparison v w D a b) :
    Splits v D ∧ Splits w D := by
  obtain ⟨_, hv, hw⟩ := equal_weights_of_comparison ha hb hfil hcmp
  exact ⟨splits_of_equal_weights hv, splits_of_equal_weights hw⟩

/-- Pointwise projection onto one weight preserves the kernel. -/
theorem Splits.project (h : Splits v D) {c : ι → ℚ} (hc : (∑ i, c i • v i) = 0) (d : ℝ) :
    (∑ i, (if D i = d then c i else 0) • v i) = 0 := by
  simpa only [Finset.sum_filter, ite_smul, zero_smul] using h c hc d

/-- More generally, any rational function of the weight acting diagonally
on the coefficients preserves the space of relations. -/
theorem Splits.reweight (h : Splits v D) {c : ι → ℚ} (hc : (∑ i, c i • v i) = 0)
    (g : ℝ → ℚ) : (∑ i, (g (D i) * c i) • v i) = 0 := by
  rw [← sum_fiberwise_of_maps_to (t := univ.image D) (g := D)
    (fun i _ ↦ mem_image_of_mem D (mem_univ i))]
  apply Finset.sum_eq_zero
  intro d _
  calc
    _ = g d • ∑ i with D i = d, c i • v i := by
      rw [Finset.smul_sum]
      exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2, mul_smul]
    _ = 0 := by rw [h c hc d, smul_zero]

end FloorRigidity.Filtration
