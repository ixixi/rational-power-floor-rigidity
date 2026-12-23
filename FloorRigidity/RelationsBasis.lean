module

public import FloorRigidity.RelationsGerms

/-! # A basis of the quotient by a primitive relation

Remove the translates of one leading monomial. Independence follows from
the principal kernel and the leading term of a product. For spanning, if
any deleted column lay outside the span, choose the least offending
multiplier among the finite window and use its multiple of the relation. -/

@[expose] public section

noncomputable section
namespace FloorRigidity.Relation

open Finset Filter MvPolynomial Submodule Adelic Filtration
open scoped Pointwise Classical

variable {A : Base} {J M s D : ℕ} [Weights J] {F : Ultrafilter ℕ} {u : ℕ → Fin s → ℤ} {k : ℤ}
    {G : Fin s → Form J} {T : Set ℕ} {a : Exp J} {i : Fin s} {w : Exp J → ℝ}

def pivot (i : Fin s) (a : Exp J) : Exp J ↪ Label J s :=
  ⟨fun b ↦ (i, b + a), fun _ _ h ↦ add_right_cancel (congrArg Prod.snd h)⟩

def deleted (M D : ℕ) (i : Fin s) (a : Exp J) : Finset (Label J s) :=
  (window J (M - D)).map (pivot i a)

def kept (M D : ℕ) (i : Fin s) (a : Exp J) : Finset (Label J s) :=
  rows J s M \ deleted M D i a

theorem deleted_subset (hD : D ≤ M) (ha : wt a ≤ D) :
    deleted M D i a ⊆ rows J s M := by
  intro x hx
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hx
  apply mem_rows.mpr
  change wt (b + a) ≤ M
  rw [wt_add]
  have := mem_window.mp hb
  omega

theorem independent_kept (hF : F.toFilter ≤ atTop) (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hrel : GeneratesRelations A T u G) (hD : relationDegree G ≤ M)
    (hw : ∀ a b, w (a + b) = w a + w b) (ha : Leads w (shift J k (G i)) a) :
    LinearIndepOn ℚ (columns F (data A J M u k))
      (kept M (relationDegree G) i a : Set _) := by
  apply independent_of_zeros hF hT sdiff_subset
  intro P hP hzero hz
  obtain ⟨Q, hQ⟩ := hrel.2 _ hz
  have he (j : Fin s) : P j = shift J k Q * shift J k (G j) := by
    rw [← map_mul, ← hQ j, shift_cancel]
  suffices h : shift J k Q = 0 by simp [he, h]
  by_contra hn
  have hgn : ∃ j, G j ≠ 0 :=
    ⟨i, fun hh ↦ (support_nonempty.mp ⟨a, ha.1⟩) (by rw [hh, map_zero])⟩
  have hq : Fits Q (M - relationDegree G) := by
    apply multiplier_fits hgn
    intro j
    rw [← hQ j]
    exact (hP j).shifted _
  obtain ⟨b, hb⟩ := exists_leads w hn
  have hdel : (i,b + a) ∈ deleted M (relationDegree G) i a :=
    mem_map.mpr ⟨b, mem_window.mpr (hq.shifted k _ hb.1), rfl⟩
  have hmem : (i,b + a) ∈ rows J s M :=
    deleted_subset hD ((fits_relationDegree G i).shifted k _ ha.1) hdel
  have hno : (P i).coeff (b + a) = 0 := hzero _ hmem (fun hk ↦ (mem_sdiff.mp hk).2 hdel)
  rw [he] at hno
  exact mem_support_iff.mp (Leads.add_mem hw hb ha) hno

theorem shifted_relation_zero (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hrel : GeneratesRelations A T u G) (hD : relationDegree G ≤ M)
    (k : ℤ) {b : Exp J} (hb : b ∈ window J (M - relationDegree G)) :
    (∑ x ∈ rows J s M, ((monomial b 1 * shift J k (G x.1))).coeff x.2 •
      columns F (data A J M u k) x) = 0 := by
  let P := fun j ↦ monomial b 1 * shift J k (G j)
  have hp (j) : Fits (P j) M := by
    apply ((fits_monomial b 1).mul ((fits_relationDegree G j).shifted k)).mono
    have := mem_window.mp hb
    omega
  rw [rows_eq F A u k hp]
  apply Germ.coe_eq.mpr
  filter_upwards [hT] with m hm
  change weighted _ (u m) (original J (A.X m)) = 0
  let z := original J (A.X m)
  trans evalZ z (shift J (-k) (monomial b 1)) * weighted G (u m) z
  · simp only [P, weighted, map_mul, shift_add, neg_add_cancel, shift_zero, Finset.mul_sum]
    exact sum_congr rfl fun i _ ↦ by unfold z; ring
  · rw [hrel.1 m hm, mul_zero]

private theorem mem_of_pivot_relation {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    {U : Submodule ℚ V} {c : ι → ℤ} {z : ι → V} {t : Finset ι} {x : ι}
    (hx : x ∈ t) (hcx : c x ≠ 0) (hz : ∑ i ∈ t, c i • z i = 0)
    (hm : ∀ y ∈ t, y ≠ x → c y ≠ 0 → z y ∈ U) : z x ∈ U := by
  rw [← add_sum_erase _ _ hx, add_eq_zero_iff_eq_neg] at hz
  rw [← U.smul_mem_iff (by exact_mod_cast hcx : (c x : ℚ) ≠ 0),
    Int.cast_smul_eq_zsmul, hz]
  apply U.neg_mem
  apply U.sum_mem
  intro y hy
  obtain ⟨hne, hyt⟩ := mem_erase.mp hy
  by_cases h : c y = 0
  · rw [h, zero_smul]; exact U.zero_mem
  rw [← Int.cast_smul_eq_zsmul ℚ]
  exact U.smul_mem _ (hm y hyt hne h)

omit [Weights J] in
private theorem smaller_multiplier {p : Form J} {a b c : Exp J}
    (hw : ∀ a b, w (a + b) = w a + w b) (ha : Leads w p a)
    (hne : c + a ≠ b + a) (hc : (monomial b 1 * p).coeff (c + a) ≠ 0) :
    key w c < key w b := by
  have hm := support_mul _ _ (mem_support_iff.mpr hc)
  obtain ⟨d, hd, e, he, heq⟩ := Finset.mem_add.mp hm
  obtain rfl : d = b := mem_singleton.mp (support_monomial_subset hd)
  have hne' : e ≠ a := fun h ↦ hne (heq.symm.trans (congrArg (_ + ·) h))
  have h := add_lt_add_right (ha.strict he hne') (key w d)
  rw [← key_add hw, heq, key_add hw] at h
  exact lt_of_add_lt_add_right h

theorem spans_kept (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hrel : GeneratesRelations A T u G) (hD : relationDegree G ≤ M)
    (hw : ∀ a b, w (a + b) = w a + w b) (ha : Leads w (shift J k (G i)) a) :
    span ℚ (columns F (data A J M u k) '' (kept M (relationDegree G) i a : Set _)) =
      span ℚ (Set.range (columns F (data A J M u k))) := by
  let z := columns F (data A J M u k)
  let U := span ℚ (z '' (kept M (relationDegree G) i a : Set _))
  let bad := (window J (M - relationDegree G)).filter fun b ↦ z (i,b + a) ∉ U
  have kept_mem {x} (hx : x ∈ rows J s M) (hn : z x ∉ U) :
      x ∈ deleted M (relationDegree G) i a := by
    by_contra hh
    exact hn (subset_span (Set.mem_image_of_mem z (show x ∈ kept M (relationDegree G) i a
      from mem_sdiff.mpr ⟨hx, hh⟩)))
  apply le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr ?_)
  rintro _ ⟨x, rfl⟩
  change z x ∈ U
  by_contra hx
  have hx' : x ∈ rows J s M := by
    by_contra h
    exact hx (by unfold z; rw [columns_data_zero h]; exact U.zero_mem)
  obtain ⟨b', hb', rfl⟩ := mem_map.mp (kept_mem hx' hx)
  obtain ⟨b, hb, hmin⟩ := bad.exists_min_image (key w)
    ⟨b', mem_filter.mpr ⟨hb', hx⟩⟩
  obtain ⟨hbw, hbn⟩ := mem_filter.mp hb
  have hp : (i,b + a) ∈ rows J s M :=
    deleted_subset hD ((fits_relationDegree G i).shifted k _ ha.1) (mem_map.mpr ⟨b,hbw,rfl⟩)
  apply hbn
  let c := fun x : Label J s ↦ (monomial b 1 * shift J k (G x.1)).coeff x.2
  have hc : c (i,b + a) ≠ 0 := by
    simpa only [c, coeff_monomial_mul, one_mul] using mem_support_iff.mp ha.1
  apply mem_of_pivot_relation (c := c) hp hc (shifted_relation_zero hT hrel hD k hbw)
  intro y hy hne hn
  by_contra hy'
  obtain ⟨d, hd, rfl⟩ := mem_map.mp (kept_mem hy hy')
  exact (smaller_multiplier (b := b) (c := d) hw ha
    (fun hh ↦ hne (Prod.ext rfl hh)) hn).not_ge
    (hmin d (mem_filter.mpr ⟨hd, hy'⟩))

theorem extracted_kept (hF : F.toFilter ≤ atTop) (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hrel : GeneratesRelations A T u G) (hD : relationDegree G ≤ M)
    (hw : ∀ a b, w (a + b) = w a + w b) (ha : Leads w (shift J k (G i)) a) :
    Extracted (columns F (data A J M u k)) (kept M (relationDegree G) i a) :=
  ⟨independent_kept hF hT hrel hD hw ha, spans_kept hT hrel hD hw ha⟩

end FloorRigidity.Relation
