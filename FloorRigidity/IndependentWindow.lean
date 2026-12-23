module

public import FloorRigidity.RelationsOrder
public import FloorRigidity.Controlled
public import FloorRigidity.ScaleSlopes

/-! A basis for the congruence argument in Section 5. Divide every coordinate
by the floor P from the outset. In the second block we multiply by an extra
fixed power of X. This absorbs all local costs of the fixed tuple of forms. -/

@[expose] public section
noncomputable section

namespace FloorRigidity.Independent
open Filter Finset MvPolynomial FloorRigidity.Relation Adelic
open scoped Classical

variable {J s M N q : ℕ} [Weights J] {A : Base} {v : ℕ → Fin s → ℤ} {G : Fin s → Form J}
  {T : Set ℕ} {F : Ultrafilter ℕ}

/-- The smaller window consists of multipliers free of Y₀. -/
def freeWindow (J N : ℕ) [Weights J] : Finset (Exp J) :=
  (window J N).filter fun a => a (some 0) = 0

private def merge (a : Exp J) : Exp J :=
  (a.update none (a none + a (some 0))).update (some 0) 0

private theorem wt_merge (a : Exp J) : wt (merge a) = wt a := by
  have h (x : Exp J) : wt x = x none + x (some 0) +
      ∑ i ∈ univ.erase (0 : Fin (J + 1)), floorWeights J i * x (some i) := by
    rw [wt, monomialWeight, ← add_sum_erase _ _ (mem_univ 0)]
    simp [add_assoc]
  rw [h, h]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i hi => ?_)
  · simp [merge, Finsupp.update_apply]
  · simp [merge, Finsupp.update_apply, (mem_erase.mp hi).1]

/-- A monomial containing Y₀ determines a Y₀-free monomial and a split
of its X exponent. Only the resulting inequality is needed. -/
theorem count_le (J N : ℕ) [Weights J] :
    monomialCount (floorWeights J) N ≤ ∑ a ∈ freeWindow J N, (a none + 1) := by
  let target := (freeWindow J N).sigma (fun a => range (a none + 1))
  have ht : target.card = ∑ a ∈ freeWindow J N, (a none + 1) := by
    simp only [target, card_sigma, card_range]
  rw [← ht, ← window_card]
  refine card_le_card_of_injOn (fun a => ⟨merge a, a (some 0)⟩) ?_ ?_
  · intro a ha
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_window.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
    · rw [wt_merge]
      exact mem_window.mp ha
    · simp [merge, Finsupp.update_apply]
    · simp [merge, Finsupp.update_apply]
  · intro a _ b _ he
    have h₁ : merge a = merge b := congrArg Sigma.fst he
    have h₂ : a (some 0) = b (some 0) := congrArg (fun x => x.2) he
    ext i
    have hi := DFunLike.congr_fun h₁ i
    cases i with
    | none => simpa [merge, Finsupp.update_apply, h₂] using hi
    | some i =>
      by_cases e : i = 0
      · exact e.symm ▸ h₂
      · simpa [merge, Finsupp.update_apply, e] using hi

abbrev Idx (J s M N : ℕ) [Weights J] := (Fin s × ↥(window J M)) ⊕ ↥(freeWindow J N)

def mono (a : Exp J) : Form J := monomial a 1

def extra (a : Exp J) (q : ℕ) : Form J := X none ^ q * mono a

def block (A : Base) (v : ℕ → Fin s → ℤ) (G : Fin s → Form J)
    (z : ℕ → Vars J → ℚ) (m : ℕ) : ℚ :=
  weighted G (v m) (z m) / A.P m

def raw (A : Base) (v : ℕ → Fin s → ℤ) (G : Fin s → Form J)
    (q : ℕ) (i : Idx J s M N) (m : ℕ) : ℚ :=
  let z := original J (A.X m)
  match i with
  | .inl (j,a) => (v m j : ℚ) * evalZ z (mono a.val)
  | .inr b => block A v G (fun m => original J (A.X m)) m * evalZ z (extra b.val q)

private def poly {U : Finset (Exp J)} (c : U → ℤ) : Form J :=
  ∑ a : U, monomial a.val (c a)

omit [Weights J] in
private theorem coeff_poly {U : Finset (Exp J)} (c : U → ℤ) (a : U) :
    (poly c).coeff a.val = c a := by
  simp [poly, coeff_monomial]

private theorem coeff_free {c : freeWindow J N → ℤ}
    (h : X (some 0) ∣ poly c) (a : freeWindow J N) : c a = 0 := by
  obtain ⟨p,hp⟩ := h
  rw [← coeff_poly c a, hp, mul_comm, coeff_mul_X']
  simp [Finsupp.mem_support_iff, (mem_filter.mp a.property).2]

private def row (G : Fin s → Form J) (q : ℕ) (c : Idx J s M N → ℤ) (i : Fin s) : Form J :=
  X (some 0) * poly (fun a : window J M => c (.inl (i,a))) +
    G i * X none ^ q * poly (fun b : freeWindow J N => c (.inr b))

private theorem row_injective (hG : ∃ i, ¬ X (some 0) ∣ G i)
    {c : Idx J s M N → ℤ} (h : row G q c = 0) : ∀ i, c i = 0 := by
  obtain ⟨j,hj⟩ := hG
  have hd : X (some 0) ∣ G j * X none ^ q * poly (fun b : freeWindow J N => c (.inr b)) := by
    have e := congrFun h j
    rw [row, Pi.zero_apply] at e
    rw [eq_neg_of_add_eq_zero_right e]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have hnd : ¬ (X (some 0) : Form J) ∣ G j * X none ^ q := by
    intro he
    have ht := X_prime.dvd_of_dvd_pow ((X_prime.dvd_or_dvd he).resolve_left hj)
    simp at ht
  have hz := coeff_free ((X_prime.dvd_or_dvd hd).resolve_left hnd)
  rintro (⟨i,a⟩ | b)
  · have e := congrFun h i
    simp only [row, poly, hz, monomial_zero, sum_const_zero, mul_zero, add_zero, Pi.zero_apply] at e
    have he := (mul_eq_zero.mp e).resolve_left (X_ne_zero _)
    rw [← coeff_poly (fun a : window J M => c (.inl (i,a))) a]
    rw [poly, he]
    simp
  · exact hz b

omit [Weights J] in
theorem eval_mono (z : Vars J → ℚ) (a : Exp J) :
    evalZ z (mono a) = ∏ i, z i ^ a i := by
  rw [evalZ, mono, eval₂Hom_monomial, map_one, one_mul, Finsupp.prod_fintype]
  exact fun _ => pow_zero _

omit [Weights J] in
private theorem eval_poly {U : Finset (Exp J)} (z : Vars J → ℚ) (c : U → ℤ) :
    evalZ z (poly c) = ∑ a : U, (c a : ℚ) * evalZ z (mono a.val) := by
  simp only [poly, map_sum, evalZ, eval₂Hom_monomial, mono, map_one, one_mul]
  rfl

theorem orig_zero (A : Base) (m : ℕ) :
    original J (A.X m) (some 0) = A.P m := by
  simp [original, floors, point, Base.P]

private theorem eval_row (A : Base) (G : Fin s → Form J) (q : ℕ)
    (v : ℕ → Fin s → ℤ) (c : Idx J s M N → ℤ) (m : ℕ) :
    weighted (row G q c) (v m) (original J (A.X m)) =
      (A.P m : ℚ) * ∑ i, (c i : ℚ) * raw A v G q i m := by
  have hp : (A.P m : ℚ) ≠ 0 := by exact_mod_cast (A.P_pos m).ne'
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, mul_add]
  simp only [weighted, row, raw, block, extra, map_add, map_mul, map_pow, evalZ_X, orig_zero,
    eval_poly, mul_add, sum_add_distrib]
  congr 1
  · simp only [Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by field_simp

/-- The quotient of the moving columns by eventual equality. -/
def sequenceMap (F : Ultrafilter ℕ) : (ℕ → ℚ) →ₗ[ℤ] Germ F.toFilter ℚ where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eventually_nonzero (hF : F.toFilter ≤ atTop) (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hi : IndependentOn A J T v) (hG : G ≠ 0) :
    ∀ᶠ m in F.toFilter, weighted G (v m) (original J (A.X m)) ≠ 0 := by
  obtain ⟨n, hn⟩ := (hi _ hG).bddAbove
  filter_upwards [hT, (eventually_gt_atTop n).filter_mono hF] with m hm hn'
  exact fun h => hn'.not_ge (hn (show m ∈ {m ∈ T | weighted G (v m) (original J (A.X m)) = 0}
    from ⟨hm,h⟩))

/-- Independence of the divided evaluation vector follows from the prime
variable Y₀ and independence of the original moving coefficients. -/
theorem raw_independent (hF : F.toFilter ≤ atTop) (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hi : IndependentOn A J T v) (hG : ∃ i, ¬ X (some 0) ∣ G i) (M N q : ℕ) :
    LinearIndependent ℚ (columns F (raw (M := M) (N := N) A v G q)) := by
  apply LinearIndependent.localization ℚ (nonZeroDivisors ℤ)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  change (∑ i, c i • sequenceMap F (raw A v G q i)) = 0 at hc
  simp only [← map_smul, ← map_sum] at hc
  have hz : ∀ᶠ m in F.toFilter, (∑ i, (c i : ℚ) * raw A v G q i m) = 0 := by
    have he : (∑ i, c i • raw A v G q i) =ᶠ[F.toFilter] 0 := Germ.coe_eq.mp hc
    filter_upwards [he] with m hm
    rw [Finset.sum_apply] at hm
    simp only [Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply] at hm
    exact hm
  apply row_injective (q := q) hG
  by_contra hn
  obtain ⟨m, hm, hl⟩ := (hz.and (eventually_nonzero hF hT hi hn)).exists
  exact hl (by rw [eval_row, hm, mul_zero])

end FloorRigidity.Independent
