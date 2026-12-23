module

public import FloorRigidity.RelationsOrder

/-! # Preservation of the weighted window under a change of coordinates -/

@[expose] public section

noncomputable section
namespace FloorRigidity.Relation

open Finset MvPolynomial
open scoped Pointwise

variable {J M N : ℕ} [Weights J] {p q : Form J}

def shift (J : ℕ) [Weights J] (k : ℤ) : Form J →+* Form J :=
  evalZ (point (X none) (fun j ↦ X (some j) + C k * X none ^ floorWeights J j))

@[simp] theorem shift_X (k : ℤ) (i : Vars J) :
    shift J k (X i) =
      point (X none) (fun j ↦ X (some j) + C k * X none ^ floorWeights J j) i :=
  evalZ_X _ _

@[simp] theorem shift_C (k z : ℤ) : shift J k (C z) = C z :=
  DFunLike.congr_fun (RingHom.ext_int ((shift J k).comp C) C) z

@[simp] theorem shift_zero (p : Form J) : shift J 0 p = p := by
  have he : shift J 0 = RingHom.id _ := by
    apply ringHom_ext (shift_C _)
    rintro (_ | i) <;> simp [point]
  rw [he, RingHom.id_apply]

@[simp] theorem shift_one (p : Form J) : shift J 1 p = inErrorCoordinates J p := by
  simp [shift, inErrorCoordinates]

theorem shift_add (p : Form J) (k l : ℤ) :
    shift J k (shift J l p) = shift J (k + l) p := by
  have he : (shift J k).comp (shift J l) = shift J (k + l) := by
    apply ringHom_ext
    · intro z; simp
    rintro (_ | i) <;> simp [point]
    ring
  exact DFunLike.congr_fun he p

@[simp] theorem shift_cancel (p : Form J) (k : ℤ) : shift J k (shift J (-k) p) = p := by
  rw [shift_add, add_neg_cancel, shift_zero]

theorem shift_injective (k : ℤ) : Function.Injective (shift J k) := by
  intro p q h
  have h' := congrArg (shift J (-k)) h
  simpa only [shift_add, neg_add_cancel, shift_zero] using h'

theorem Fits.mono (h : Fits p M) (hm : M ≤ N) : Fits p N :=
  fun a ha ↦ (h a ha).trans hm

theorem Fits.add (h : Fits p M) (g : Fits q M) : Fits (p + q) M := by
  intro a ha
  exact (mem_union.mp (support_add ha)).elim (h a) (g a)

theorem Fits.mul (h : Fits p M) (g : Fits q N) : Fits (p * q) (M + N) := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha)
  rw [wt_add]
  exact Nat.add_le_add (h _ hb) (g _ hc)

theorem fits_monomial (a : Exp J) (z : ℤ) : Fits (monomial a z) (wt a) := by
  intro b hb
  exact (congrArg wt (mem_singleton.mp (support_monomial_subset hb))).le

theorem fits_C (z : ℤ) : Fits (C z : Form J) 0 := by
  simpa [wt, monomialWeight, C_apply] using (fits_monomial (J := J) 0 z)

theorem fits_one : Fits (1 : Form J) 0 := by simpa using (fits_C (J := J) 1)

theorem Fits.pow (h : Fits p M) (n : ℕ) : Fits (p ^ n) (M * n) := by
  induction n with
  | zero => simpa using (fits_one (J := J))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h

theorem fits_prod {ι : Type*} (s : Finset ι) (f : ι → Form J) (d : ι → ℕ)
    (hf : ∀ i, Fits (f i) (d i)) : Fits (∏ i ∈ s, f i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (fits_one (J := J))
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (hf i).mul ih

theorem fits_sum {ι : Type*} (s : Finset ι) (f : ι → Form J)
    (hf : ∀ i ∈ s, Fits (f i) M) : Fits (∑ i ∈ s, f i) M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Fits]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

def varWeight (J : ℕ) [Weights J] : Vars J → ℕ := point 1 (floorWeights J)

theorem fits_X (i : Vars J) : Fits (X i : Form J) (varWeight J i) := by
  have h := fits_monomial (Finsupp.single i 1) 1
  have he : wt (J := J) (Finsupp.single i 1) = varWeight J i := by
    cases i <;> simp [wt, monomialWeight, varWeight, point, Finsupp.single_apply]
  rw [he] at h
  exact h

theorem fits_shift_X (k : ℤ) (i : Vars J) : Fits (shift J k (X i)) (varWeight J i) := by
  rw [shift_X]
  cases i with
  | none => exact fits_X none
  | some j =>
    apply (fits_X (some j)).add
    simpa [varWeight, point] using (fits_C k).mul
      ((fits_X (J := J) none).pow (floorWeights J j))

theorem fits_shift_monomial (k z : ℤ) (a : Exp J) :
    Fits (shift J k (monomial a z)) (wt a) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_mul, shift_C, map_prod]
  have h := fits_prod univ (fun i ↦ shift J k (X i ^ a i)) (fun i ↦ varWeight J i * a i)
    (fun i ↦ by rw [map_pow]; exact (fits_shift_X k i).pow (a i))
  simpa only [zero_add, Fintype.sum_option, varWeight, point, one_mul, wt, monomialWeight]
    using (fits_C z).mul h

theorem Fits.shifted (h : Fits p M) (k : ℤ) : Fits (shift J k p) M := by
  rw [p.as_sum, map_sum]
  exact fits_sum _ _ fun i hi ↦ (fits_shift_monomial k _ i).mono (h _ hi)

theorem as_window_sum (hp : Fits p M) :
    p = ∑ a ∈ window J M, monomial a (p.coeff a) := by
  refine p.as_sum.trans (sum_subset (fun a ha ↦ mem_window.mpr (hp a ha)) ?_)
  intro a _ h
  rw [notMem_support_iff.mp h, monomial_zero]

end FloorRigidity.Relation
