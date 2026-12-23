module

public import FloorRigidity.Transfer
public import Mathlib.Data.Fintype.BigOperators

/-! # Counting the weighted monomials of Section 4

The distinguished variable X has weight one. Dropping its exponent and
recording the total weight gives an injection of the outer shell into a
box with one fewer long side. The resulting explicit bounds suffice for
choosing the degree cutoff after the relation is fixed. -/

@[expose] public section

namespace FloorRigidity

open Finset

variable {r : ℕ} {w : Fin r → ℕ} {M N : ℕ}

def monomialWeight (w : Fin r → ℕ) (ν : Option (Fin r) → ℕ) : ℕ :=
  ν none + ∑ j, w j * ν (some j)

def exponentBox (ι : Type) [DecidableEq ι] [Fintype ι] (M : ℕ) :
    Finset (ι → ℕ) :=
  Fintype.piFinset (fun _ ↦ range (M + 1))

private theorem mem_exponentBox {ι : Type} [DecidableEq ι] [Fintype ι]
    {ν : ι → ℕ} : ν ∈ exponentBox ι M ↔ ∀ i, ν i ≤ M := by
  simp [exponentBox, Fintype.mem_piFinset]

private theorem card_exponentBox (ι : Type) [DecidableEq ι] [Fintype ι] (M : ℕ) :
    (exponentBox ι M).card = (M + 1) ^ Fintype.card ι := by
  simp [exponentBox]

/-- Exponent vectors in the weighted polynomial window. -/
def monomialWindow (w : Fin r → ℕ) (M : ℕ) : Finset (Option (Fin r) → ℕ) :=
  (exponentBox _ M).filter fun ν ↦ monomialWeight w ν ≤ M

/-- The cardinality denoted by N_M in the paper. -/
def monomialCount (w : Fin r → ℕ) (M : ℕ) : ℕ := (monomialWindow w M).card

theorem mem_monomialWindow (hw : ∀ i, 0 < w i) {ν : Option (Fin r) → ℕ} :
    ν ∈ monomialWindow w M ↔ monomialWeight w ν ≤ M := by
  refine ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨mem_exponentBox.mpr ?_, h⟩⟩
  rintro (_ | j)
  · exact le_trans (Nat.le_add_right ..) h
  · have hsum := single_le_sum (f := fun i ↦ w i * ν (some i))
      (fun i _ ↦ Nat.zero_le _) (mem_univ j)
    exact (Nat.le_mul_of_pos_left _ (hw j)).trans
      (hsum.trans ((Nat.le_add_left ..).trans h))

theorem monomialWindow_mono (hw : ∀ i, 0 < w i) (h : M ≤ N) :
    monomialWindow w M ⊆ monomialWindow w N :=
  fun _ hx ↦ (mem_monomialWindow hw).mpr (((mem_monomialWindow hw).mp hx).trans h)

theorem monomialCount_mono (hw : ∀ i, 0 < w i) : Monotone (monomialCount w) :=
  fun _ _ h ↦ card_le_card (monomialWindow_mono hw h)

theorem monomialCount_pos (hw : ∀ i, 0 < w i) (M : ℕ) : 0 < monomialCount w M :=
  card_pos.mpr ⟨0, (mem_monomialWindow hw).mpr (by simp [monomialWeight])⟩

theorem monomialCount_le (w : Fin r → ℕ) (M : ℕ) :
    monomialCount w M ≤ (M + 1) ^ (r + 1) := by
  simpa only [monomialCount, monomialWindow, card_exponentBox, Fintype.card_option, Fintype.card_fin]
    using (card_le_card (filter_subset (fun ν ↦ monomialWeight w ν ≤ M)
      (exponentBox _ M)))

theorem le_monomialCount (hw : ∀ i, 0 < w i) (n : ℕ) (hn : (1 + ∑ j, w j) * n ≤ M) :
    (n + 1) ^ (r + 1) ≤ monomialCount w M := by
  have hbox : exponentBox (Option (Fin r)) n ⊆ monomialWindow w M := by
    intro ν hν
    have h := mem_exponentBox.mp hν
    apply (mem_monomialWindow hw).mpr
    apply le_trans _ hn
    rw [add_mul, one_mul, sum_mul]
    exact Nat.add_le_add (h none) (sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (h (some i)))
  simpa only [monomialCount, monomialWindow, card_exponentBox, Fintype.card_option, Fintype.card_fin]
    using (card_le_card hbox)

/-- Only D possible weights are lost. All exponents except that of X can
be recorded independently in a box, then the X exponent is determined. -/
theorem monomialCount_shell (hw : ∀ i, 0 < w i) (M D : ℕ) :
    monomialCount w M - monomialCount w (M - D) ≤ D * (M + 1) ^ r := by
  let shell := monomialWindow w M \ monomialWindow w (M - D)
  let record (ν : Option (Fin r) → ℕ) := (M - monomialWeight w ν, ν ∘ some)
  have hweight (ν) (hν : ν ∈ shell) : monomialWeight w ν ≤ M :=
    (mem_monomialWindow hw).mp (mem_sdiff.mp hν).1
  have hmap : Set.MapsTo record (shell : Set _) (↑(range D ×ˢ exponentBox (Fin r) M)) := by
    intro ν hν
    obtain ⟨hmem, hn⟩ := mem_sdiff.mp hν
    have hbad : ¬ monomialWeight w ν ≤ M - D := mt (mem_monomialWindow hw).mpr hn
    refine mem_product.mpr ⟨mem_range.mpr ?_, mem_exponentBox.mpr ?_⟩
    · have := hweight ν hν
      change M - monomialWeight w ν < D
      omega
    · exact fun i ↦ mem_exponentBox.mp (mem_filter.mp hmem).1 (some i)
  have hinj : Set.InjOn record (shell : Set _) := by
    intro ν hν μ hμ heq
    have ht : M - monomialWeight w ν = M - monomialWeight w μ := congrArg Prod.fst heq
    have hy : ν ∘ some = μ ∘ some := congrArg Prod.snd heq
    have he : monomialWeight w ν = monomialWeight w μ := by
      have := hweight ν hν
      have := hweight μ hμ
      omega
    have hy' : ∀ i, ν (some i) = μ (some i) := congrFun hy
    simp only [monomialWeight, hy', Nat.add_right_cancel_iff] at he
    funext i
    cases i with
    | none => exact he
    | some j => exact hy' j
  have h := card_le_card_of_injOn record hmap hinj
  rw [card_product, card_range, card_exponentBox, Fintype.card_fin] at h
  exact (card_sdiff_of_subset (monomialWindow_mono hw (Nat.sub_le M D))).symm.le.trans h

/-- For any fixed shift D and saving ε one can choose M after D, with
N_(M-D) / N_M > 1 - ε/2. The formulation avoids division by N_M. -/
theorem exists_monomialCount_ratio (hw : ∀ i, 0 < w i) (D : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, D ≤ M ∧
      (1 - ε / 2) * monomialCount w M < (monomialCount w (M - D) : ℝ) := by
  let K := 1 + ∑ j, w j
  let B := D * (K + D + 1) ^ r
  have he' : 0 < ε / 2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((B : ℝ) / (ε / 2))
  let M := K * n + D
  refine ⟨M, Nat.le_add_left _ _, ?_⟩
  have hbox : M + 1 ≤ (K + D + 1) * (n + 1) := by
    unfold M
    nlinarith
  have hu : monomialCount w M - monomialCount w (M - D) ≤ B * (n + 1) ^ r := by
    apply (monomialCount_shell hw M D).trans
    unfold B
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbox _)
  have hl : (n + 1) ^ (r + 1) ≤ monomialCount w M :=
    le_monomialCount hw n (Nat.le_add_right ..)
  have hs : (monomialCount w M : ℝ) - monomialCount w (M - D) <
      (ε / 2) * monomialCount w M := by
    rw [← Nat.cast_sub (monomialCount_mono hw (Nat.sub_le M D))]
    refine lt_of_le_of_lt (Nat.cast_le.mpr hu) (lt_of_lt_of_le ?_
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) he'.le))
    rw [pow_succ, Nat.cast_mul B, Nat.cast_mul ((n + 1) ^ r), mul_left_comm,
      mul_comm (B : ℝ)]
    have hb : (B : ℝ) < (ε / 2) * ((n + 1 : ℕ) : ℝ) := by
      rw [mul_comm]
      exact (div_lt_iff₀ he').mp (lt_trans hn (by simp))
    exact mul_lt_mul_of_pos_left hb (by positivity)
  linarith

end FloorRigidity
