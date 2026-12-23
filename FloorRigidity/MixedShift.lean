module

public import FloorRigidity.FixedBridge
public import FloorRigidity.LocalSize

/-! Coordinates for the archimedean estimate of Corollary 3.1.
In the shifted polynomial each floor variable denotes the error rather
than the floor. Its degree in X is measured with all the errors fixed. -/

@[expose] public section

noncomputable section
namespace FloorRigidity.Mixed

open Filter Topology Height Finset MvPolynomial
open FixedBridge (Exponents supportBox support_subset)
open scoped Classical

variable {r D : ℕ} {P : MvPolynomial (Option (Fin r)) ℚ}

/-- Substitute Tⱼ = Zⱼ + X^dⱼ. -/
def shift (d : Fin r → ℕ) :
    MvPolynomial (Option (Fin r)) ℚ →+* MvPolynomial (Option (Fin r)) ℚ :=
  eval₂Hom C (point (X none) (fun j ↦ X (some j) + X none ^ d j))

/-- The exponent in the archimedean size estimate. -/
def xDegree (d : Fin r → ℕ) (P : MvPolynomial (Option (Fin r)) ℚ) : ℕ :=
  (shift d P).degreeOf none

def errors (A : Base) (d : Fin r → ℕ) (m : ℕ) : Option (Fin r) → ℚ :=
  point (A.X m) (fun j ↦ (⌊A.X m ^ d j⌋ : ℚ) - A.X m ^ d j)

theorem eval_shift (A : Base) (d : Fin r → ℕ) (m : ℕ)
    (P : MvPolynomial (Option (Fin r)) ℚ) :
    eval (errors A d m) (shift d P) = eval (FixedBridge.values A d m) P := by
  have h : (eval (errors A d m)).comp (shift d) = eval (FixedBridge.values A d m) := by
    apply ringHom_ext
    · intro a
      rw [RingHom.comp_apply, shift, eval₂Hom_C, eval_C, eval_C]
    · intro i
      rw [RingHom.comp_apply, shift, eval₂Hom_X']
      cases i <;> simp [errors, FixedBridge.values, point]
  exact DFunLike.congr_fun h P

/-- The change of coordinates on a bounded set of input monomials is
given by a fixed rational matrix. -/
private theorem shift_expansion (d : Fin r → ℕ) (h : P.totalDegree ≤ D) :
    shift d P = ∑ ν ∈ supportBox r D, C (P.coeff ν) * shift d (monomial ν 1) := by
  have he : P = ∑ ν ∈ supportBox r D, monomial ν (P.coeff ν) := by
    refine P.as_sum.trans (sum_subset (support_subset h) fun ν _ hν ↦ ?_)
    rw [notMem_support_iff.mp hν, monomial_zero]
  conv_lhs => rw [he, map_sum]
  refine sum_congr rfl fun ν _ ↦ ?_
  rw [show monomial ν (P.coeff ν) = C (P.coeff ν) * monomial ν 1 by
    rw [C_mul_monomial, mul_one], map_mul, shift, eval₂Hom_C]

def shiftedBound (d : Fin r → ℕ) (D : ℕ) : ℕ :=
  (supportBox r D).sup fun ν ↦ (shift d (monomial ν 1)).totalDegree

theorem shift_totalDegree (d : Fin r → ℕ) (h : P.totalDegree ≤ D) :
    (shift d P).totalDegree ≤ shiftedBound d D := by
  rw [shift_expansion d h]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ν hν ↦ ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact Finset.le_sup (f := fun μ ↦ (shift d (monomial μ 1)).totalDegree) hν

/-- Fixed rational linear combinations preserve the small-height condition. -/
private theorem sum_small {ι : Type} (s : Finset ι) (g : ι → ℕ → ℚ) (b : ι → ℚ)
    (hg : ∀ i, Tendsto (fun m ↦ logHeight₁ (g i m) / (m : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ logHeight₁ (∑ i ∈ s, g i m * b i) / (m : ℝ)) atTop (𝓝 0) := by
  let c : ℝ := (totalWeight ℚ : ℝ) * Real.log s.card
  have h := (tendsto_const_div_atTop_nhds_zero_nat c).add
    (tendsto_finsetSum s fun i _ ↦ (hg i).add
      (tendsto_const_div_atTop_nhds_zero_nat (logHeight₁ (b i))))
  simp only [add_zero, sum_const_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun m ↦ div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg m)) fun m ↦ ?_
  simp only [← add_div, ← sum_div]
  exact div_le_div_of_nonneg_right ((logHeight₁_sum_le _ _).trans
    (add_le_add_right (sum_le_sum fun i _ ↦ logHeight₁_mul_le _ _) _)) (Nat.cast_nonneg _)

theorem shift_small (d : Fin r → ℕ) {Q : ℕ → MvPolynomial (Option (Fin r)) ℚ}
    (hdeg : ∀ m, (Q m).totalDegree ≤ D)
    (hh : ∀ ν, Tendsto (fun m ↦ logHeight₁ ((Q m).coeff ν) / (m : ℝ)) atTop (𝓝 0))
    (ν : Exponents r) :
    Tendsto (fun m ↦ logHeight₁ ((shift d (Q m)).coeff ν) / (m : ℝ)) atTop (𝓝 0) := by
  simp only [fun m ↦ shift_expansion d (hdeg m), coeff_sum, coeff_C_mul]
  exact sum_small (supportBox r D) (fun μ m ↦ (Q m).coeff μ)
    (fun μ ↦ (shift d (monomial μ 1)).coeff ν) hh

end FloorRigidity.Mixed
