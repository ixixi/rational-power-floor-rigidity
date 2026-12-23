module

public import FloorRigidity.IndependentLocal

/-! Lemma 5.1. Compare the two bases of the divided congruence vector on an
ultrafilter supported on the given infinite set. -/

@[expose] public section

namespace FloorRigidity
open Filter Topology Finset MvPolynomial FloorRigidity.Relation Adelic Real Height
open scoped Classical

variable {J s M N q : ℕ} [Weights J] {A : Base} {v : ℕ → Fin s → ℤ} {G : Fin s → Form J}
  {F : Ultrafilter ℕ} {T : Set ℕ} {ε : ℝ}

namespace Independent

private theorem extracted_univ {ι : Type*} [Fintype ι] {V : Type*}
    [AddCommGroup V] [Module ℚ V] {z : ι → V} (hi : LinearIndependent ℚ z) :
    Filtration.Extracted z univ := by
  exact ⟨hi.comp _ Subtype.val_injective, by simp⟩

theorem local_independent (h : relationDegree G + q + N ≤ M)
    (hi : LinearIndependent ℚ (columns F (raw (M := M) (N := N) A v G q)))
    (p : Option Nat.Primes) :
    LinearIndependent ℚ (columns F (localVec (M := M) (N := N) A v G q p)) := by
  cases p with
  | none => exact arch_independent h hi
  | some => exact hi

theorem local_nonzero (h : relationDegree G + q + N ≤ M)
    (hi : LinearIndependent ℚ (columns F (raw (M := M) (N := N) A v G q))) :
    ∀ᶠ m in F.toFilter, ∀ p ∈ places A.primes, ∀ i : Idx J s M N,
      localVec A v G q p i m ≠ 0 := by
  refine (eventually_all_finset _).mpr fun p _ => eventually_all.mpr fun i => ?_
  apply Ultrafilter.frequently_iff_eventually.mp
  exact fun hn => (local_independent h hi p).ne_zero i
    (Germ.coe_eq.mpr (hn.mono fun _ hm => not_not.mp hm))

theorem lower (hF : F.toFilter ≤ atTop) (h : relationDegree G + q + N ≤ M)
    (hi : LinearIndependent ℚ (columns F (raw (M := M) (N := N) A v G q)))
    (hv : ∀ i, Growth F (fun m => (v m i : ℚ)))
    (hd : ∀ᶠ m in F.toFilter, LocalMultiple A.b (A.P m) (weighted G (v m) (original J (A.X m))))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in F.toFilter, 0 ≤
      (∑ p ∈ places A.primes, ∑ i : Idx J s M N, log (av p (localVec A v G q p i m))) +
      δ * m := by
  obtain ⟨H, hH, hh⟩ := Growth.uniform
    (z := raw (M := M) (N := N) A v G q) (Growth.raw A hF G hv q)
  refine basisEstimate (F := F) (N := fun m : ℕ => (m : ℝ)) (tendsto_natCast_atTop_atTop.mono_left hF)
    A.primes (w := localVec (M := M) (N := N) A v G q) (C := fun _ => univ)
    (extracted_univ hi) (fun p _ => extracted_univ (local_independent h hi p)) ?_ hH
    (hh.mono fun _ hm i _ => hm i)
    ((raw_integral hd M N q).mono fun _ hm i _ => hm i) hδ
  rintro (_ | p) _
  · exact arch_span h hi
  · rfl

private theorem coefficient_nonzero (hF : F.toFilter ≤ atTop)
    (hT : ∀ᶠ m in F.toFilter, m ∈ T) (hi : IndependentOn A J T v) :
    ∀ᶠ m in F.toFilter, ∀ i, v m i ≠ 0 := by
  apply eventually_all.mpr
  intro i
  let U (j : Fin s) : Form J := if j = i then 1 else 0
  have hU : U ≠ 0 := fun h => one_ne_zero (α := Form J) (by simpa [U] using congrFun h i)
  filter_upwards [eventually_nonzero hF hT hi hU] with m hm
  simpa [weighted, U] using hm

/-- The two estimates cannot hold together if one of the fixed forms
survives reduction modulo Y₀. -/
theorem contradiction_of_nondvd (hF : F.toFilter ≤ atTop) (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hi : IndependentOn A J T v) (hε : 0 < ε)
    (hs : ∀ᶠ m in F.toFilter, Small A ε m (v m))
    (hd : ∀ᶠ m in F.toFilter, LocalMultiple A.b (A.P m) (weighted G (v m) (original J (A.X m))))
    (hG : ∃ i, ¬ X (some 0) ∣ G i) : False := by
  have hv := coefficient_nonzero hF hT hi
  have hg := Growth.coefficient hε hs hv
  obtain ⟨q, hq⟩ := exists_covers hF A G hg
  have hw : ∀ j, 0 < floorWeights J j := floorWeights_pos J
  have he : 0 < min 1 ε := lt_min zero_lt_one hε
  obtain ⟨M,hM,hr⟩ := exists_monomialCount_ratio hw (relationDegree G + q) he
  let N := M - (relationDegree G + q)
  have hMN : relationDegree G + q + N ≤ M := by unfold N; omega
  let d := (monomialCount (floorWeights J) N : ℝ) -
    (1 - min 1 ε) * monomialCount (floorWeights J) M
  have hd0 : 0 < d := by
    apply sub_pos.mpr
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (half_le_self he.le) 1) (Nat.cast_nonneg _)) hr
  have hi' := raw_independent hF hT hi hG M N q
  have hl := lower hF hMN hi' hg hd (half_pos (mul_pos hd0 A.rate_pos))
  obtain ⟨m, hm, hmS, hmv, hmc, hmn, hml⟩ :=
    (((eventually_gt_atTop 0).filter_mono hF).and (hs.and (hv.and
      (hq.and ((local_nonzero hMN hi').and hl))))).exists
  have hu := combined_sum hmS hmv hmc hm hmn
  have hp := mul_pos hd0 (A.log_X_pos hm)
  rw [logX] at hu hp
  unfold d at hp hml
  linarith only [hu, hp, hml]

end Independent

/-- Lemma 5.1 for the fixed exponents of the transfer theorem. -/
theorem independentExclusion (A : Base) (J : ℕ) [Weights J] : IndependentExclusion A J := by
  intro ε hε T hT s v hi hs G hd i
  have hf : ∃ᶠ m in atTop, m ∈ T := Nat.frequently_atTop_iff_infinite.mpr hT
  have : (atTop ⊓ 𝓟 T).NeBot := frequently_iff_neBot.mp hf
  obtain ⟨F,hF⟩ := Ultrafilter.exists_le (atTop ⊓ 𝓟 T)
  have ht : ∀ᶠ m in F.toFilter, m ∈ T := le_principal_iff.mp (le_trans hF inf_le_right)
  by_contra hn
  exact Independent.contradiction_of_nondvd (le_trans hF inf_le_left) ht hi hε
    (ht.mono hs) (ht.mono hd) ⟨i,hn⟩

end FloorRigidity
