module

public import FloorRigidity.IndependentWindow
public import FloorRigidity.RelationsShift

/-! The archimedean change of basis. The first block uses errors instead of
floors. In the second block every coordinate can be reduced modulo Y₀ before
division by P, using only the columns from the first block. -/

@[expose] public section
noncomputable section

namespace FloorRigidity.Independent
open Filter Finset MvPolynomial FloorRigidity.Relation Adelic Submodule
open scoped Classical

variable {J s M N q : ℕ} [Weights J] {A : Base} {v : ℕ → Fin s → ℤ} {G : Fin s → Form J}
  {F : Ultrafilter ℕ} {p r : Form J}

def reduce (J : ℕ) [Weights J] : Form J →+* Form J :=
  evalZ (shifted (floorWeights J) (X none) (X (some 0)) (fun j => X (some j)))

theorem eval_reduce (p : Form J) (x : ℚ) :
    evalZ (original J x) (reduce J p) = evalZ (rounded J x) p := by
  rw [reduce, map_evalZ]
  refine congrArg (fun z => evalZ z p) ?_
  funext i
  cases i <;> simp [shifted, point, delta, rounded, original, floors]

private theorem fits_sub (hp : Fits p M) (hr : Fits r M) : Fits (p - r) M := by
  intro a ha
  exact (mem_union.mp (support_sub _ _ _ ha)).elim (hp a) (hr a)

private theorem fits_reduce_X (i : Vars J) : Fits (reduce J (X i)) (varWeight J i) := by
  have h : Fits ((X none : Form J) - X (some 0)) 1 := by
    apply fits_sub
    · exact fits_X none
    · simpa [varWeight, point] using fits_X (J := J) (some 0)
  rw [reduce, evalZ_X]
  cases i with
  | none => exact h
  | some j =>
    change Fits (X (some j) - X none ^ floorWeights J j +
      (X none - X (some 0)) ^ floorWeights J j) (floorWeights J j)
    apply Fits.add
    · apply fits_sub (fits_X (some j))
      simpa [varWeight, point] using (fits_X (J := J) none).pow (floorWeights J j)
    · simpa using h.pow (floorWeights J j)

private theorem fits_reduce (hp : Fits p M) : Fits (reduce J p) M := by
  rw [p.as_sum, map_sum]
  refine fits_sum _ _ fun a ha => Fits.mono ?_ (hp a ha)
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_mul, map_prod]
  have h := fits_prod univ (fun i => reduce J (X i ^ a i)) (fun i => varWeight J i * a i)
    (fun i => by rw [map_pow]; exact (fits_reduce_X i).pow (a i))
  have he (z : ℤ) : reduce J (C z) = C z :=
    DFunLike.congr_fun (RingHom.ext_int ((reduce J).comp C) C) z
  rw [he]
  simpa only [zero_add, Fintype.sum_option, varWeight, point, one_mul, wt, monomialWeight]
    using (fits_C (p.coeff a)).mul h

theorem reduce_difference (hp : Fits p M) :
    ∃ r : Form J, Fits r M ∧ p - reduce J p = X (some 0) * r := by
  have hd : X (some 0) ∣ p - reduce J p := by
    let φ := Ideal.Quotient.mk (Ideal.span ({X (some 0)} : Set (Form J)))
    have he : φ.comp (reduce J) = φ := by
      apply ringHom_ext
      · exact fun z => DFunLike.congr_fun (RingHom.ext_int ((φ.comp _).comp C) (φ.comp C)) z
      intro i
      have hy : φ (X (some 0)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
      cases i <;> simp [reduce, shifted, point, delta, hy]
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    exact (DFunLike.congr_fun he p).symm
  obtain ⟨r,hr⟩ := hd
  refine ⟨r, ?_, hr⟩
  have h := fits_sub hp (fits_reduce hp)
  rw [hr] at h
  intro a ha
  have ht := h (Finsupp.single (some 0) 1 + a)
    (mem_support_iff.mpr (by rw [coeff_X_mul]; exact mem_support_iff.mp ha))
  rw [wt_add] at ht
  exact (Nat.le_add_left _ _).trans ht

def arch (A : Base) (v : ℕ → Fin s → ℤ) (G : Fin s → Form J)
    (q : ℕ) (i : Idx J s M N) (m : ℕ) : ℚ :=
  match i with
  | .inl (j,a) => (v m j : ℚ) * evalZ (original J (A.X m)) (shift J (-1) (mono a.val))
  | .inr b => block A v G (fun m => rounded J (A.X m)) m * evalZ (rounded J (A.X m))
        (extra b.val q)

private def archSpace (F : Ultrafilter ℕ) (A : Base) (v : ℕ → Fin s → ℤ)
    (G : Fin s → Form J) (M N q : ℕ) :=
  span ℚ (Set.range (columns F (arch (M := M) (N := N) A v G q)))

private theorem form_mem (hp : Fits p M) (i : Fin s) :
    sequenceMap F (fun m => (v m i : ℚ) * evalZ (original J (A.X m)) p) ∈
      archSpace F A v G M N q := by
  let t := shift J 1 p
  have he : p = ∑ a ∈ window J M, shift J (-1) (monomial a (t.coeff a)) := by
    rw [← map_sum, ← as_window_sum (hp.shifted 1)]
    simp only [shift_add, neg_add_cancel, shift_zero]
  have hf : (fun m => (v m i : ℚ) * evalZ (original J (A.X m)) p) =
      ∑ a : window J M, (t.coeff a) • arch (N := N) A v G q (.inl (i,a)) := by
    funext m
    rw [he, map_sum, Finset.mul_sum, ← sum_coe_sort (window J M), Finset.sum_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [show monomial a.val (t.coeff a) = C (t.coeff a) * mono a.val by
      rw [mono, C_mul_monomial, mul_one], map_mul, shift_C, map_mul, evalZ, eval₂Hom_C]
    simp only [arch, Pi.smul_apply, zsmul_eq_mul, evalZ]
    change (v m i : ℚ) * ((t.coeff a : ℚ) * _) = _
    ring
  rw [hf, map_sum]
  apply Submodule.sum_mem
  intro a _
  rw [map_smul]
  apply Submodule.smul_of_tower_mem
  exact subset_span ⟨Sum.inl (i,a),rfl⟩

private theorem extra_fits (h : relationDegree G + q + N ≤ M)
    (i : Fin s) (a : freeWindow J N) : Fits (G i * extra a.val q) M := by
  have hq : Fits ((X none : Form J) ^ q) q := by
    simpa [varWeight, point] using (fits_X (J := J) none).pow q
  have ha : Fits (mono a.val) N :=
    (fits_monomial _ _).mono (mem_window.mp (mem_filter.mp a.property).1)
  exact ((fits_relationDegree G i).mul (hq.mul ha)).mono (by omega)

private theorem raw_sub_arch (h : relationDegree G + q + N ≤ M) (a : freeWindow J N) :
    columns F (raw (M := M) A v G q) (.inr a) -
      columns F (arch (M := M) A v G q) (.inr a) ∈ archSpace F A v G M N q := by
  choose R hR he using fun i => reduce_difference (extra_fits h i a)
  have hd : raw (M := M) A v G q (.inr a) - arch (M := M) A v G q (.inr a) =
      ∑ i, fun m => (v m i : ℚ) * evalZ (original J (A.X m)) (R i) := by
    funext m
    have hp : (A.P m : ℚ) ≠ 0 := by exact_mod_cast (A.P_pos m).ne'
    simp only [Pi.sub_apply, raw, arch, block, weighted, div_mul_eq_mul_div, ← sub_div,
      Finset.sum_mul, ← sum_sub_distrib, Finset.sum_apply]
    rw [div_eq_iff hp, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have e := congrArg (evalZ (original J (A.X m))) (he i)
    rw [map_sub, eval_reduce, map_mul, map_mul, map_mul, evalZ_X, orig_zero] at e
    linear_combination (v m i : ℚ) * e
  change sequenceMap F (_ - _) ∈ _
  rw [hd, map_sum]
  exact Submodule.sum_mem _ fun i _ => form_mem (hR i) i

/-- A single triangular reduction per extra column suffices. The rank
argument avoids any choices of leading columns at infinity. -/
theorem arch_span (h : relationDegree G + q + N ≤ M)
    (hi : LinearIndependent ℚ (columns F (raw (M := M) (N := N) A v G q))) :
    span ℚ (Set.range (columns F (arch (M := M) (N := N) A v G q))) =
      span ℚ (Set.range (columns F (raw (M := M) (N := N) A v G q))) := by
  symm
  have : FiniteDimensional ℚ (span ℚ (Set.range (columns F
      (arch (M := M) (N := N) A v G q)))) := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_le.mpr
    rintro _ ⟨(⟨i,a⟩ | b),rfl⟩
    · have ha : Fits (mono a.val) M := (fits_monomial _ _).mono (mem_window.mp a.property)
      exact form_mem ha i
    · have hdiff := raw_sub_arch (A := A) (F := F) (v := v) h b
      rw [← sub_add_cancel (columns F (raw (M := M) A v G q) (.inr b))
        (columns F (arch (M := M) A v G q) (.inr b))]
      exact Submodule.add_mem _ hdiff (subset_span (Set.mem_range_self _))
  · rw [finrank_span_eq_card hi]
    exact finrank_range_le_card _

theorem arch_independent (h : relationDegree G + q + N ≤ M)
    (hi : LinearIndependent ℚ (columns F (raw (M := M) (N := N) A v G q))) :
    LinearIndependent ℚ (columns F (arch (M := M) (N := N) A v G q)) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, arch_span h hi,
    finrank_span_eq_card hi]

end FloorRigidity.Independent
