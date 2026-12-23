module

public import FloorRigidity.GcdEstimateBasis

/-! The subspace estimate in the gcd argument. Each omitted column costs
at most C in the local upper rate. The ambient rates cancel globally. -/

@[expose] public section
noncomputable section

namespace FloorRigidity.Adelic

open Filter Topology Real Height Finset Submodule Filtration
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {F : Ultrafilter ℕ} {S : Finset Nat.Primes}
  {s : Option Nat.Primes → ι → ℝ} {C H ε : ℝ}

/-- Discarding k rates bounded below by -C can increase the sum by at most kC. -/
private theorem omitted_rates (B : Finset ι) {d : ι → ℝ} (hd : ∀ i, |d i| ≤ C) :
    (∑ i ∈ B, d i) ≤ (∑ i, d i) + ((Fintype.card ι : ℝ) - B.card) * C := by
  have h : (∑ _i ∈ Bᶜ, -C) ≤ ∑ i ∈ Bᶜ, d i :=
    sum_le_sum fun i _ => (abs_le.mp (hd i)).1
  rw [sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ _)] at h
  linarith only [h, sum_add_sum_compl B d]

private theorem rates_sum (B : Option Nat.Primes → Finset ι) (n : ℕ)
    (hB : ∀ v ∈ places S, (B v).card = n)
    (hc : ∀ v ∈ places S, ∀ i, |s v i| ≤ C)
    (hz : (∑ v ∈ places S, ∑ i, s v i) = 0) (δ : ℝ) :
    (∑ v ∈ places S, ∑ i ∈ B v, (s v i + δ)) + δ ≤
      (places S).card * ((Fintype.card ι : ℝ) - n) * C + ((places S).card * n + 1 : ℝ) * δ := by
  have he (v) (hv : v ∈ places S) :
      (∑ i ∈ B v, (s v i + δ)) ≤
        (∑ i, s v i) + ((Fintype.card ι : ℝ) - n) * C + n * δ := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hB v hv]
    apply add_le_add_left
    simpa only [hB v hv] using omitted_rates (B v) (hc v hv)
  have ht := sum_le_sum he
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hz] at ht ⊢
  linarith only [ht]

/-- A logarithmic gcd estimate in terms of the codimension of a subspace.

The columns of z form an independent family of germs. At each selected
place the family w only needs to span a space containing them. In particular
the estimate applies to full bases of monomials, including a translated
basis at infinity. Neither index type needs to be nonempty. -/
theorem gcdEstimate (hF : F.toFilter ≤ atTop) (S : Finset Nat.Primes)
    {z : κ → ℕ → ℚ} {w : Option Nat.Primes → ι → ℕ → ℚ}
    (hi : LinearIndependent ℚ (columns F z))
    (hspan : ∀ v ∈ places S,
      span ℚ (Set.range (columns F z)) ≤ span ℚ (Set.range (columns F (w v))))
    (hs : ∀ v ∈ places S, ∀ i, SlopeBound F (fun m => m) v (w v i) (s v i))
    (hc : ∀ v ∈ places S, ∀ i, |s v i| ≤ C)
    (hz : (∑ v ∈ places S, ∑ i, s v i) = 0)
    (hH : 0 < H) (hh : ∀ᶠ m in F.toFilter, ∀ i, logHeight₁ (z i m) ≤ H * m)
    {Q g : ℕ → ℕ} (hQ : ∀ᶠ m in F.toFilter, 0 < Q m) (hg : ∀ᶠ m in F.toFilter, 0 < g m)
    (ho : Tendsto (fun m => log (Q m) / m) F.toFilter (𝓝 0))
    (hu : ∀ᶠ m in F.toFilter, ∀ p ∈ S, ¬ p.val ∣ g m)
    (hint : ∀ᶠ m in F.toFilter, ∀ i, SIntegral S ((Q m : ℚ) * z i m / g m))
    (hε : 0 < ε) :
    ∀ᶠ m in F.toFilter, (Fintype.card κ : ℝ) * log (g m) ≤
      ((places S).card * ((Fintype.card ι : ℝ) - Fintype.card κ) * C + ε) * m := by
  have hex (v) : ∃ (u : ι → ℕ → ℚ) (B : Finset ι), v ∈ places S →
      Extracted (columns F u) B ∧
      span ℚ (Set.range (columns F u)) = span ℚ (Set.range (columns F z)) ∧
      ∀ i, SlopeBound F (fun m => m) v (u i) (s v i) := by
    by_cases hv : v ∈ places S
    · obtain ⟨u,B,h⟩ := basis_with_slopes hF (hs v hv) (hspan v hv)
      exact ⟨u,B,fun _ => h⟩
    · exact ⟨0,∅,fun h => (hv h).elim⟩
  choose u B h using hex
  have hZ : Extracted (columns F z) univ := ⟨hi.linearIndepOn _,by simp⟩
  have hB (v) (hv : v ∈ places S) : (B v).card = Fintype.card κ := by
    rw [← card_univ]
    exact (card_eq_of_span hZ (h v hv).1 (h v hv).2.1).symm
  let k : ℝ := (places S).card * (Fintype.card κ : ℝ) + 1
  have hk : 0 < k := by unfold k; positivity
  let δ := ε / k
  have hδ : 0 < δ := div_pos hε hk
  have hl := basisEstimate_scaled (N := fun m : ℕ => (m : ℝ))
    (tendsto_natCast_atTop_atTop.mono_left hF) S (w := u) (C := B)
    hZ (fun v hv => (h v hv).1) (fun v hv => (h v hv).2.1)
    hH (hh.mono fun _ hm i _ => hm i) hQ hg ho hu (hint.mono fun _ hm i _ => hm i) hδ
  rw [card_univ] at hl
  have he : ∀ᶠ m in F.toFilter, ∀ v ∈ places S, ∀ i ∈ B v,
      log (av v (u v i m)) ≤ (s v i + δ) * m :=
    (eventually_all_finset _).mpr fun v hv => (eventually_all_finset _).mpr fun i hi =>
      ((h v hv).2.2 i).eventually ((h v hv).1.indep.ne_zero hi) hδ
  have ht := rates_sum B _ hB hc hz δ
  rw [show ((places S).card * (Fintype.card κ : ℝ) + 1) * δ = ε from
    mul_div_cancel₀ _ hk.ne'] at ht
  filter_upwards [hl,he] with m hm hn
  refine hm.trans (le_trans ?_ (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg m)))
  rw [add_mul, sum_mul]
  refine add_le_add_left (sum_le_sum fun v hv => ?_) _
  rw [sum_mul]
  exact sum_le_sum (hn v hv)

end FloorRigidity.Adelic
