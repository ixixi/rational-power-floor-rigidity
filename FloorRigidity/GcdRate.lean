module

public import FloorRigidity.GcdControl

/-! Converting the relative dimension estimate into an arbitrarily small
upper rate for the common divisor outside the chosen places. -/

@[expose] public section
noncomputable section
namespace FloorRigidity.Gcd
open Filter Real Height Finset Module Adelic Submodule
open scoped Classical
attribute [local instance] Base.germAlgebra

theorem choose_degree (R d : ℕ) {M ε : ℝ} (hM : 0 ≤ M) (he : 0 < ε) :
    ∃ D : ℕ, d ≤ D ∧ 0 < D ∧ ∀ n k : ℕ, 0 < n →
      D ^ 2 * n ≤ D ^ 2 * k + R * n →
      0 < (k : ℝ) ∧ M * ((n : ℝ) - k) * D ≤ ε * k := by
  obtain ⟨D, hd, hD, hR, hm⟩ := ((eventually_ge_atTop d).and
    ((eventually_ge_atTop (1 : ℕ)).and ((eventually_ge_atTop (2 * R)).and
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (M * R * 2 / ε))))).exists
  refine ⟨D, hd, hD, ?_⟩
  intro n k hn h
  have hD' : 0 < (D : ℝ) := by exact_mod_cast (hD : 0 < D)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ : (D : ℝ) ^ 2 * ((n : ℝ) - k) ≤ (R : ℝ) * n := by
    rw [mul_sub, sub_le_iff_le_add']
    exact_mod_cast h
  have h₂ : 2 * (R : ℝ) ≤ (D : ℝ) ^ 2 := by
    exact_mod_cast (hR.trans (Nat.le_self_pow (by decide : 2 ≠ 0) D))
  have h₃ : (n : ℝ) ≤ 2 * k := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hD')).mp
    linarith only [h₁, mul_le_mul_of_nonneg_right h₂ hn'.le]
  have hk : 0 < (k : ℝ) := by linarith
  refine ⟨hk, (mul_le_mul_iff_left₀ hD').mp ?_⟩
  rw [div_le_iff₀ he] at hm
  linarith only [mul_le_mul_of_nonneg_left h₁ hM,
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg hM (Nat.cast_nonneg R)),
    mul_le_mul_of_nonneg_right hm hk.le]

variable {ι κ : Type} [Fintype ι] [Fintype κ] {F : Ultrafilter ℕ}

def intGerm (F : Ultrafilter ℕ) (a : ℕ → ℤ) : Germ F.toFilter ℚ :=
  (fun m ↦ (a m : ℚ) : ℕ → ℚ)

/-- The small loss in dimension absorbs the total cost of all omitted
columns, uniformly in the auxiliary coefficient space. -/
theorem outside_bound (hF : F.toFilter ≤ atTop) (S : Finset Nat.Primes)
    {a b : ℕ → ℤ} {z : κ → Germ F.toFilter ℚ}
    {w : Option Nat.Primes → ι → ℕ → ℚ} {s : Option Nat.Primes → ι → ℝ}
    {C ε : ℝ}
    (hi : LinearIndependent ℚ z)
    (hspan : ∀ v ∈ places S, span ℚ (Set.range z) ≤ span ℚ (Set.range (columns F (w v))))
    (hs : ∀ v ∈ places S, ∀ i, SlopeBound F (fun m ↦ m) v (w v i) (s v i))
    (hc : ∀ v ∈ places S, ∀ i, |s v i| ≤ C)
    (hz : (∑ v ∈ places S, ∑ i, s v i) = 0)
    (hmem : ∀ i, z i ∈ bounded S hF)
    (hmul : ∀ i, ∃ u ∈ bounded S hF, ∃ v ∈ bounded S hF,
      z i = u * intGerm F a + v * intGerm F b)
    (hε : 0 < ε) (hk : 0 < (Fintype.card κ : ℝ))
    (hd : (places S).card * ((Fintype.card ι : ℝ) - Fintype.card κ) * C ≤
      ε / 2 * Fintype.card κ) :
    ∀ᶠ m in F.toFilter, log (outsidePart S ((a m).gcd (b m))) ≤ ε * m := by
  have he (i : κ) : ∃ x u v : ℕ → ℚ, Controlled F S x ∧ Controlled F S u ∧ Controlled F S v ∧
      (x : Germ F.toFilter ℚ) = z i ∧
      ∀ᶠ m in F.toFilter, x m = u m * a m + v m * b m := by
    obtain ⟨x, hx, hc⟩ := hmem i
    obtain ⟨_, ⟨u, rfl, hu⟩, _, ⟨v, rfl, hv⟩, h⟩ := hmul i
    exact ⟨x, u, v, hc, hu, hv, hx, Germ.coe_eq.mp (hx.trans h)⟩
  choose x u v hx hu hv heq hat using he
  have hz' : columns F x = z := funext heq
  rw [← hz'] at hi hspan
  obtain ⟨H, _, hH, hh, _⟩ := Controlled.uniform hF hx
  obtain ⟨Q, hQ, ho, hint⟩ := clear_gcd (a := a) (b := b) hF hu hv (eventually_all.mpr hat)
  have h := gcdEstimate hF S hi hspan hs hc hz hH hh hQ
    (g := fun m ↦ outsidePart S ((a m).gcd (b m)))
    (Eventually.of_forall fun _ ↦ outsidePart_pos _ _) ho
    (Eventually.of_forall fun _ ↦ outsidePart_avoids _ _) hint (mul_pos (half_pos hε) hk)
  filter_upwards [h] with m hm
  apply (mul_le_mul_iff_right₀ hk).mp
  linarith only [hm, mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg m)]
end FloorRigidity.Gcd
