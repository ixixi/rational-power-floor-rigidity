module

public import FloorRigidity.CoefficientSpace
public import FloorRigidity.GcdDimension
public import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! # Moving polynomials over a field of germs

Specialization is a ring homomorphism from polynomials with coefficients
in the germ field to germs of rational polynomials. It reflects units, so
a common polynomial factor would specialize to a common factor along the
ultrafilter. Bounded total degree is needed for lifting the given sequences,
not for the specialization of their factors. -/

@[expose] public section

noncomputable section
namespace FloorRigidity.GcdLift

open Filter Topology Height Finset MvPolynomial Coefficient GcdDimension
open scoped Classical
attribute [local instance] Base.germAlgebra

abbrev FieldAt (F : Ultrafilter ℕ) := Germ F.toFilter ℚ

variable {F : Ultrafilter ℕ} {σ R S : Type*}

/-- Apply a sequence of homomorphisms to a germ pointwise. -/
def germHom (F : Ultrafilter ℕ) [CommRing R] [CommRing S] (φ : ℕ → R →+* S) :
    Germ F.toFilter R →+* Germ F.toFilter S where
  toFun := Germ.map' (fun f m ↦ φ m (f m)) (fun _ _ h ↦
    h.mono fun m hm ↦ congrArg (φ m) hm)
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall fun m ↦ map_one (φ m))
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall fun m ↦ map_zero (φ m))
  map_mul' x y := by
    induction x, y using Germ.inductionOn₂ with
    | h x y => exact Germ.coe_eq.mpr (Eventually.of_forall fun m ↦ map_mul (φ m) (x m) (y m))
  map_add' x y := by
    induction x, y using Germ.inductionOn₂ with
    | h x y => exact Germ.coe_eq.mpr (Eventually.of_forall fun m ↦ map_add (φ m) (x m) (y m))

def specialize (F : Ultrafilter ℕ) (σ : Type*) :
    MvPolynomial σ (FieldAt F) →+* Germ F.toFilter (MvPolynomial σ ℚ) :=
  eval₂Hom (germHom F (fun _ ↦ C)) (fun i ↦ ((fun _ : ℕ ↦ X i) : ℕ → MvPolynomial σ ℚ))

theorem specialize_C (a : ℕ → ℚ) :
    specialize F σ (C (a : FieldAt F)) =
      ((fun m ↦ (C (a m) : MvPolynomial σ ℚ)) : Germ F.toFilter (MvPolynomial σ ℚ)) := by
  rw [specialize, eval₂Hom_C]
  rfl

theorem specialize_X (i : σ) :
    specialize F σ (X i) = ((fun _ : ℕ ↦ (X i : MvPolynomial σ ℚ)) : Germ F.toFilter (MvPolynomial σ ℚ)) :=
  eval₂Hom_X' _ _ _

/-- Evaluation after specialization agrees with evaluation in the field of germs. -/
theorem eval_specialize (y : σ → ℕ → ℚ) (P : MvPolynomial σ (FieldAt F)) :
    eval (fun i ↦ (y i : FieldAt F)) P =
      germHom F (fun m ↦ eval (fun i ↦ y i m)) (specialize F σ P) := by
  suffices he : eval (fun i ↦ (y i : FieldAt F)) =
      (germHom F (fun m ↦ eval (fun i ↦ y i m))).comp (specialize F σ) from
    DFunLike.congr_fun he P
  apply ringHom_ext
  · intro c
    induction c using Germ.inductionOn with
    | h c =>
      rw [eval_C, RingHom.comp_apply, specialize_C]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun m ↦ (eval_C (f := fun i ↦ y i m) (c m)).symm)
  intro i
  rw [eval_X, RingHom.comp_apply, specialize_X]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun m ↦ (eval_X (f := fun i ↦ y i m) i).symm)

theorem representative (z : Germ F.toFilter R) :
    ∃ f : ℕ → R, z = (f : Germ F.toFilter R) := by
  induction z using Germ.inductionOn with
  | h f => exact ⟨f, rfl⟩

theorem specialize_monomial (d : σ →₀ ℕ) (a : ℕ → ℚ) :
    specialize F σ (monomial d (a : FieldAt F)) =
      Germ.coeRingHom F.toFilter (fun m ↦ (monomial d (a m) : MvPolynomial σ ℚ)) := by
  let v (i : σ) : ℕ → MvPolynomial σ ℚ := fun _ ↦ X i
  have he : (fun m ↦ (monomial d (a m) : MvPolynomial σ ℚ)) =
      (fun m ↦ C (a m)) * (∏ i ∈ d.support, v i ^ d i) := by
    funext m
    rw [monomial_eq, Pi.mul_apply, Finset.prod_apply]
    rfl
  rw [he, monomial_eq, map_mul, map_mul, specialize_C]
  unfold Finsupp.prod
  simp only [map_prod, map_pow, specialize_X]
  rfl

theorem coeff_specialize (P : MvPolynomial σ (FieldAt F)) (d : σ →₀ ℕ) :
    Germ.map (fun p : MvPolynomial σ ℚ ↦ p.coeff d) (specialize F σ P) = P.coeff d := by
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    induction c using Germ.inductionOn with
    | h c =>
      rw [specialize_monomial, coeff_monomial]
      by_cases h : b = d
      · rw [ite_eq_left h]
        exact Germ.coe_eq.mpr (Eventually.of_forall fun m ↦ by simp [coeff_monomial, h])
      · rw [ite_eq_right h]
        exact Germ.coe_eq.mpr (Eventually.of_forall fun m ↦ by simp [coeff_monomial, h])
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← hp, ← hq]
    obtain ⟨f, hf⟩ := representative (specialize F σ p)
    obtain ⟨g, hg⟩ := representative (specialize F σ q)
    rw [hf, hg]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun m ↦ by simp)

theorem specialize_injective (F : Ultrafilter ℕ) (σ : Type*) :
    Function.Injective (specialize F σ) := by
  intro p q h
  apply MvPolynomial.ext
  intro d
  rw [← coeff_specialize, ← coeff_specialize, h]

variable {P Q H : MvPolynomial σ (FieldAt F)} {p q h : ℕ → MvPolynomial σ ℚ}

theorem isUnit_of_specialize (hh : specialize F σ H = h)
    (hu : ∀ᶠ m in F.toFilter, IsUnit (h m)) : IsUnit H := by
  let c := fun m ↦ (h m).coeff 0
  have he : H = C (c : FieldAt F) := by
    apply specialize_injective F σ
    rw [hh, specialize_C]
    apply Germ.coe_eq.mpr
    filter_upwards [hu] with m hm
    obtain ⟨z, _, hz⟩ := isUnit_iff_eq_C_of_isReduced.mp hm
    simp [c, hz]
  have hn : (c : FieldAt F) ≠ 0 := by
    intro hz
    have hz' : ∀ᶠ m in F.toFilter, c m = 0 := Germ.coe_eq.mp hz
    obtain ⟨m, hm, heq⟩ := (hu.and hz').exists
    exact (MvPolynomial.isUnit_iff.mp hm).1.ne_zero heq
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hn).map C

theorem eventually_dvd (hh : specialize F σ H = h) (hp : specialize F σ P = p) (hd : H ∣ P) :
    ∀ᶠ m in F.toFilter, h m ∣ p m := by
  obtain ⟨R, rfl⟩ := hd
  obtain ⟨r, hr⟩ := representative (specialize F σ R)
  rw [map_mul, hh, hr] at hp
  have hev : ∀ᶠ m in F.toFilter, h m * r m = p m := Germ.coe_eq.mp hp
  exact hev.mono fun m hm ↦ ⟨_, hm.symm⟩

/-- Coprimality is preserved even when the factors in a hypothetical
factorization have arbitrary germ coefficients. -/
theorem isRelPrime_of_specialize (hp : specialize F σ P = p) (hq : specialize F σ Q = q)
    (hpq : ∀ᶠ m in F.toFilter, IsRelPrime (p m) (q m)) : IsRelPrime P Q := by
  intro H hd he
  obtain ⟨h, hh⟩ := representative (specialize F σ H)
  apply isUnit_of_specialize hh
  filter_upwards [hpq, eventually_dvd hh hp hd, eventually_dvd hh hq he] with m hm h₁ h₂
  exact hm h₁ h₂

variable [Finite σ] {D : ℕ}

/-- Lift a uniformly bounded polynomial family by taking the coefficient
germs in a single finite support window. -/
def lift (F : Ultrafilter ℕ) (D : ℕ) (p : ℕ → MvPolynomial σ ℚ) :
    MvPolynomial σ (FieldAt F) :=
  ∑ a ∈ exponents σ D, monomial a ((fun m ↦ (p m).coeff a) : FieldAt F)

theorem specialize_lift (hdeg : ∀ᶠ m in F.toFilter, (p m).totalDegree ≤ D) :
    specialize F σ (lift F D p) = p := by
  unfold lift
  rw [map_sum]
  simp_rw [specialize_monomial]
  rw [← map_sum]
  apply Germ.coe_eq.mpr
  filter_upwards [hdeg] with m hm
  rw [Finset.sum_apply]
  symm
  refine (p m).as_sum.trans (sum_subset
    (fun a ha ↦ mem_exponents.mpr ((le_totalDegree ha).trans hm)) ?_)
  intro a _ h
  rw [notMem_support_iff.mp h, monomial_zero]

theorem lift_ne_zero (hdeg : ∀ᶠ m in F.toFilter, (p m).totalDegree ≤ D)
    (hne : ∀ᶠ m in F.toFilter, p m ≠ 0) : lift F D p ≠ 0 := by
  intro hz
  have h := specialize_lift hdeg
  rw [hz, map_zero] at h
  have hz' : ∀ᶠ m in F.toFilter, p m = 0 := Germ.coe_eq.mp h.symm
  exact (hne.and hz').exists.elim fun _ hm ↦ hm.1 hm.2

theorem lift_coeff (hdeg : ∀ᶠ m in F.toFilter, (p m).totalDegree ≤ D) (a : σ →₀ ℕ) :
    (lift F D p).coeff a = ((fun m ↦ (p m).coeff a) : FieldAt F) := by
  rw [← coeff_specialize, specialize_lift hdeg]
  rfl

theorem lift_low (hdeg : ∀ᶠ m in F.toFilter, (p m).totalDegree ≤ D)
    (hh : ∀ a, Tendsto (fun m ↦ logHeight₁ ((p m).coeff a) / (m : ℝ)) F.toFilter (𝓝 0))
    (a : σ →₀ ℕ) : Low F ((lift F D p).coeff a) :=
  ⟨_, (lift_coeff hdeg a).symm, hh a⟩

theorem lift_eval (hdeg : ∀ᶠ m in F.toFilter, (p m).totalDegree ≤ D)
    (y : σ → ℕ → ℚ) :
    eval (fun i ↦ (y i : FieldAt F)) (lift F D p) =
      ((fun m ↦ eval (fun i ↦ y i m) (p m)) : FieldAt F) := by
  rw [eval_specialize, specialize_lift hdeg]
  rfl

theorem lift_isRelPrime {E : ℕ} (hp : ∀ᶠ m in F.toFilter, (p m).totalDegree ≤ D)
    (hq : ∀ᶠ m in F.toFilter, (q m).totalDegree ≤ E)
    (hpq : ∀ᶠ m in F.toFilter, IsRelPrime (p m) (q m)) :
    IsRelPrime (lift F D p) (lift F E q) :=
  isRelPrime_of_specialize (specialize_lift hp) (specialize_lift hq) hpq

theorem lift_totalDegree (F : Ultrafilter ℕ) (D : ℕ) (p : ℕ → MvPolynomial σ ℚ) :
    (lift F D p).totalDegree ≤ D :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ ha ↦
    (totalDegree_monomial_le _ _).trans (mem_exponents.mp ha))

/-- Simultaneous lift of the two input sequences of Theorem 3.2.
Pointwise hypotheses can be restricted to the ultrafilter, as in the
individual lemmas above. -/
theorem exists_pair (hF : F.toFilter ≤ atTop)
    (hp : ∀ m, p m ≠ 0) (hq : ∀ m, q m ≠ 0)
    (hpd : ∀ m, (p m).totalDegree ≤ D) (hqd : ∀ m, (q m).totalDegree ≤ D)
    (hph : ∀ a, Tendsto (fun m ↦ logHeight₁ ((p m).coeff a) / (m : ℝ)) atTop (𝓝 0))
    (hqh : ∀ a, Tendsto (fun m ↦ logHeight₁ ((q m).coeff a) / (m : ℝ)) atTop (𝓝 0))
    (hpq : ∀ m, IsRelPrime (p m) (q m)) :
    ∃ P Q : MvPolynomial σ (FieldAt F),
      P ≠ 0 ∧ Q ≠ 0 ∧ IsRelPrime P Q ∧ P.totalDegree ≤ D ∧ Q.totalDegree ≤ D ∧
      (∀ a, Low F (P.coeff a)) ∧ (∀ a, Low F (Q.coeff a)) ∧
      ∀ y : σ → ℕ → ℚ,
        eval (fun i ↦ (y i : FieldAt F)) P =
          ((fun m ↦ eval (fun i ↦ y i m) (p m)) : FieldAt F) ∧
        eval (fun i ↦ (y i : FieldAt F)) Q =
          ((fun m ↦ eval (fun i ↦ y i m) (q m)) : FieldAt F) := by
  have h₁ : ∀ᶠ m in F.toFilter, (p m).totalDegree ≤ D := Eventually.of_forall hpd
  have h₂ : ∀ᶠ m in F.toFilter, (q m).totalDegree ≤ D := Eventually.of_forall hqd
  exact ⟨lift F D p, lift F D q, lift_ne_zero h₁ (Eventually.of_forall hp),
    lift_ne_zero h₂ (Eventually.of_forall hq),
    lift_isRelPrime h₁ h₂ (Eventually.of_forall hpq),
    lift_totalDegree F D p, lift_totalDegree F D q,
    lift_low h₁ (fun a ↦ (hph a).mono_left hF),
    lift_low h₂ (fun a ↦ (hqh a).mono_left hF),
    fun y ↦ ⟨lift_eval h₁ y, lift_eval h₂ y⟩⟩

end FloorRigidity.GcdLift
