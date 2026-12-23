module

public import FloorRigidity.LocalCongruence
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span

/-! Congruence under a change of evaluation point. -/

@[expose] public section

namespace FloorRigidity

variable {R S : Type*} [CommRing R] [CommRing S] {ι σ : Type*} {t : ℕ}

def delta (x p y : R) (d : ℕ) : R := y - x ^ d + (x - p) ^ d

theorem dvd_power_difference (x p : R) (d : ℕ) :
    p ∣ x ^ d - (x - p) ^ d := by
  simpa using sub_dvd_pow_sub_pow x (x - p) d

theorem dvd_sub_delta (x p y : R) (d : ℕ) : p ∣ y - delta x p y d := by
  rw [show y - delta x p y d = x ^ d - (x - p) ^ d by unfold delta; ring]
  exact dvd_power_difference x p d

theorem delta_sub_pow (x p y : R) (d : ℕ) :
    delta x p y d - (x - p) ^ d = y - x ^ d := add_sub_cancel_right _ _

/-- The empty index denotes the power and the other indices denote the floors. -/
def point (x : R) (y : ι → R) : Option ι → R
  | none => x
  | some i => y i

def shifted (d : ι → ℕ) (x p : R) (y : ι → R) : Option ι → R :=
  point (x - p) (fun i ↦ delta x p (y i) (d i))

def evalZ (v : σ → R) : MvPolynomial σ ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) v

theorem map_evalZ (φ : R →+* S) (v : σ → R) (f : MvPolynomial σ ℤ) :
    φ (evalZ v f) = evalZ (fun i ↦ φ (v i)) f := by
  unfold evalZ
  rw [MvPolynomial.map_eval₂Hom, RingHom.ext_int (φ.comp _) (Int.castRingHom S)]

@[simp] theorem evalZ_X (v : σ → R) (i : σ) :
    evalZ v (MvPolynomial.X i) = v i := MvPolynomial.eval₂Hom_X' _ _ _

def weighted (F : Fin t → MvPolynomial σ ℤ) (u : Fin t → ℤ) (v : σ → R) : R :=
  ∑ i, (u i : R) * evalZ v (F i)

theorem map_weighted (φ : R →+* S) (F : Fin t → MvPolynomial σ ℤ) (u : Fin t → ℤ)
    (v : σ → R) : φ (weighted F u v) = weighted F u (fun i ↦ φ (v i)) := by
  simp only [weighted, map_sum, map_mul, map_intCast, map_evalZ]

theorem dvd_weighted_sub (p : R) (v w : σ → R) (h : ∀ i, p ∣ v i - w i)
    (F : Fin t → MvPolynomial σ ℤ) (u : Fin t → ℤ) :
    p ∣ weighted F u v - weighted F u w := by
  let φ := Ideal.Quotient.mk (Ideal.span ({p} : Set R))
  have he : (fun i ↦ φ (v i)) = (fun i ↦ φ (w i)) :=
    funext fun i ↦ Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h i))
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  rw [map_weighted, map_weighted, he]

theorem dvd_shift_difference (d : ι → ℕ) (x p : R) (y : ι → R)
    (F : Fin t → MvPolynomial (Option ι) ℤ) (u : Fin t → ℤ) :
    p ∣ weighted F u (point x y) - weighted F u (shifted d x p y) := by
  apply dvd_weighted_sub
  rintro (_ | i)
  · simp [shifted, point]
  · exact dvd_sub_delta _ _ _ _

theorem local_shift_difference {b : ℕ} {x : ℚ} (hx : x ∈ away b) (P : ℤ)
    (d : ι → ℕ) (y : ι → ℤ) (F : Fin t → MvPolynomial (Option ι) ℤ) (u : Fin t → ℤ) :
    LocalMultiple b P (weighted F u (point x (fun i ↦ (y i : ℚ))) -
      weighted F u (shifted d x P (fun i ↦ (y i : ℚ)))) := by
  let z : away b := ⟨x, hx⟩
  let Y : ι → away b := fun i ↦ y i
  obtain ⟨q, hq⟩ := dvd_shift_difference d z (P : away b) Y F u
  refine ⟨q, q.property, ?_⟩
  have he := congrArg (away b).subtype hq
  rw [map_sub, map_weighted, map_weighted, map_mul, map_intCast] at he
  have h₁ : (fun i ↦ (away b).subtype (point z Y i)) =
      point x (fun i ↦ (y i : ℚ)) := by
    funext i
    cases i <;> simp [point, z, Y]
  have h₂ : (fun i ↦ (away b).subtype (shifted d z P Y i)) =
      shifted d x P (fun i ↦ (y i : ℚ)) := by
    funext i
    cases i <;> simp [shifted, point, delta, z, Y]
  rw [h₁, h₂] at he
  exact he

abbrev Form (J : ℕ) := MvPolynomial (Option (Fin (J + 1))) ℤ

/-- Orders of the floors in the transfer theorem, with the modulus first. -/
class Weights (J : ℕ) where
  value : Fin (J + 1) → ℕ
  initial : value 0 = 1
  pos : ∀ j, 0 < value j
  inj : Function.Injective value

/-- The three-stage application uses successive powers of three. -/
@[instance_reducible] def cubicWeights (J : ℕ) : Weights J where
  value j := 3 ^ j.val
  initial := by simp
  pos _ := by positivity
  inj := fun _ _ h ↦ Fin.ext ((pow_right_strictMono₀ (by decide : 1 < (3 : ℕ))).injective h)

instance : Weights 2 := cubicWeights 2

def floorWeights (J : ℕ) [Weights J] : Fin (J + 1) → ℕ := Weights.value

@[simp] theorem floorWeights_zero (J : ℕ) [Weights J] : floorWeights J 0 = 1 := Weights.initial
theorem floorWeights_pos (J : ℕ) [Weights J] : ∀ j, 0 < floorWeights J j := Weights.pos
theorem floorWeights_injective (J : ℕ) [Weights J] : Function.Injective (floorWeights J) :=
  Weights.inj

variable {J : ℕ} [Weights J]

def floors (x : ℚ) (j : Fin (J + 1)) : ℤ := ⌊x ^ (floorWeights J j)⌋

def original (J : ℕ) [Weights J] (x : ℚ) : Option (Fin (J + 1)) → ℚ :=
  point x (fun j ↦ floors x j)

def rounded (J : ℕ) [Weights J] (x : ℚ) : Option (Fin (J + 1)) → ℚ :=
  shifted (floorWeights J) x ⌊x⌋ (fun j ↦ floors x j)

@[simp] theorem rounded_zero (x : ℚ) : rounded J x (some 0) = 0 := by
  simp [rounded, shifted, point, floors, delta]
  rw [Int.fract]
  ring

/-- The equality-to-congruence implication has no coefficient bound or threshold. -/
theorem equality_to_congruence {b : ℕ} {x : ℚ} (hx : x ∈ away b)
    (F : Fin t → Form J) (u : Fin t → ℤ) (h : weighted F u (rounded J x) = 0) :
    LocalMultiple b ⌊x⌋ (weighted F u (original J x)) := by
  have hd : LocalMultiple b ⌊x⌋ (weighted F u (original J x) - weighted F u (rounded J x)) :=
    local_shift_difference hx ⌊x⌋ (floorWeights J) (floors x) F u
  rwa [h, sub_zero] at hd

theorem power_equality_to_congruence (a : ℕ) {b : ℕ} (hb : b ≠ 0) (m : ℕ)
    (F : Fin t → Form J) (u : Fin t → ℤ)
    (h : weighted F u (rounded J (((a : ℚ) / b) ^ m)) = 0) :
    LocalMultiple b ⌊((a : ℚ) / b) ^ m⌋ (weighted F u (original J (((a : ℚ) / b) ^ m))) :=
  equality_to_congruence (rationalPower_mem a hb m) F u h

end FloorRigidity
