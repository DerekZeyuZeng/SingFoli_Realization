import SingFoli.Anchors
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section
namespace SingFoli.Anchors

open MvPolynomial

variable (N : ℕ)
/-! ## Relations at the origin, in the polynomial ring

We first prove (5.6) by testing the derivation on coordinates. Instead of
extracting Taylor coefficients, we then restrict each relation to coordinate
planes and cancel the remaining coordinate powers.
-/

/-- General linear combination of the eight anchors. -/
def total (N : ℕ) (r₁ r₂ t : R) (k : Section) : VF :=
  r₁ • E false + r₂ • E true + t • T N + anchor N k

private theorem anchor_apply (k : Section) (f : R) :
    anchor N k f =
      k .u * (d false * pderiv (Coord.s false) f + d true * pderiv (Coord.s true) f) +
      k (.a false) * (p false ^ N * pderiv (Coord.s false) f) +
      k (.b false) * (q false ^ N * pderiv (Coord.s false) f) +
      k (.a true) * (p true ^ N * pderiv (Coord.s true) f) +
      k (.b true) * (q true ^ N * pderiv (Coord.s true) f) := rfl

private theorem total_apply (r₁ r₂ t : R) (k : Section) (f : R) :
    total N r₁ r₂ t k f =
      r₁ * (p false * pderiv (Coord.a false) f + q false * pderiv (Coord.b false) f) +
      r₂ * (p true * pderiv (Coord.a true) f + q true * pderiv (Coord.b true) f) +
      t * (X Coord.z ^ 2 * pderiv Coord.z f +
        d false * w false N * w true N * pderiv (Coord.s false) f) +
      anchor N k f := rfl

theorem vertical_relation {k : Section} (h : anchor N k = 0) (j : Bool) :
    d j * k .u + p j ^ N * k (.a j) + q j ^ N * k (.b j) = 0 := by
  have hr := Derivation.congr_fun h (X (.s j))
  cases j <;> simpa [anchor_apply, Pi.single_apply, mul_comm] using hr

theorem reduce_relation {r₁ r₂ t : R} {k : Section} (h : total N r₁ r₂ t k = 0) :
    r₁ = 0 ∧ r₂ = 0 ∧ t = 0 ∧ anchor N k = 0 := by
  have he (i : Bool) : (if i then r₂ else r₁) * p i = 0 := by
    have hr := Derivation.congr_fun h (X (.a i))
    cases i <;> simpa [total_apply, anchor_apply, Pi.single_apply] using hr
  have hp (i : Bool) : p i ≠ 0 := pow_ne_zero 2 (X_ne_zero _)
  have hr₁ : r₁ = 0 := (mul_eq_zero.mp (he false)).resolve_right (hp false)
  have hr₂ : r₂ = 0 := (mul_eq_zero.mp (he true)).resolve_right (hp true)
  have ht : t * (X .z : R) ^ 2 = 0 := by
    simpa [total_apply, anchor_apply, Pi.single_apply] using Derivation.congr_fun h (X .z)
  have ht' : t = 0 := (mul_eq_zero.mp ht).resolve_right (pow_ne_zero 2 (X_ne_zero _))
  exact ⟨hr₁, hr₂, ht', by simpa [total, hr₁, hr₂, ht'] using h⟩

/-- Set a single coordinate equal to zero. -/
private def dropVar (i : Coord) : R →ₐ[ℚ] R :=
  MvPolynomial.aeval (fun j => if j = i then 0 else X j)

private theorem drop_X (i j : Coord) :
    dropVar i (X j) = if j = i then 0 else X j := by rw [dropVar, aeval_X]

@[simp] private theorem constant_drop (i : Coord) (f : R) :
    constantCoeff (dropVar i f) = constantCoeff f := by
  apply f.induction_on
  · intro c
    simp [dropVar, aeval_C, MvPolynomial.algebraMap_eq]
  · intro f g hf hg
    simp only [map_add, hf, hg]
  · intro f j _
    rw [map_mul, map_mul, map_mul, drop_X]
    split <;> simp

private theorem two_terms {x u : Coord} (hne : x ≠ u) {N : ℕ} (hN : 2 ≤ N)
    {f g : R} (h : X x ^ 2 * X u * f + (X x ^ 2) ^ N * g = 0) :
    constantCoeff f = 0 ∧ constantCoeff g = 0 := by
  have hp : (X x : R) ^ 2 ≠ 0 := pow_ne_zero 2 (X_ne_zero _)
  constructor
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hx : X x ^ 2 * (X u * f + (X x ^ 2) ^ (1 + m) * g) = 0 := by
      rw [pow_add]
      rw [pow_add] at h
      convert h using 1
      ring
    have h₀ := congrArg (dropVar x) ((mul_eq_zero.mp hx).resolve_left hp)
    simp [drop_X, Ne.symm hne, pow_add] at h₀
    simpa using congrArg constantCoeff h₀
  · have h₀ := congrArg (dropVar u) h
    simp [drop_X, hne] at h₀
    simpa using congrArg constantCoeff h₀

theorem vertical_origin {N : ℕ} (hN : 2 ≤ N) {k : Section} (h : anchor N k = 0)
    (j : Bool) :
    constantCoeff (k .u) = 0 ∧ constantCoeff (k (.a j)) = 0 ∧
    constantCoeff (k (.b j)) = 0 := by
  have hy := congrArg (dropVar (.y j)) (vertical_relation N h j)
  have hx := congrArg (dropVar (.x j)) (vertical_relation N h j)
  have hpos : N ≠ 0 := by omega
  simp [drop_X, d, p, q, zero_pow hpos] at hx hy
  have h₁ := two_terms (x := .x j) (u := .b j) (by simp) hN hy
  have h₂ : X (.y j) ^ 2 * X (.a j) * (-dropVar (.x j) (k .u)) +
      (X (.y j) ^ 2) ^ N * dropVar (.x j) (k (.b j)) = 0 := by
    simpa using hx
  have h₃ := two_terms (x := .y j) (u := .a j) (by simp) hN h₂
  simpa using And.intro h₁.1 (And.intro h₁.2 h₃.2)

/-- Polynomial version of the minimality test in Lemma 5.1. -/
theorem relation_at_origin {N : ℕ} (hN : 2 ≤ N) {r₁ r₂ t : R} {k : Section}
    (h : total N r₁ r₂ t k = 0) :
    r₁ = 0 ∧ r₂ = 0 ∧ t = 0 ∧ ∀ j, constantCoeff (k j) = 0 := by
  obtain ⟨h₁, h₂, ht, hk⟩ := reduce_relation N h
  refine ⟨h₁, h₂, ht, ?_⟩
  intro j
  cases j with
  | u => exact (vertical_origin hN hk false).1
  | a i => exact (vertical_origin hN hk i).2.1
  | b i => exact (vertical_origin hN hk i).2.2


/-- All polynomial sections of the image vanish at the origin. -/
theorem point_leaf {N : ℕ} (hN : 0 < N) (r₁ r₂ t : R) (k : Section) (f : R) :
    constantCoeff (total N r₁ r₂ t k f) = 0 := by
  simp [total_apply, anchor_apply, d, p, q, zero_pow (Nat.ne_of_gt hN)]

theorem w_origin (i : Bool) (N : ℕ) : constantCoeff (w i N) = 0 := by
  have hraw (m : ℕ) : constantCoeff (Polynomial.rawP (p i) (q i) (X (.a i)) (X (.b i)) m) = 0 := by
    cases m <;> simp [Polynomial.rawP]
  simp [w, Polynomial.P, hraw]

/-- The two nontrivial structure functions reduce to zero, as in Lemma 5.1. -/
theorem brackets_origin (j : Vertical) :
    constantCoeff (bracket₁ N j) = 0 ∧ constantCoeff (bracket₂ N j) = 0 := by
  simp [bracket₁, bracket₂, w_origin]

end SingFoli.Anchors
