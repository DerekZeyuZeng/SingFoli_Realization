import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.GeomSum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-!
# Polynomial identities in §§5–6

The proofs work internally in the coefficient ring. In particular we never invert
the coordinate functions, even to prove the identity for the derivative of P.
For (5.7), take the coefficient ring to be the truncated ring of Lemma 5.2.
-/

namespace SingFoli.Polynomial

variable {R : Type*} [CommRing R]

/-- The complete homogeneous polynomial of degree n − 1, with H 0 = 0. -/
def H (u v : R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range n, u ^ i * v ^ (n - 1 - i)

@[simp] theorem H_zero (u v : R) : H u v 0 = 0 := by simp [H]

theorem H_succ (u v : R) (n : ℕ) :
    H u v (n + 1) = u ^ n + v * H u v n := by
  simpa only [H, Nat.add_sub_cancel] using (geom_sum₂_succ_eq u v (n := n))

theorem H_succ' (u v : R) (n : ℕ) :
    H u v (n + 1) = v ^ n + u * H u v n := by
  have h : ∀ i, H u v i = H v u i := geom_sum₂_comm u v
  rw [h, H_succ, h n]

theorem H_rec (u v : R) (n : ℕ) :
    H u v (n + 2) = (u + v) * H u v (n + 1) - u * v * H u v n := by
  rw [H_succ u v (n + 1), H_succ u v n, pow_succ]
  ring

/-- The function V from (5.1). -/
def V (p q a b : R) (N : ℕ) : R := H (p * b) (q * a) N

/-- First identity in (5.2). There is no parity restriction. -/
theorem d_mul_V (p q a b : R) (N : ℕ) :
    (p * b - q * a) * V p q a b N = p ^ N * b ^ N - q ^ N * a ^ N := by
  rw [mul_comm, V, H, geom_sum₂_mul, mul_pow, mul_pow]

/-- Division-free numerator for P at N = 2k, after removing the factor pq.
This recurrence is an expression over ℤ, including at p = 0 and q = 0. -/
def rawP (p q a b : R) : ℕ → R
  | 0 => 0
  | k + 1 =>
    (p * b - q * a) ^ 2 * rawP p q a b k +
    3 * (a * b * H (p * b) (q * a) (2 * k + 1)) -
    (p * b + q * a) * (a * b * H (p * b) (q * a) (2 * k))

/-- Evenness removes both pure powers in the numerator of (5.1). -/
theorem rawP_mul (p q a b : R) (k : ℕ) :
    p * q * rawP p q a b k =
      H (p * b) (q * a) (2 * k + 1) - (p * b - q * a) ^ (2 * k) := by
  induction k with
  | zero => simp [rawP, H_succ]
  | succ k ih =>
    rw [rawP, Nat.mul_succ, pow_add, H_rec _ _ (2 * k + 1), H_rec _ _ (2 * k)]
    rw [mul_sub, mul_add,
      show p * q * ((p * b - q * a) ^ 2 * rawP p q a b k) =
        (p * b - q * a) ^ 2 * (p * q * rawP p q a b k) by ring, ih]
    ring

/-- The one-pair functions in Lemma 5.2. This also gives F N N = 0. -/
def F (p q a b : R) (N j : ℕ) : R :=
  (p * q) ^ j * H (p * b) (q * a) (N - j)

@[simp] theorem F_top (p q a b : R) (N : ℕ) : F p q a b N N = 0 := by
  simp [F]

@[simp] theorem F_zero (p q a b : R) (N : ℕ) : F p q a b N 0 = V p q a b N := by
  simp [F, V]

/-- First shift in (5.7). Only one truncation relation is needed. -/
theorem p_mul_F {p : R} (q a b : R) {N j : ℕ} (hp : p ^ N = 0) (hj : j < N) :
    p * F p q a b N j = a * F p q a b N (j + 1) := by
  let m := N - (j + 1)
  have h : p * (p * q) ^ j * (p * b) ^ m = 0 := by
    calc
      _ = p ^ (j + 1 + m) * q ^ j * b ^ m := by rw [pow_add, pow_succ, mul_pow, mul_pow]; ring
      _ = 0 := by rw [show j + 1 + m = N by omega, hp, zero_mul, zero_mul]
  unfold F
  rw [show N - j = m + 1 by omega, H_succ, ← mul_assoc, mul_add, h, pow_succ]
  unfold m
  ring

/-- Second shift in (5.7). -/
theorem q_mul_F (p : R) {q : R} (a b : R) {N j : ℕ} (hq : q ^ N = 0) (hj : j < N) :
    q * F p q a b N j = b * F p q a b N (j + 1) := by
  have h : ∀ i, F q p b a N i = F p q a b N i := by
    intro i
    rw [F, F, mul_comm q p, H, H, geom_sum₂_comm]
  simpa only [h] using p_mul_F p b a hq hj

/-- Each F belongs to the annihilator in Lemma 5.2. -/
theorem d_mul_F {p q : R} (a b : R) {N j : ℕ} (hp : p ^ N = 0)
    (hq : q ^ N = 0) (hj : j < N) :
    (p * b - q * a) * F p q a b N j = 0 := by
  rw [sub_mul, mul_comm p b, mul_comm q a, mul_assoc, mul_assoc,
    p_mul_F q a b hp hj, q_mul_F p a b hq hj]
  ring

variable [Algebra ℚ R]

/-- The polynomial P from (5.1), used for even N. The only denominator is N+1. -/
def P (p q a b : R) (N : ℕ) : R :=
  algebraMap ℚ R ((↑(N + 1) : ℚ)⁻¹) * rawP p q a b (N / 2)

private theorem scale (N : ℕ) :
    (↑(N + 1) : R) * algebraMap ℚ R ((↑(N + 1) : ℚ)⁻¹) = 1 := by
  have h : (↑(N + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  simpa only [map_mul, map_natCast, map_one] using
    congrArg (algebraMap ℚ R) (mul_inv_cancel₀ h)

/-- The precise identity (5.1), without division in the coefficient ring. -/
theorem P_spec (p q a b : R) {N : ℕ} (hN : Even N) :
    (↑(N + 1) : R) * (p * q) * P p q a b N =
      H (p * b) (q * a) (N + 1) - (p * b - q * a) ^ N := by
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hN
  rw [P, Nat.mul_div_cancel_left k (by decide : 0 < 2), mul_mul_mul_comm,
    scale, one_mul, rawP_mul]

variable (E : Derivation ℚ R R) {p q a b : R}

/-- Derivative of a complete homogeneous polynomial along the diagonal. -/
theorem E_H {u v r : R} (hu : E u = r) (hv : E v = r) (n : ℕ) :
    E (H u v (n + 1)) = (↑(n + 1) : R) * r * H u v n := by
  induction n with
  | zero => simp [H_succ]
  | succ n ih =>
    rw [H_succ u v (n + 1), map_add, E.leibniz_pow, E.leibniz, ih, hu, hv,
      H_succ u v n]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

private theorem coordinates (hp : E p = 0) (hq : E q = 0) (ha : E a = p)
    (hb : E b = q) : E (p * b) = p * q ∧ E (q * a) = p * q := by
  simp [hp, hq, ha, hb, mul_comm]

/-- The cubic d is a first integral. -/
theorem E_d (hp : E p = 0) (hq : E q = 0) (ha : E a = p) (hb : E b = q) :
    E (p * b - q * a) = 0 := by
  obtain ⟨hu, hv⟩ := coordinates E hp hq ha hb
  rw [map_sub, hu, hv, sub_self]

private theorem E_ab_H (hp : E p = 0) (hq : E q = 0) (ha : E a = p)
    (hb : E b = q) (n : ℕ) :
    E (a * b * H (p * b) (q * a) n) =
      (↑(n + 1) : R) * (p * b + q * a) * H (p * b) (q * a) n -
      (n : R) * H (p * b) (q * a) (n + 1) := by
  obtain ⟨hu, hv⟩ := coordinates E hp hq ha hb
  cases n with
  | zero => simp
  | succ n =>
    rw [E.leibniz, E.leibniz a b, E_H E hu hv, ha, hb, H_rec _ _ n]
    simp only [Nat.cast_add, Nat.cast_one, smul_eq_mul]
    ring

/-- The derivative identity before scaling. No cancellation by pq is used. -/
theorem E_rawP (hp : E p = 0) (hq : E q = 0) (ha : E a = p) (hb : E b = q)
    (k : ℕ) : E (rawP p q a b k) = (↑(2 * k + 1) : R) * H (p * b) (q * a) (2 * k) := by
  obtain ⟨hu, hv⟩ := coordinates E hp hq ha hb
  have h3 : E 3 = 0 := by simpa using E.map_natCast 3
  induction k with
  | zero => simp [rawP]
  | succ k ih =>
    rw [rawP, Nat.mul_succ, map_sub, map_add, E.leibniz, ih, E.leibniz_pow,
      E_d E hp hq ha hb, E.leibniz 3, h3, E_ab_H E hp hq ha hb,
      E.leibniz (p * b + q * a), map_add, hu, hv, E_ab_H E hp hq ha hb,
      H_rec _ _ (2 * k)]
    simp only [Nat.cast_add, Nat.cast_one, smul_eq_mul, smul_zero]
    ring

/-- Second identity in (5.2), including over rings with zero divisors. -/
theorem E_P (hp : E p = 0) (hq : E q = 0) (ha : E a = p) (hb : E b = q)
    {N : ℕ} (hN : Even N) : E (P p q a b N) = V p q a b N := by
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hN
  rw [P, Nat.mul_div_cancel_left k (by decide : 0 < 2), E.leibniz, E.map_algebraMap,
    E_rawP E hp hq ha hb, smul_zero, add_zero, smul_eq_mul, ← mul_assoc,
    mul_comm _ (↑(2 * k + 1) : R), scale, one_mul, V]

/-- Third shift in (5.7), with the top case covered by F_top. -/
theorem E_F (hp : E p = 0) (hq : E q = 0) (ha : E a = p) (hb : E b = q)
    (N j : ℕ) : E (F p q a b N j) = (↑(N - j) : R) * F p q a b N (j + 1) := by
  obtain ⟨hu, hv⟩ := coordinates E hp hq ha hb
  by_cases hj : j < N
  · unfold F
    rw [show N - j = N - (j + 1) + 1 by omega, E.leibniz, E_H E hu hv, E.leibniz_pow,
      E.leibniz, hp, hq, pow_succ]
    simp only [smul_zero, add_zero, smul_eq_mul]
    ring
  · simp [F, Nat.sub_eq_zero_of_le (le_of_not_gt hj)]

/-- An invariant factor may be pulled through every iterate. -/
theorem iterate_const_mul {c : R} (hc : E c = 0) (x : R) (n : ℕ) :
    E^[n] (c * x) = c * E^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      E.leibniz, hc, smul_zero, add_zero, smul_eq_mul]

/-- The vanishing used on V₂ in (6.1). -/
theorem iterate_V (hp : E p = 0) (hq : E q = 0) (ha : E a = p) (hb : E b = q)
    (N : ℕ) : E^[N] (V p q a b N) = 0 := by
  obtain ⟨hu, hv⟩ := coordinates E hp hq ha hb
  unfold V
  induction N with
  | zero => simp
  | succ n ih =>
    have hc : E ((↑(n + 1) : R) * (p * q)) = 0 := by
      rw [E.leibniz, E.map_natCast, E.leibniz, hp, hq]
      simp
    rw [Function.iterate_succ_apply, E_H E hu hv, iterate_const_mul E hc, ih, mul_zero]

/-- The iterated derivative used on both coefficients of R₂ in (6.1). -/
theorem iterate_pow {x y : R} (hx : E x = y) (hy : E y = 0) (N : ℕ) :
    E^[N] (x ^ N) = (N.factorial : R) * y ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hc : E ((↑(n + 1) : R) * y) = 0 := by
      rw [E.leibniz, E.map_natCast, hy]
      simp
    rw [Function.iterate_succ_apply, E.leibniz_pow, hx, Nat.add_sub_cancel,
      nsmul_eq_mul, smul_eq_mul, mul_comm (x ^ n) y, ← mul_assoc,
      iterate_const_mul E hc, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

/-- The other copy of E in §5 annihilates V. -/
theorem E_V_of_const (hp : E p = 0) (hq : E q = 0) (ha : E a = 0) (hb : E b = 0)
    (N : ℕ) : E (V p q a b N) = 0 := by
  unfold V
  induction N with
  | zero => simp
  | succ n ih =>
    rw [H_succ, map_add, E.leibniz_pow, E.leibniz _ (H _ _ n), ih]
    simp [hp, hq, ha, hb]

/-- The other copy of E in §5 annihilates P. -/
theorem E_P_of_const (hp : E p = 0) (hq : E q = 0) (ha : E a = 0) (hb : E b = 0)
    (N : ℕ) : E (P p q a b N) = 0 := by
  have h (n : ℕ) : E (H (p * b) (q * a) n) = 0 := E_V_of_const E hp hq ha hb n
  have h3 : E 3 = 0 := by simpa using E.map_natCast 3
  have hraw (k : ℕ) : E (rawP p q a b k) = 0 := by
    induction k with
    | zero => simp [rawP]
    | succ k ih =>
      rw [rawP]
      simp [hp, hq, ha, hb, h, h3, ih]
  simp [P, hraw]

end SingFoli.Polynomial
