import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Module

/-!
# Divided iterates of a derivation

The normalization by factorials makes the product rule an ordinary
coefficient convolution. No convergence or analytic regularity is needed.
-/

noncomputable section

namespace SingFoli.Jet

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The normalized coefficient of order `n` for the derivation `D`. -/
def jet (D : Derivation ℝ R R) (n : ℕ) : R →ₗ[ℝ] R :=
  (n.factorial : ℝ)⁻¹ • (D.toLinearMap ^ n)

theorem jet_apply (D : Derivation ℝ R R) (n : ℕ) (f : R) :
    jet D n f = (n.factorial : ℝ)⁻¹ • D^[n] f := by
  rw [jet, LinearMap.smul_apply, Module.End.pow_apply]
  rfl

@[simp] theorem jet_zero (D : Derivation ℝ R R) (f : R) : jet D 0 f = f := by
  simp [jet_apply]

theorem jet_succ (D : Derivation ℝ R R) (n : ℕ) (f : R) :
    jet D (n + 1) f = ((n + 1 : ℕ) : ℝ)⁻¹ • jet D n (D f) := by
  rw [jet_apply, jet_apply, Function.iterate_succ_apply, Nat.factorial_succ,
    Nat.cast_mul, mul_inv, smul_smul]

theorem jet_apply_D (D : Derivation ℝ R R) (n : ℕ) (f : R) :
    jet D n (D f) = ((n + 1 : ℕ) : ℝ) • jet D (n + 1) f := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [jet_succ, smul_inv_smul₀ hn]

theorem jet_D_comm {D E : Derivation ℝ R R} (h : ∀ f, D (E f) = E (D f))
    (n : ℕ) (f : R) : jet D n (E f) = E (jet D n f) := by
  have hc : Function.Commute D E := h
  rw [jet_apply, jet_apply, E.map_smul, hc.iterate_left n f]

theorem jet_comm {D E : Derivation ℝ R R} (h : ∀ f, D (E f) = E (D f))
    (m n : ℕ) (f : R) : jet D m (jet E n f) = jet E n (jet D m f) := by
  have hc : Function.Commute (jet D m) E := jet_D_comm h m
  rw [jet_apply E, jet_apply E, map_smul, hc.iterate_right n f]

omit [Algebra ℝ R] in
private lemma split_weights (n : ℕ) (F : ℕ → R) :
    (∑ i ∈ Finset.range (n+1), (n-i+1) • F i) +
    (∑ i ∈ Finset.range (n+1), (i+1) • F (i+1)) =
      (n+1) • ∑ i ∈ Finset.range (n+2), F i := by
  have left : (∑ i ∈ Finset.range (n+2), (n+1-i) • F i) =
      ∑ i ∈ Finset.range (n+1), (n-i+1) • F i := by
    rw [Finset.sum_range_succ, Nat.sub_self, zero_smul, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show n + 1 - i = n - i + 1 by omega]
  have right : (∑ i ∈ Finset.range (n+2), i • F i) =
      ∑ i ∈ Finset.range (n+1), (i+1) • F (i+1) := by
    rw [Finset.sum_range_succ', zero_smul, add_zero]
  rw [← left, ← right, ← Finset.sum_add_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [← add_smul, Nat.sub_add_cancel (by omega : i ≤ n + 1)]

/-- The Leibniz convolution, proved by differentiating the two factors
and adding the complementary weights on each coefficient. -/
theorem jet_mul (D : Derivation ℝ R R) (n : ℕ) (f g : R) :
    jet D n (f*g) = ∑ i ∈ Finset.range (n+1), jet D i f * jet D (n-i) g := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    let F (i : ℕ) := jet D i f * jet D (n+1-i) g
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [jet_succ D n (f*g), D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g (D f),
      map_add, ih, ih]
    have cross : (∑ i ∈ Finset.range (n+1), jet D i f * jet D (n-i) (D g)) =
        ∑ i ∈ Finset.range (n+1), (n-i+1) • F i := by
      apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      unfold F
      rw [jet_apply_D, mul_smul_comm, Nat.cast_smul_eq_nsmul,
        show n + 1 - i = n - i + 1 by omega]
    have direct : (∑ i ∈ Finset.range (n+1), jet D i (D f) * jet D (n-i) g) =
        ∑ i ∈ Finset.range (n+1), (i+1) • F (i+1) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold F
      rw [jet_apply_D, smul_mul_assoc, Nat.cast_smul_eq_nsmul, Nat.add_sub_add_right]
    rw [cross, direct, split_weights, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn]

@[simp] theorem jet_one (D : Derivation ℝ R R) (n : ℕ) :
    jet D n 1 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n => simp [jet_succ, D.map_one_eq_zero]

theorem jet_const_mul (D : Derivation ℝ R R) (n : ℕ) {c : R} (hc : D c = 0) (f : R) :
    jet D n (c*f) = c * jet D n f := by
  rw [jet_mul, Finset.sum_range_succ']
  simp [jet_succ, hc]

theorem jet_coord_mul (D : Derivation ℝ R R) {c : R} (hc : D c = 1) (n : ℕ) (f : R) :
    jet D n (c*f) = c * jet D n f + (if n = 0 then 0 else jet D (n-1) f) := by
  rw [jet_mul, Finset.sum_range_succ', jet_zero, Nat.sub_zero, add_comm]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp [jet_succ, hc]

end SingFoli.Jet
