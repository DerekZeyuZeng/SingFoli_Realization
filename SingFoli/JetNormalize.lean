import SingFoli.JetBlock

/-!
# Normalization of the coefficient map

The last coordinate in `select` is zero, so every term involving `b`
vanishes under a centered functional. Only the pure power of `qa`
contributes, and its normalized coefficient occurs at index zero.
-/

noncomputable section

namespace SingFoli.Jet.Axes

variable {R : Type*} [CommRing R] [Algebra ℝ R] {T : Axes R}
  {u : Bool} {τ : R →ₗ[ℝ] ℝ} (h : T.Centered u τ)

include h

private theorem pure_power (n i : ℕ) :
    τ (T.row u (2*i) (2*n) (n-i) 0 ((T.q u * T.c (.a u)) ^ n)) =
      if i = 0 then τ 1 else 0 := by
  induction n with
  | zero =>
    by_cases hi : i = 0 <;> simp [row, hi]
  | succ n ih =>
    rw [pow_succ', mul_assoc, drop_q h, if_neg (by omega : ¬ 2 * (n + 1) < 2), drop_a h]
    by_cases hz : n + 1 - i = 0
    · rw [if_pos hz, if_neg (by omega : i ≠ 0)]
    · rw [if_neg hz, show 2 * (n+1) - 2 = 2*n by omega,
        show n+1-i-1 = n-i by omega, ih]

/-- The coefficient of the cyclic generator in one block of Lemma 5.2. -/
theorem select_V {N i : ℕ} (hi : i < N) :
    τ (T.select u N i (T.V u N)) = if i = 0 then τ 1 else 0 := by
  cases N with
  | zero => omega
  | succ n =>
    rw [select, V, Polynomial.V, Polynomial.H_succ', Nat.add_sub_cancel, map_add, map_add,
      pure_power h, mul_comm (T.p u) (T.c (.b u)), mul_assoc, drop_b h, if_pos rfl, add_zero]

end SingFoli.Jet.Axes
