import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic

/-!
# Polarization of commuting directional operators

Vanishing of all diagonal powers persists after taking any one directional
derivative. Iterating this implication gives the mixed derivatives needed
for the smooth stalk. Neither vector space is assumed finite-dimensional.
-/

namespace SingFoli.Jet

variable {V M : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup M] [Module ℝ M]

/-- Extract the coefficient of t in the vanishing polynomial
`e ((D (t • v + u))^(n+1) f)`. Commutativity makes this coefficient
`n+1` times the required mixed derivative. -/
theorem polarize (D : V →ₗ[ℝ] Module.End ℝ M)
    (hc : ∀ u v, Commute (D u) (D v)) (e : M →ₗ[ℝ] ℝ) (f : M)
    (h : ∀ (n : ℕ) (u : V), e (((D u)^n) f) = 0)
    (v : V) (n : ℕ) (u : V) : e (((D u)^n) (D v f)) = 0 := by
  let g : Module.End ℝ M →ₗ[ℝ] ℝ := {
    toFun := fun A => e (A f)
    map_add' := fun A B => map_add e (A f) (B f)
    map_smul' := fun t A => map_smul e t (A f) }
  let c (k : ℕ) := g ((D v)^k * (D u)^(n+1-k) * (n+1).choose k)
  let P : Polynomial ℝ :=
    ∑ k ∈ Finset.range (n+2), Polynomial.monomial k (c k)
  have hP : P = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero]
    have ht : g ((D (t • v + u))^(n+1)) = 0 := h _ _
    rw [map_add, map_smul, ((hc v u).smul_left t).add_pow, map_sum] at ht
    refine Eq.trans ?_ ht
    unfold P
    rw [Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_monomial, smul_pow, smul_mul_assoc, smul_mul_assoc,
      map_smul, smul_eq_mul, mul_comm]
  have h₁ : c 1 = 0 := by
    have he := congrArg (fun Q : Polynomial ℝ => Q.coeff 1) hP
    simpa [P, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Finset.mem_range] using he
  unfold c at h₁
  rw [pow_one, Nat.add_sub_cancel, Nat.choose_one_right, ((hc v u).pow_right n).eq] at h₁
  change e (((D u)^n * D v * (↑(n+1) : Module.End ℝ M)) f) = 0 at h₁
  simp only [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul, nsmul_eq_mul] at h₁
  exact (mul_eq_zero.mp h₁).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

end SingFoli.Jet
