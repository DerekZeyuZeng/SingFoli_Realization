import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The two-variable truncated coefficient complex (§4)

A cochain with values in K[t₁,t₂]/(t₁^N,t₂^N) is represented by its coefficients.
Only indices less than N are read. Multiplication by t₁ or t₂ shifts a coefficient,
with coefficient zero at the left boundary. We impose skew symmetry (which is
equivalent to alternation in characteristic zero).
-/

namespace SingFoli.Koszul

variable {K H : Type*} [Field K] [LieRing H] [LieAlgebra K H]

/-- Elementary cochain α₁ ∧ α₂ ∧ β. -/
def volume (a b t : H →ₗ[K] K) (x y z : H) : K :=
  a x * (b y * t z - b z * t y) +
  a y * (b z * t x - b x * t z) +
  a z * (b x * t y - b y * t x)

/-- Coefficient of the action of x on u(y,z). -/
def action (a b : H →ₗ[K] K) (u : ℕ → ℕ → H →ₗ[K] H →ₗ[K] K)
    (i j : ℕ) (x y z : H) : K :=
  a x * (if i = 0 then 0 else u (i-1) j y z) +
  b x * (if j = 0 then 0 else u i (j-1) y z)

/-- The coordinate formula for the Chevalley–Eilenberg differential in degree two. -/
def differential (a b : H →ₗ[K] K) (u : ℕ → ℕ → H →ₗ[K] H →ₗ[K] K)
    (i j : ℕ) (x y z : H) : K :=
  action a b u i j x y z + action a b u i j y z x + action a b u i j z x y -
  u i j ⁅x,y⁆ z - u i j ⁅y,z⁆ x - u i j ⁅z,x⁆ y

/-- Existence of a primitive of α₁ ∧ α₂ ∧ β ⊗ 1 in the truncated complex. -/
def Exact (N : ℕ) (a b t : H →ₗ[K] K) : Prop :=
  ∃ u : ℕ → ℕ → H →ₗ[K] H →ₗ[K] K,
    (∀ i j x y, u i j x y = -u i j y x) ∧
    ∀ i j, i < N → j < N → ∀ x y z,
      differential a b u i j x y z = if i = 0 ∧ j = 0 then volume a b t x y z else 0

end SingFoli.Koszul
