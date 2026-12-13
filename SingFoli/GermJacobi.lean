import SingFoli.SmoothSystem
import SingFoli.Jacobi
import Mathlib.Tactic.Ring

/-!
# The U coordinate of the ternary bracket

Only the 1, 2 and 3 slots (zero-based) of the frame bracket are needed.
This calculation includes all coefficient derivatives of arbitrary sections.
-/

noncomputable section
namespace SingFoli.GermModel

open SmoothModel
open Anchors (Coord VF)
open MvPolynomial (pderiv)

section Slot

variable {R : Type*} [CommRing R]

/-- The alternating tensor on the three horizontal frame entries. -/
def det (x y z : Fin 8 → R) : R :=
  x 0 * (y 1 * z 2 - z 1 * y 2) +
  y 0 * (z 1 * x 2 - x 1 * z 2) +
  z 0 * (x 1 * y 2 - y 1 * x 2)

set_option maxHeartbeats 1200000 in
/-- In the cyclic sum the terms involving the derivative in direction 1
cancel, leaving only the derivative in direction 0. -/
theorem jac_slot {k : Type*} [CommRing k] [Algebra k R]
    (D : (Fin 8 → R) → Derivation k R R)
    (b : (Fin 8 → R) → (Fin 8 → R) → (Fin 8 → R)) (t L M : R)
    (hD : ∀ x y f, D (b x y) f = D x (D y f) - D y (D x f))
    (h₁ : ∀ x y, b x y 1 = D x (y 1) - D y (x 1))
    (h₂ : ∀ x y, b x y 2 = D x (y 2) - D y (x 2))
    (h₃ : ∀ x y, b x y 3 = D x (y 3) - D y (x 3) + (x 1 * y 2 - y 1 * x 2) * t)
    (ht : ∀ x, D x t = x 0 * L + x 1 * M) (x y z : Fin 8 → R) :
    Jacobi.J b x y z 3 = det x y z * L := by
  simp only [Jacobi.J, Pi.add_apply, h₃, h₁, h₂, hD, map_add, map_sub, Derivation.leibniz,
    smul_eq_mul, ht, det]
  ring

end Slot

private theorem structure_swap (N : ℕ) (i j : Fin 8) :
    structureVector N i j = -structureVector N j i := by
  fin_cases i <;> fin_cases j <;> simp [structureVector]

theorem skew {N : ℕ} (hN : Even N) (i j k : Fin 8) (x : Syzygy.Origin.Space) :
    (system 0 hN).c (i,j,k) x = - (system 0 hN).c (j,i,k) x := by
  change ev 0 x (extend (structureVector N i j) k) =
    -ev 0 x (extend (structureVector N j i) k)
  rw [structure_swap N i j, ← map_neg]
  congr 1
  unfold extend
  split <;> simp

/-- The U slot of the bracket of e₂ and T. -/
def tau (N : ℕ) : Anchors.R := Anchors.w false N * Anchors.v true N

theorem structure_U (N : ℕ) (i j : Fin 8) :
    extend (structureVector N i j) 3 =
      (if i = 1 then (if j = 2 then tau N else 0) else 0) -
      (if i = 2 then (if j = 1 then tau N else 0) else 0) := by
  fin_cases i <;> fin_cases j <;>
    simp [extend, structureVector, Anchors.bracket₁, Anchors.bracket₂, Anchors.rel,
      Anchors.basis, Pi.single_apply, tau]

theorem E_tau {N : ℕ} (hN : Even N) :
    Anchors.E false (tau N) = Anchors.v false N * Anchors.v true N := by
  rw [tau, Derivation.leibniz, Anchors.E_w false hN,
    Anchors.E_v_ne N (by decide : false ≠ true)]
  simp [mul_comm]

private theorem tau_constant (N : ℕ) (X : VF)
    (hp : ∀ i, X (Anchors.p i) = 0) (hq : ∀ i, X (Anchors.q i) = 0)
    (ha : ∀ i, X (MvPolynomial.X (.a i)) = 0)
    (hb : ∀ i, X (MvPolynomial.X (.b i)) = 0) :
    X (tau N) = 0 := by
  have hw : X (Anchors.w false N) = 0 :=
    Polynomial.E_P_of_const X (hp _) (hq _) (ha _) (hb _) _
  have hv : X (Anchors.v true N) = 0 :=
    Polynomial.E_V_of_const X (hp _) (hq _) (ha _) (hb _) _
  rw [tau, Derivation.leibniz, hw, hv, smul_zero, smul_zero, add_zero]

theorem ds_tau (N : ℕ) (i : Bool) : (pderiv (Coord.s i) : VF) (tau N) = 0 := by
  apply tau_constant <;> simp [Anchors.p, Anchors.q, Pi.single_apply]

theorem dz_tau (N : ℕ) : (pderiv Coord.z : VF) (tau N) = 0 := by
  apply tau_constant <;> simp [Anchors.p, Anchors.q, Pi.single_apply]

/-- Only the two copies of E can differentiate the coefficient in the U slot. -/
theorem gen_tau {N : ℕ} (hN : Even N) (i : Fin 8) :
    gen N i (tau N) =
      (if i = 0 then Anchors.v false N * Anchors.v true N else 0) +
      (if i = 1 then Anchors.E true (tau N) else 0) := by
  fin_cases i <;> simp [gen, E_tau hN, Anchors.T, Anchors.U, Anchors.A, Anchors.B,
    ds_tau, dz_tau]

end SingFoli.GermModel
