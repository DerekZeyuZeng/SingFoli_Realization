import SingFoli.Polynomial
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.Abel

/-!
# The polynomial vector fields of §5

The two copies are indexed by false and true, respectively. We realize the
eight generators as derivations of the rational polynomial ring in eleven
variables. We compute their commutators, the vertical coefficient vector
of (5.5), and its image under the anchor.
-/

noncomputable section

namespace SingFoli.Anchors

open MvPolynomial
open SingFoli.Polynomial

/-- The coordinate indices of (5.3). -/
inductive Coord where
  | x (i : Bool)
  | y (i : Bool)
  | a (i : Bool)
  | b (i : Bool)
  | z
  | s (i : Bool)
  deriving DecidableEq

abbrev R := MvPolynomial Coord ℚ
abbrev VF := Derivation ℚ R R

def p (i : Bool) : R := X (.x i) ^ 2
def q (i : Bool) : R := X (.y i) ^ 2
def d (i : Bool) : R := p i * X (.b i) - q i * X (.a i)
def v (i : Bool) (N : ℕ) : R := V (p i) (q i) (X (.a i)) (X (.b i)) N
def w (i : Bool) (N : ℕ) : R := P (p i) (q i) (X (.a i)) (X (.b i)) N

/-- Polynomial anchors, equation (5.3). -/
def E (i : Bool) : VF :=
  p i • pderiv (.a i) + q i • pderiv (.b i)

def T (N : ℕ) : VF :=
  ((X .z : R) ^ 2) • pderiv .z +
  (d false * w false N * w true N) • pderiv (.s false)

def U : VF := d false • pderiv (.s false) + d true • pderiv (.s true)
def A (i : Bool) (N : ℕ) : VF := p i ^ N • pderiv (.s i)
def B (i : Bool) (N : ℕ) : VF := q i ^ N • pderiv (.s i)

variable (i j : Bool) (N : ℕ)

theorem E_p : E i (p j) = 0 := by simp [E, p, Pi.single_apply]
theorem E_q : E i (q j) = 0 := by simp [E, q, Pi.single_apply]
theorem E_a : E i (X (.a i)) = p i := by simp [E, Pi.single_apply]
theorem E_b : E i (X (.b i)) = q i := by simp [E, Pi.single_apply]

theorem E_a_ne {i j : Bool} (h : i ≠ j) : E i (X (.a j)) = 0 := by
  simp [E, Pi.single_apply, h, Ne.symm h]

theorem E_b_ne {i j : Bool} (h : i ≠ j) : E i (X (.b j)) = 0 := by
  simp [E, Pi.single_apply, h, Ne.symm h]

theorem E_d : E i (d j) = 0 := by
  by_cases h : i = j
  · subst j
    exact Polynomial.E_d (E i) (E_p i i) (E_q i i) (E_a i) (E_b i)
  · simp [d, E_p, E_q, E_a_ne h, E_b_ne h]

theorem E_w {N : ℕ} (hN : Even N) : E i (w i N) = v i N :=
  E_P (E i) (E_p i i) (E_q i i) (E_a i) (E_b i) hN

theorem E_w_ne {i j : Bool} (h : i ≠ j) : E i (w j N) = 0 :=
  E_P_of_const (E i) (E_p i j) (E_q i j) (E_a_ne h) (E_b_ne h) N

theorem E_v_ne {i j : Bool} (h : i ≠ j) : E i (v j N) = 0 :=
  E_V_of_const (E i) (E_p i j) (E_q i j) (E_a_ne h) (E_b_ne h) N

theorem ds_w : (pderiv (Coord.s i) : VF) (w j N) = 0 := by
  apply E_P_of_const <;> simp [p, q, Pi.single_apply]

theorem lie_scale (X Y : VF) (f : R) :
    ⁅X, f • Y⁆ = X f • Y + f • ⁅X, Y⁆ := by
  apply Derivation.ext
  intro g
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul,
    Derivation.add_apply, Derivation.leibniz]
  ring

theorem scale_lie (X Y : VF) (f : R) :
    ⁅f • X, Y⁆ = f • ⁅X, Y⁆ - Y f • X := by
  apply Derivation.ext
  intro g
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul,
    Derivation.sub_apply, Derivation.leibniz]
  ring

theorem add_lie_vf (X Y Z : VF) : ⁅X + Y, Z⁆ = ⁅X, Z⁆ + ⁅Y, Z⁆ := by
  apply Derivation.ext
  intro f
  simp only [Derivation.commutator_apply, Derivation.add_apply, map_add]
  ring

theorem lie_add_vf (X Y Z : VF) : ⁅X, Y + Z⁆ = ⁅X, Y⁆ + ⁅X, Z⁆ := by
  apply Derivation.ext
  intro f
  simp only [Derivation.commutator_apply, Derivation.add_apply, map_add]
  ring

theorem partial_comm (x y : Coord) :
    ⁅(pderiv x : VF), (pderiv y : VF)⁆ = 0 := by
  apply MvPolynomial.derivation_ext
  intro coordinate
  simp only [Derivation.commutator_apply, pderiv_X, Pi.single_apply]
  split_ifs <;> simp

theorem E_comm_s :
    ⁅E i, (pderiv (Coord.s j) : VF)⁆ = 0 := by
  simp [E, add_lie_vf, scale_lie, partial_comm, p, q, Pi.single_apply]

theorem E_comm_z :
    ⁅E i, (pderiv Coord.z : VF)⁆ = 0 := by
  simp [E, add_lie_vf, scale_lie, partial_comm, p, q, Pi.single_apply]

theorem E_z : E i (X .z) = 0 := by simp [E, Pi.single_apply]

theorem E_comm_E : ⁅E i, E j⁆ = 0 := by
  simp [E, add_lie_vf, lie_add_vf, lie_scale, scale_lie, partial_comm, p, q, Pi.single_apply]

theorem E_comm_U : ⁅E i, U⁆ = 0 := by
  simp [U, lie_add_vf, lie_scale, E_comm_s, E_d]

theorem E_comm_A : ⁅E i, A j N⁆ = 0 := by
  simp [A, lie_scale, E_comm_s, E_p]

theorem E_comm_B : ⁅E i, B j N⁆ = 0 := by
  simp [B, lie_scale, E_comm_s, E_q]

theorem T_comm_s : ⁅T N, (pderiv (Coord.s i) : VF)⁆ = 0 := by
  simp [T, add_lie_vf, scale_lie, partial_comm, ds_w, d, p, q, Pi.single_apply]

theorem T_comm_U : ⁅T N, U⁆ = 0 := by
  have h (j : Bool) : T N (d j) = 0 := by
    simp [T, d, p, q, Pi.single_apply]
  simp [U, lie_add_vf, lie_scale, T_comm_s, h]

theorem T_comm_A : ⁅T N, A i N⁆ = 0 := by
  have h : T N (p i) = 0 := by simp [T, p, Pi.single_apply]
  simp [A, lie_scale, T_comm_s, h]

theorem T_comm_B : ⁅T N, B i N⁆ = 0 := by
  have h : T N (q i) = 0 := by simp [T, q, Pi.single_apply]
  simp [B, lie_scale, T_comm_s, h]

theorem U_comm_A : ⁅U, A i N⁆ = 0 := by
  simp [U, A, add_lie_vf, lie_scale, scale_lie, partial_comm, d, p, q, Pi.single_apply]

theorem U_comm_B : ⁅U, B i N⁆ = 0 := by
  simp [U, B, add_lie_vf, lie_scale, scale_lie, partial_comm, d, p, q, Pi.single_apply]

theorem A_comm_A : ⁅A i N, A j N⁆ = 0 := by
  simp [A, lie_scale, scale_lie, partial_comm, p, Pi.single_apply]

theorem A_comm_B : ⁅A i N, B j N⁆ = 0 := by
  simp [A, B, lie_scale, scale_lie, partial_comm, p, q, Pi.single_apply]

theorem B_comm_B : ⁅B i N, B j N⁆ = 0 := by
  simp [B, lie_scale, scale_lie, partial_comm, q, Pi.single_apply]

/-- The five frame vectors used for the vertical coefficients of (5.4). -/
inductive Vertical where
  | u
  | a (i : Bool)
  | b (i : Bool)
  deriving DecidableEq

abbrev Section := Vertical → R

def anchor (N : ℕ) : Section →ₗ[R] VF where
  toFun t := t .u • U + t (.a false) • A false N + t (.b false) • B false N +
    t (.a true) • A true N + t (.b true) • B true N
  map_add' t r := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' c t := by simp [mul_smul, smul_add]

def basis (j : Vertical) : Section := Pi.single j 1

def rel (i : Bool) (N : ℕ) : Section :=
  ((X (.b i) : R) ^ N) • basis (.a i) - ((X (.a i) : R) ^ N) • basis (.b i)

theorem anchor_basis_U : anchor N (basis .u) = U := by
  simp [anchor, basis, Pi.single_apply]

theorem anchor_basis_A : anchor N (basis (.a i)) = A i N := by
  cases i <;> simp [anchor, basis, Pi.single_apply]

theorem anchor_basis_B : anchor N (basis (.b i)) = B i N := by
  cases i <;> simp [anchor, basis, Pi.single_apply]

theorem anchor_rel : anchor N (rel i N) = (d i * v i N) • (pderiv (Coord.s i) : VF) := by
  rw [rel, map_sub, map_smul, map_smul, anchor_basis_A, anchor_basis_B, A, B,
    smul_smul, smul_smul, ← sub_smul, d, v, d_mul_V]
  rw [mul_comm ((X (.b i) : R) ^ N), mul_comm ((X (.a i) : R) ^ N)]

/-- The right sides of (5.4), in the vertical frame. -/
def bracket₁ (N : ℕ) : Section := w true N • rel false N

def bracket₂ (N : ℕ) : Section :=
  w false N • (v true N • basis .u - rel true N)

theorem anchor_bracket₁ {N : ℕ} (hN : Even N) :
    ⁅E false, T N⁆ = anchor N (bracket₁ N) := by
  simp [T, lie_add_vf, lie_scale, E_z, E_d, E_w false hN, E_w_ne N (by decide : false ≠ true),
    E_comm_z, E_comm_s, bracket₁, anchor_rel, smul_smul, smul_eq_mul]

theorem anchor_bracket₂ {N : ℕ} (hN : Even N) :
    ⁅E true, T N⁆ = anchor N (bracket₂ N) := by
  simp [T, lie_add_vf, lie_scale, E_z, E_d, E_w true hN, E_w_ne N (by decide : true ≠ false),
    E_comm_z, E_comm_s, bracket₂, anchor_rel, anchor_basis_U, U, smul_smul,
    smul_eq_mul, smul_add, smul_sub, mul_comm, mul_assoc, mul_left_comm]

/-- The coefficient vector S_N of equation (5.5). -/
def S (N : ℕ) : Section :=
  (v false N * v true N) • basis .u - v false N • rel true N - v true N • rel false N

theorem anchor_S : anchor N (S N) = 0 := by
  simp [S, anchor_basis_U, anchor_rel, U, smul_add, smul_smul, mul_comm, mul_assoc, mul_left_comm]

def D (i : Bool) (t : Section) : Section := fun k => E i (t k)

private theorem E_basis (k l : Vertical) : E i (basis k l) = 0 := by
  simp only [basis, Pi.single_apply]
  split <;> simp

private theorem E_rel_ne {i j : Bool} (h : i ≠ j) (l : Vertical) :
    E i (rel j N l) = 0 := by
  simp [rel, E_basis, E_a_ne h, E_b_ne h]

/-- The vertical Jacobiator on (e₁,e₂,T), computed from (5.4). -/
theorem jacobiator {N : ℕ} (hN : Even N) :
    D false (bracket₂ N) - D true (bracket₁ N) = S N := by
  funext k
  simp [D, S, bracket₁, bracket₂, E_basis, E_w _ hN,
    E_v_ne N (by decide : false ≠ true), E_rel_ne N (by decide : false ≠ true),
    E_rel_ne N (by decide : true ≠ false)]
  ring

end SingFoli.Anchors
