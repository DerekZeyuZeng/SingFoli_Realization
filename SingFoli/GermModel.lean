import SingFoli.GermJacobi
import SingFoli.GermCoord
import SingFoli.GermFrame

/-!
# The polynomial foliation in the ring of smooth germs

This is the actual smooth frame at zero in §§5–6. Polynomial coefficients
are sent to germs by evaluating in the chart. The derivations act on
arbitrary smooth germs. We compute the U coordinate of the action on
syzygies and the U coordinate of the Jacobiator on arbitrary sections.
-/

noncomputable section
open Filter
open scoped Topology ContDiff

namespace SingFoli.GermModel

open SmoothModel SmoothGerm
open Anchors (Coord VF)
open MvPolynomial (pderiv)
open Syzygy.Origin (Space)

private def valueOf (a : Anchors.R) : R :=
  mk (fun y => ev 0 y a) (Eventually.of_forall fun _ => (ev_smooth 0 a).contDiffAt)

private theorem rep_valueOf (a : Anchors.R) :
    rep (valueOf a) =ᶠ[𝓝 0] fun y => ev 0 y a :=
  rep_mk _ _

/-- Evaluation of rational polynomials as smooth real germs. -/
def evalGerm : Anchors.R →+* R where
  toFun := valueOf
  map_zero' := by
    apply SmoothGerm.ext
    filter_upwards [rep_valueOf 0, rep_zero] with y h hz
    rw [h, hz, map_zero]
  map_one' := by
    apply SmoothGerm.ext
    filter_upwards [rep_valueOf 1, rep_one] with y h ho
    rw [h, ho, map_one]
  map_add' a b := by
    apply SmoothGerm.ext
    filter_upwards [rep_valueOf (a+b), rep_add (valueOf a) (valueOf b), rep_valueOf a,
      rep_valueOf b] with y h hab ha hb
    rw [h, hab, ha, hb, map_add]
  map_mul' a b := by
    apply SmoothGerm.ext
    filter_upwards [rep_valueOf (a*b), rep_mul (valueOf a) (valueOf b), rep_valueOf a,
      rep_valueOf b] with y h hab ha hb
    rw [h, hab, ha, hb, map_mul]

theorem rep_evalGerm (a : Anchors.R) :
    rep (evalGerm a) =ᶠ[𝓝 0] fun y => ev 0 y a := rep_valueOf a

@[simp] theorem evalGerm_X (i : Coord) : evalGerm (MvPolynomial.X i) = coord i := by
  apply SmoothGerm.ext
  filter_upwards [rep_evalGerm (MvPolynomial.X i), rep_coord i] with y h hc
  rw [h, hc, ev_X, sub_zero]

def p (i : Bool) : R := coord (.x i) ^ 2
def q (i : Bool) : R := coord (.y i) ^ 2
def d (i : Bool) : R := p i * coord (.b i) - q i * coord (.a i)
def V (i : Bool) (N : ℕ) : R := Polynomial.V (p i) (q i) (coord (.a i)) (coord (.b i)) N
def P (i : Bool) (N : ℕ) : R := evalGerm (Anchors.w i N)

@[simp] theorem evalGerm_p (i : Bool) : evalGerm (Anchors.p i) = p i := by
  simp only [Anchors.p, p, map_pow, evalGerm_X]

@[simp] theorem evalGerm_q (i : Bool) : evalGerm (Anchors.q i) = q i := by
  simp only [Anchors.q, q, map_pow, evalGerm_X]

@[simp] theorem evalGerm_d (i : Bool) : evalGerm (Anchors.d i) = d i := by
  simp only [Anchors.d, d, map_mul, map_sub, evalGerm_p, evalGerm_q, evalGerm_X]

@[simp] theorem evalGerm_v (i : Bool) (N : ℕ) : evalGerm (Anchors.v i N) = V i N := by
  simp only [Anchors.v, V, Polynomial.V, Polynomial.H, map_sum, map_mul, map_pow,
    evalGerm_p, evalGerm_q, evalGerm_X]

/-- The action of a polynomial vector field on the smooth local ring. -/
def induce (Y : VF) : Derivation ℝ R R :=
  D (field 0 Y) (Eventually.of_forall fun _ => (field_smooth 0 Y).contDiffAt)

theorem rep_induce (Y : VF) (f : R) :
    rep (induce Y f) =ᶠ[𝓝 0] fun y => fderiv ℝ (rep f) y (field 0 Y y) :=
  rep_D _ _ _

theorem induce_add (Y Z : VF) : induce (Y + Z) = induce Y + induce Z := by
  apply Derivation.ext
  intro f
  rw [Derivation.add_apply]
  apply SmoothGerm.ext
  filter_upwards [rep_induce (Y+Z) f, rep_add (induce Y f) (induce Z f),
    rep_induce Y f, rep_induce Z f] with y h hadd hy hz
  rw [h, hadd, hy, hz, field_add, map_add]

theorem induce_smul (a : Anchors.R) (Y : VF) :
    induce (a • Y) = evalGerm a • induce Y := by
  apply Derivation.ext
  intro f
  rw [Derivation.smul_apply, smul_eq_mul]
  apply SmoothGerm.ext
  filter_upwards [rep_induce (a • Y) f, rep_mul (evalGerm a) (induce Y f),
    rep_evalGerm a, rep_induce Y f] with y h hmul ha hy
  rw [h, hmul, ha, hy, field_smul, map_smul, smul_eq_mul]

theorem induce_partial (i : Coord) : induce (pderiv i : VF) = partialD i := rfl

/-- Polynomial evaluation intertwines both derivations, including at the level of germs. -/
theorem induce_eval (Y : VF) (a : Anchors.R) :
    induce Y (evalGerm a) = evalGerm (Y a) := by
  change D (field 0 Y) _ (valueOf a) = valueOf (Y a)
  unfold valueOf
  rw [D_mk]
  exact mk_eq.mpr (Eventually.of_forall fun y => ev_deriv 0 y Y a)

variable {N : ℕ} (hN : Even N)

/-- The minimal frame, prior to adjoining the N new generators. -/
def frame := GermFrame.system (system 0 hN) (skew hN)

theorem frame_D (i : Fin 8) : (frame hN).D i = induce (gen N i) := rfl

theorem frame_c (i j k : Fin 8) :
    (frame hN).c i j k = evalGerm (extend (structureVector N i j) k) := rfl

theorem D0 : (frame hN).D 0 =
    p false • partialD (.a false) + q false • partialD (.b false) := by
  rw [frame_D]
  change induce (Anchors.E false) = _
  rw [Anchors.E, induce_add, induce_smul, induce_smul, evalGerm_p, evalGerm_q,
    induce_partial, induce_partial]

theorem D1 : (frame hN).D 1 =
    p true • partialD (.a true) + q true • partialD (.b true) := by
  rw [frame_D]
  change induce (Anchors.E true) = _
  rw [Anchors.E, induce_add, induce_smul, induce_smul, evalGerm_p, evalGerm_q,
    induce_partial, induce_partial]

theorem D2 : (frame hN).D 2 = coord .z ^ 2 • partialD .z +
    (d false * P false N * P true N) • partialD (.s false) := by
  rw [frame_D]
  change induce (Anchors.T N) = _
  simp only [Anchors.T, induce_add, induce_smul, induce_partial, map_pow, map_mul,
    evalGerm_X, evalGerm_d, P]

theorem D3 : (frame hN).D 3 =
    d false • partialD (.s false) + d true • partialD (.s true) := by
  rw [frame_D]
  change induce Anchors.U = _
  simp only [Anchors.U, induce_add, induce_smul, induce_partial, evalGerm_d]

theorem D4 : (frame hN).D 4 = p false ^ N • partialD (.s false) := by
  rw [frame_D]
  change induce (Anchors.A false N) = _
  rw [Anchors.A, induce_smul, map_pow, evalGerm_p, induce_partial]

theorem D5 : (frame hN).D 5 = q false ^ N • partialD (.s false) := by
  rw [frame_D]
  change induce (Anchors.B false N) = _
  rw [Anchors.B, induce_smul, map_pow, evalGerm_q, induce_partial]

theorem D6 : (frame hN).D 6 = p true ^ N • partialD (.s true) := by
  rw [frame_D]
  change induce (Anchors.A true N) = _
  rw [Anchors.A, induce_smul, map_pow, evalGerm_p, induce_partial]

theorem D7 : (frame hN).D 7 = q true ^ N • partialD (.s true) := by
  rw [frame_D]
  change induce (Anchors.B true N) = _
  rw [Anchors.B, induce_smul, map_pow, evalGerm_q, induce_partial]

theorem br_one (x y : Fin 8 → R) :
    (frame hN).br x y 1 = (frame hN).rho x (y 1) - (frame hN).rho y (x 1) := by
  have hz (i j : Fin 8) : (frame hN).c i j 1 = 0 := by
    rw [frame_c]
    exact map_zero evalGerm
  simp only [FrameModel.Frame.br, hz, mul_zero, Finset.sum_const_zero, add_zero]

theorem br_two (x y : Fin 8 → R) :
    (frame hN).br x y 2 = (frame hN).rho x (y 2) - (frame hN).rho y (x 2) := by
  have hz (i j : Fin 8) : (frame hN).c i j 2 = 0 := by
    rw [frame_c]
    exact map_zero evalGerm
  simp only [FrameModel.Frame.br, hz, mul_zero, Finset.sum_const_zero, add_zero]

theorem br_three (x y : Fin 8 → R) :
    (frame hN).br x y 3 = (frame hN).rho x (y 3) - (frame hN).rho y (x 3) +
      (x 1 * y 2 - y 1 * x 2) * evalGerm (tau N) := by
  unfold FrameModel.Frame.br
  rw [Finset.sum_comm]
  simp only [frame_c, structure_U, map_sub, apply_ite evalGerm, map_zero,
    mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

/-- The coefficient of U of the action on a vertical syzygy. -/
theorem br_U (x k : Fin 8 → R) (h1 : k 1 = 0) (h2 : k 2 = 0)
    (hρ : (frame hN).rho k = 0) :
    (frame hN).br x k 3 = (frame hN).rho x (k 3) := by
  simp [br_three, h1, h2, hρ]

theorem rho_tau (x : Fin 8 → R) :
    (frame hN).rho x (evalGerm (tau N)) =
      x 0 * (V false N * V true N) + x 1 * evalGerm (Anchors.E true (tau N)) := by
  rw [FrameModel.Frame.rho_apply]
  simp only [frame_D, induce_eval, gen_tau hN, map_add, apply_ite evalGerm, map_zero,
    map_mul, evalGerm_v, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Formula (5.5) on the U coordinate, valid on all triples of smooth sections. -/
theorem jac_U (x y z : Fin 8 → R) :
    Jacobi.J (frame hN).br x y z 3 = det x y z * (V false N * V true N) :=
  jac_slot (frame hN).rho (frame hN).br _ _ _ (frame hN).anchor (br_one hN)
    (br_two hN) (br_three hN) (rho_tau hN) x y z

end SingFoli.GermModel
