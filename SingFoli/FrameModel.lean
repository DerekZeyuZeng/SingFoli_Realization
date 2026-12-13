import SingFoli.FreeFiber
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Lie–Rinehart brackets from frame equations

A finite family of derivations and skew structure functions gives a bracket
on a free module by the Leibniz rule. Compatibility with the anchor only
needs checking on the frame. Under this compatibility the Jacobiator is
tensorial, so the frame Jacobi equations suffice on arbitrary sections.

Two frames with the same image give presentations of the very same module
of derivations. In particular one may compare a strict frame with a minimal
one without having to assume the latter satisfies Jacobi.
-/

noncomputable section
namespace SingFoli.FrameModel
open SingFoli.Jacobi

/-- A frame with anchor-compatible structure functions, before imposing Jacobi. -/
structure Frame (R I : Type*) [CommRing R] [Algebra ℝ R] [Fintype I] where
  D : I → Derivation ℝ R R
  c : I → I → I → R
  skew : ∀ i j k, c i j k = -c j i k
  compatible : ∀ i j (f : R), (∑ k, c i j k * D k f) = D i (D j f) - D j (D i f)

namespace Frame
variable {R I : Type*} [CommRing R] [Algebra ℝ R] [Fintype I] (F : Frame R I)

/-- The anchor on all sections. -/
def rho : (I → R) →ₗ[R] Derivation ℝ R R where
  toFun x := ∑ i, x i • F.D i
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply]

theorem rho_apply (x : I → R) (f : R) : F.rho x f = ∑ i, x i * F.D i f := by
  let ev : Derivation ℝ R R →+ R := {
    toFun := fun D => D f
    map_add' := fun _ _ => rfl
    map_zero' := rfl }
  change ev (∑ i, x i • F.D i) = _
  rw [map_sum]
  rfl

/-- Bracket with both coefficient derivative terms included. -/
def br (x y : I → R) (k : I) : R :=
  F.rho x (y k) - F.rho y (x k) + ∑ i, ∑ j, x i * y j * F.c i j k

def nested (i j k l : I) : R :=
  F.D i (F.c j k l) + ∑ m, F.c j k m * F.c i m l

def Strict : Prop :=
  ∀ i j k l, F.nested i j k l + F.nested j k i l + F.nested k i j l = 0

def Point (ε : R →ₐ[ℝ] ℝ) : Prop := ∀ i f, ε (F.D i f) = 0

theorem br_add (x y z : I → R) : F.br x (y + z) = F.br x y + F.br x z := by
  funext k
  simp only [br, Pi.add_apply, map_add, Derivation.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib]
  abel

theorem br_skew (x y : I → R) : F.br x y = -F.br y x := by
  funext k
  have sum :
      (∑ i, ∑ j, x i * y j * F.c i j k) = -(∑ i, ∑ j, y i * x j * F.c i j k) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [F.skew i j k, mul_comm (x i), mul_neg]
  simp only [br, Pi.neg_apply, sum]
  abel

theorem alt : Alternating F.br where
  add := F.br_add
  skew := F.br_skew
  diag x := by
    have h : (2 : ℝ) • F.br x x = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (F.br_skew x x)
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem leibniz (x y : I → R) (r : R) :
    F.br x (r • y) = r • F.br x y + F.rho x r • y := by
  funext k
  have sum :
      (∑ i, ∑ j, x i * (r * y j) * F.c i j k) =
        r * ∑ i, ∑ j, x i * y j * F.c i j k := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [br, Pi.smul_apply, Pi.add_apply, map_smul, Derivation.smul_apply,
    smul_eq_mul, Derivation.leibniz, sum]
  ring

section Basis
variable [DecidableEq I]

/-- A free frame vector. -/
def e (i : I) : I → R := Pi.single i 1

@[simp] theorem rho_unit (i : I) : F.rho (e i) = F.D i := by
  change (∑ j, (e i : I → R) j • F.D j) = _
  rw [Finset.sum_eq_single i]
  · simp [e]
  · intro j _ hj
    simp [e, hj]
  · simp

omit [Fintype I] in
private theorem deriv_e (D : Derivation ℝ R R) (i k : I) : D ((e i : I → R) k) = 0 := by
  by_cases h : k = i
  · subst k
    simp [e]
  · simp [e, h]

theorem br_e (i : I) (y : I → R) (k : I) :
    F.br (e i) y k = F.D i (y k) + ∑ j, y j * F.c i j k := by
  rw [br, F.rho_unit, deriv_e, sub_zero, Finset.sum_eq_single i]
  · simp [e]
  · intro j _ hj
    simp [e, hj]
  · simp

@[simp] theorem br_unit (i j : I) : F.br (e i) (e j) = F.c i j := by
  funext k
  rw [F.br_e, deriv_e, zero_add, Finset.sum_eq_single j]
  · simp [e]
  · intro m _ hm
    simp [e, hm]
  · simp

theorem br_nested (i j k l : I) :
    F.br (e i) (F.br (e j) (e k)) l = F.nested i j k l := by
  rw [F.br_unit, F.br_e]
  rfl

omit [Algebra ℝ R] [Fintype I] in
private theorem single_smul (i : I) (r : R) : Pi.single i r = r • (e i : I → R) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [e]
  · simp [e, h]

end Basis

private def PairOK (x y : I → R) : Prop := ∀ f : R,
  F.rho (F.br x y) f = F.rho x (F.rho y f) - F.rho y (F.rho x f)

private theorem pair_swap (x y : I → R) (h : F.PairOK x y) : F.PairOK y x := by
  intro f
  rw [F.br_skew y x, map_neg, Derivation.neg_apply, h, neg_sub]

private theorem pair_extend [DecidableEq I] (x : I → R)
    (h : ∀ i, F.PairOK x (e i)) (y : I → R) : F.PairOK x y := by
  induction y using Pi.single_induction with
  | zero =>
    intro f
    have hz : F.br x 0 = 0 := by simpa using F.leibniz x 0 0
    simp [hz]
  | add u v hu hv =>
    intro f
    simp only [br_add, map_add, Derivation.add_apply, hu f, hv f]
    abel
  | single i r =>
    intro f
    rw [single_smul]
    simp only [leibniz, map_add, map_smul, Derivation.add_apply, Derivation.smul_apply,
      smul_eq_mul, Derivation.leibniz, h i f]
    ring

/-- Compatibility on the frame implies compatibility on arbitrary sections. -/
theorem anchor (x y : I → R) (f : R) :
    F.rho (F.br x y) f = F.rho x (F.rho y f) - F.rho y (F.rho x f) := by
  classical
  have hb (i j : I) : F.PairOK (e i) (e j) := by
    intro g
    rw [F.br_unit, F.rho_unit, F.rho_unit, F.rho_apply, F.compatible]
  exact F.pair_extend x (fun i => F.pair_swap _ _ (F.pair_extend _ (hb i) x)) y f

theorem rho_br (x y : I → R) : F.rho (F.br x y) = ⁅F.rho x, F.rho y⁆ := by
  apply Derivation.ext
  intro f
  rw [Derivation.commutator_apply, F.anchor]

theorem jac_kernel (x y z : I → R) : J F.br x y z ∈ LinearMap.ker F.rho := by
  rw [LinearMap.mem_ker]
  apply Derivation.ext
  intro f
  simp only [J, map_add, Derivation.add_apply, F.anchor, map_sub, Derivation.zero_apply]
  abel

/-- The Jacobiator is tensorial in its last argument. -/
theorem jac_smul (x y z : I → R) (r : R) :
    J F.br x y (r • z) = r • J F.br x y z := by
  simp only [curvature F.alt, F.leibniz, F.br_add, F.anchor, sub_smul, smul_sub]
  abel

private theorem jac_extend [DecidableEq I] (x y : I → R)
    (h : ∀ i, J F.br x y (e i) = 0) (z : I → R) : J F.br x y z = 0 := by
  induction z using Pi.single_induction with
  | zero => simpa using F.jac_smul x y 0 0
  | add u v hu hv =>
    have he : J F.br x y (u + v) = J F.br x y u + J F.br x y v := by
      simp only [curvature F.alt, F.br_add]
      abel
    rw [he, hu, hv, add_zero]
  | single i r => rw [single_smul, F.jac_smul, h, smul_zero]

/-- The frame Jacobi equations suffice on the entire free module. -/
theorem jacobi (hs : F.Strict) (x y z : I → R) : J F.br x y z = 0 := by
  classical
  refine F.jac_extend x y ?_ z
  intro k
  rw [cyclic]
  refine F.jac_extend y (e k) ?_ x
  intro i
  rw [cyclic]
  refine F.jac_extend (e k) (e i) ?_ y
  intro j
  funext l
  simp only [J, Pi.add_apply, Pi.zero_apply, F.br_nested]
  exact hs k i j l

variable (ε : R →ₐ[ℝ] ℝ)

theorem point_rho (hp : F.Point ε) (x : I → R) (f : R) : ε (F.rho x f) = 0 := by
  unfold Point at hp
  simp [F.rho_apply, hp]

theorem abelian (hp : F.Point ε) (hc : ∀ i j k, ε (F.c i j k) = 0)
    (x y : I → R) (k : I) : ε (F.br x y k) = 0 := by
  simp [br, F.point_rho ε hp, hc]

/-- Convert a point leaf to a cover in the sense of §3. -/
def cover (hp : F.Point ε) : Cover (RingHom.ker ε) (I → R) where
  K := LinearMap.ker F.rho
  br := F.br
  alt := F.alt
  symbol x r := F.rho x r
  leibniz := F.leibniz
  anchor := F.anchor
  point x r := (RingHom.mem_ker (f := ε)).mpr (F.point_rho ε hp x r)
  vertical k hk r := by
    rw [LinearMap.mem_ker] at hk
    rw [hk, Derivation.zero_apply]
  stable x k hk := by
    rw [LinearMap.mem_ker] at hk
    rw [LinearMap.mem_ker, F.rho_br, hk, lie_zero]
  jac := F.jac_kernel

theorem minimal (hp : F.Point ε) (h : ∀ x, F.rho x = 0 → ∀ i, ε (x i) = 0) :
    (F.cover ε hp).Minimal :=
  fun x hx => (FreeFiber.mem_iff ε I x).mpr (h x hx)

/-- The bracket on the image is the commutator of derivations. -/
def imageBracket (u v : LinearMap.range F.rho) : LinearMap.range F.rho :=
  ⟨⁅u.val, v.val⁆, by
    obtain ⟨x, hx⟩ := u.property
    obtain ⟨y, hy⟩ := v.property
    exact ⟨F.br x y, by rw [F.rho_br, hx, hy]⟩⟩

def imageSymbol (u : LinearMap.range F.rho) (r : R) := u.val r

variable {I' : Type*} [Fintype I']

/-- Present the target frame's image by another frame with the same image.
The equality here is equality of submodules, including all coefficients. -/
def presentationOfRange (G : Frame R I') (ε : R →ₐ[ℝ] ℝ)
    (hp : F.Point ε) (h : LinearMap.range F.rho = LinearMap.range G.rho) :
    Presentation (F.cover ε hp) G.imageBracket G.imageSymbol where
  p := F.rho.codRestrict (LinearMap.range G.rho)
    (fun x => h ▸ LinearMap.mem_range_self F.rho x)
  onto := by
    intro y
    have hy : y.val ∈ LinearMap.range F.rho := h.symm ▸ y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  kernel x := by
    change F.rho x = 0 ↔ _
    exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩
  brackets x y := Subtype.ext (F.rho_br x y)
  symbols _ _ := rfl

def presentation (hp : F.Point ε) :
    Presentation (F.cover ε hp) F.imageBracket F.imageSymbol :=
  F.presentationOfRange F ε hp rfl

end Frame
end SingFoli.FrameModel
