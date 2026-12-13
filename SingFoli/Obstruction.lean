import SingFoli.Jacobi
import SingFoli.Rank
import SingFoli.Syzygy

/-!
# From a projective presentation to the lower bound

This module composes the cochain comparison of §3, the monomial case of §4,
and the residue action from §5. The remaining geometric input is explicit:
the reduced map from first syzygies to the common annihilator must respect the
two operators and carry the ternary cochain to the specified volume form.
-/

noncomputable section
namespace SingFoli.Obstruction

open Jacobi Koszul Syzygy Syzygy.ResidueAction Module

variable {k V M : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup M] [Module k M] {N : ℕ} [NeZero N]

section Cochain

variable {B : Type*} [LieRing B] [LieAlgebra k B]

/-- Bundle a skew form given by the linearity identities on its second input. -/
private def form (D : B → B → M) (sk : ∀ x y, D x y = -D y x)
    (ha : ∀ x y z, D x (y+z) = D x y + D x z)
    (hs : ∀ x y (r : k), D x (r • y) = r • D x y) :
    B →ₗ[k] B →ₗ[k] M where
  toFun x := { toFun := D x, map_add' := ha x, map_smul' := fun r y => hs x y r }
  map_add' x y := by
    ext z
    change D (x+y) z = D x z + D y z
    rw [sk, ha, neg_add, ← sk, ← sk]
  map_smul' r x := by
    ext z
    change D (r • x) z = r • D x z
    rw [sk, hs, ← smul_neg, ← sk]

/-- Apply a coefficient morphism to the cyclic formula, then extract every
coefficient of the monomial quotient. -/
theorem exact_of_primitive (a b t : B →ₗ[k] k) (act : B → M → M)
    (D : B → B → M) (sk : ∀ x y, D x y = -D y x)
    (ha : ∀ x y z, D x (y+z) = D x y + D x z)
    (hs : ∀ x y (r : k), D x (r • y) = r • D x y)
    (σ : M →ₗ[k] (Grid N → k))
    (he : ∀ x m, σ (act x m) = a x • t₁ k N (σ m) + b x • t₂ k N (σ m))
    (hj : ∀ x y z, σ (d₂ (fun x y : B => ⁅x,y⁆) act D x y z) =
      volume a b t x y z • monomials k N (0,0)) :
    Exact N a b t := by
  let u := fun i j => (form D sk ha hs).compr₂ ((atIndex k N i j).comp σ)
  have ev (i j) (x y : B) : u i j x y = coeff (σ (D x y)) i j := rfl
  refine ⟨u, ?_, ?_⟩
  · intro i j x y
    change (atIndex k N i j) (σ (D x y)) = -((atIndex k N i j) (σ (D y x)))
    rw [sk x y, map_neg, map_neg]
  intro i j hi hj' x y z
  have eqn := congrArg (atIndex k N i j) (hj x y z)
  simp only [d₂, map_add, he, map_smul, smul_eq_mul, atIndex_apply,
    coeff_t₁ _ i j hi, coeff_t₂ _ i j hj', coeff_monomials, Fin.val_zero,
    mul_ite, mul_one, mul_zero] at eqn
  unfold differential action
  simp only [ev, sk ⁅x,y⁆ z, sk ⁅y,z⁆ x, sk ⁅z,x⁆ y, map_neg]
  have neg (m : Grid N → k) : coeff (-m) i j = -coeff m i j :=
    map_neg (atIndex k N i j) m
  simp only [neg, mul_ite, mul_zero]
  convert eqn using 1
  abel

end Cochain

section Presentation

variable [CharZero k] {R H L P : Type*} [CommRing R] [Algebra k R]
  [AddCommGroup H] [Module R H] [AddCommGroup L] [Module R L]
  [AddCommGroup P] [Module R P] {I : Ideal R}
  {A : Cover I L} {C : Cover I H} {br : P → P → P} {symb : P → R → R}

private def fiberRing (A : Cover I L) (hj : ∀ x y z, J A.bracket x y z = 0) :
    LieRing (Fiber I L) where
  bracket := A.bracket
  lie_self := A.bracket_alt.diag
  lie_add := A.bracket_alt.add
  add_lie := A.bracket_alt.add_left
  leibniz_lie x y z := by
    have h := hj x y z
    rw [curvature A.bracket_alt, sub_eq_zero, sub_eq_iff_eq_add] at h
    exact h

variable [Module k (Fiber I L)] [IsScalarTower k R (Fiber I L)]
  [Module k (Fiber I H)] [IsScalarTower k R (Fiber I H)]
  [Module k (Fiber I C.K)] [IsScalarTower k R (Fiber I C.K)]

private def fiberAlgebra (A : Cover I L) (hj : ∀ x y z, J A.bracket x y z = 0) :
    letI := fiberRing A hj
    LieAlgebra k (Fiber I L) :=
  letI := fiberRing A hj
  { toModule := inferInstance
    lie_smul := fun r x y => by
      change A.bracket x (r • y) = r • A.bracket x y
      simpa only [IsScalarTower.algebraMap_smul] using
        A.bracket_smul x y (algebraMap k R r) }

/-- The lower bound for any strict projective presentation of the same quotient,
given the reduced coefficient calculation of Proposition 5.3. This theorem
does not assume a primitive, a Lie extension, or any dimension estimate on its kernel. -/
theorem rank_of_presentation [Module.Projective R L] [FiniteDimensional k (Fiber I L)]
    (source : Presentation A br symb) (target : Presentation C br symb)
    (hC : C.Minimal) (strict : ∀ x y z, J A.br x y z = 0)
    (abelian : ∀ x y, C.bracket x y = 0) (dim : finrank k (Fiber I H) = 8)
    (a b t : Fiber I H →ₗ[k] k)
    (ind : letI := fiberRing C (C.bracket_jacobi hC)
           letI := fiberAlgebra (k := k) C (C.bracket_jacobi hC)
           Independent a b t)
    (W : ResidueAction k V N) (f : Fiber I C.K →ₗ[k] V)
    (hg : ∀ x m, f (C.action x m) =
      a x • W.E₁ (f m) + b x • W.E₂ (f m))
    (ho : letI := fiberRing C (C.bracket_jacobi hC)
          letI := fiberAlgebra (k := k) C (C.bracket_jacobi hC)
          ∀ x y z, f (C.ternary x y z) = volume a b t x y z • W.basis (0,0)) :
    8 + N ≤ finrank k (Fiber I L) := by
  have jacA : ∀ x y z, J A.bracket x y z = 0 := by
    intro x y z
    obtain ⟨u,rfl⟩ := red_surj I x
    obtain ⟨v,rfl⟩ := red_surj I y
    obtain ⟨w,rfl⟩ := red_surj I z
    simp only [J, A.bracket_red, ← map_add]
    exact (congrArg (red I) (strict u v w)).trans (map_zero _)
  letI := fiberRing A jacA
  letI := fiberAlgebra (k := k) A jacA
  letI := fiberRing C (C.bracket_jacobi hC)
  letI := fiberAlgebra (k := k) C (C.bracket_jacobi hC)
  letI : IsLieAbelian (Fiber I H) := ⟨abelian⟩
  obtain ⟨π,sur,hom,D,_,sk,ha,hs,eqn⟩ := source.obstruction target hC strict
  let p : Fiber I L →ₗ⁅k⁆ Fiber I H :=
    { π.restrictScalars k with map_lie' := fun {x y} => (hom x y).symm }
  apply eight_plus (Nat.pos_of_ne_zero (NeZero.ne N)) ind p sur dim
  apply exact_of_primitive _ _ _ (fun u => C.action (π u)) D sk ha
    (fun x y r => by
      simpa only [IsScalarTower.algebraMap_smul] using hs x y (algebraMap k R r))
    (W.coordinates.toLinearMap.comp f)
  · intro x m
    change W.coordinates (f (C.action (π x) m)) =
      a (π x) • t₁ k N (W.coordinates (f m)) + b (π x) • t₂ k N (W.coordinates (f m))
    rw [hg, map_add, map_smul, map_smul, W.coordinates_first, W.coordinates_second]
  · intro x y z
    change W.coordinates (f (d₂ A.bracket (fun u => C.action (π u)) D x y z)) =
      volume a b t (π x) (π y) (π z) • monomials k N (0,0)
    rw [← eqn, ho, map_smul, ← W.orbit_origin, coordinates_orbit]

end Presentation

end SingFoli.Obstruction
