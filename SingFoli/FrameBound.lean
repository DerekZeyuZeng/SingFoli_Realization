import SingFoli.FreeBound
import SingFoli.FrameModel

/-!
# The first syzygy quotient and the rank bound for frames

The hypotheses on the coefficient functional involve the fourth coordinate
(the U coefficient) of actual sections. They are imposed only on syzygies,
except for the formula on the Jacobiator, which is itself a syzygy. The map
on the residue fiber and its surjectivity are consequences.
-/

noncomputable section
namespace SingFoli.FrameModel.Frame
open SingFoli.Jacobi SingFoli.Syzygy SingFoli.Syzygy.ResidueAction
open SingFoli.Obstruction

variable {R V : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup V] [Module ℝ V]
  {r N : ℕ} [NeZero N] (A : Frame R (Fin 8)) (B : Frame R (Fin r)) (ε : R →ₐ[ℝ] ℝ)

/-- Apply the cochain obstruction to two frames with the same anchor image.
The source Jacobi identity on arbitrary sections follows from the frame equations.
The minimal target need only have vanishing structure functions at the point. -/
theorem rank_bound
    (hpA : A.Point ε) (hpB : B.Point ε) (hB : B.Strict)
    (heq : LinearMap.range B.rho = LinearMap.range A.rho)
    (hmin : ∀ x, A.rho x = 0 → ∀ i, ε (x i) = 0)
    (hab : ∀ i j k, ε (A.c i j k) = 0)
    (W : ResidueAction ℝ V N) (f : R →ₗ[ℝ] V)
    (hs : ∀ (s : R) x, A.rho x = 0 → f (s * x 3) = ε s • f (x 3))
    (act : ∀ x m, A.rho m = 0 → f (A.br x m 3) =
      ε (x 0) • W.E₁ (f (m 3)) + ε (x 1) • W.E₂ (f (m 3)))
    (jac : ∀ x y z, f (J A.br x y z 3) = det₃ ε x y z • W.basis (0,0)) :
    8 + N ≤ r := by
  exact rank_of_free_presentation ε (B.presentationOfRange A ε hpB heq)
    (A.presentation ε hpA) hmin (B.jacobi hB) (A.abelian ε hpA hab) W
    (fun m => f (m.val 3)) (fun x y => map_add f (x.val 3) (y.val 3))
    (fun s m => hs s m.val m.property) (fun x m => act x m.val m.property) jac

/-- Descent of the U coefficient gives a surjective equivariant map on the
first syzygy fiber. We use the Jacobiator of the first three basis vectors
to put the cyclic generator in the range. -/
theorem residue_surjection (hpA : A.Point ε)
    (W : ResidueAction ℝ V N) (f : R →ₗ[ℝ] V)
    (hs : ∀ (s : R) x, A.rho x = 0 → f (s * x 3) = ε s • f (x 3))
    (act : ∀ x m, A.rho m = 0 → f (A.br x m 3) =
      ε (x 0) • W.E₁ (f (m 3)) + ε (x 1) • W.E₂ (f (m 3)))
    (jac : ∀ x y z, f (J A.br x y z 3) = det₃ ε x y z • W.basis (0,0)) :
    ∃ σ : Fiber (RingHom.ker ε) (LinearMap.ker A.rho) →ₗ[ℝ] V, Function.Surjective σ ∧
      (∀ m : LinearMap.ker A.rho, σ (red (RingHom.ker ε) m) = f (m.val 3)) ∧
      (∀ x m, σ ((A.cover ε hpA).action (red (RingHom.ker ε) x) m) =
        ε (x 0) • W.E₁ (σ m) + ε (x 1) • W.E₂ (σ m)) ∧
      ∀ x y z, σ ((A.cover ε hpA).ternary (red (RingHom.ker ε) x)
        (red (RingHom.ker ε) y) (red (RingHom.ker ε) z)) =
          det₃ ε x y z • W.basis (0,0) := by
  let C := A.cover ε hpA
  let M := RingHom.ker ε
  obtain ⟨σ,hσ⟩ := Descent.descend ε (fun m : C.K => f (m.val 3))
    (fun x y => map_add f (x.val 3) (y.val 3)) (fun s m => hs s m.val m.property)
  have action (x : Fin 8 → R) (m : Fiber M C.K) :
      σ (C.action (red M x) m) = ε (x 0) • W.E₁ (σ m) + ε (x 1) • W.E₂ (σ m) := by
    obtain ⟨v,rfl⟩ := red_surj M m
    rw [C.action_red, hσ, hσ]
    exact act x v.val v.property
  have ternary (x y z : Fin 8 → R) :
      σ (C.ternary (red M x) (red M y) (red M z)) = det₃ ε x y z • W.basis (0,0) := by
    rw [C.ternary_red, hσ]
    exact jac x y z
  refine ⟨σ, ?_, hσ, action, ternary⟩
  apply LinearMap.range_eq_top.mp
  apply W.cyclic
  · refine ⟨C.ternary (red M (e 0)) (red M (e 1)) (red M (e 2)), ?_⟩
    rw [ternary]
    simp [det₃, e, Pi.single_apply]
  · rintro _ ⟨m, rfl⟩
    refine ⟨C.action (red M (e 0)) m, ?_⟩
    rw [action]
    simp [e, Pi.single_apply]
  · rintro _ ⟨m, rfl⟩
    refine ⟨C.action (red M (e 1)) m, ?_⟩
    rw [action]
    simp [e, Pi.single_apply]

/-- Proposition 5.3 in monomial coordinates. The target is the vector space
of coefficients of polynomials truncated at exponent N in each variable. -/
theorem coefficient_quotient (hpA : A.Point ε)
    (W : ResidueAction ℝ V N) (f : R →ₗ[ℝ] V)
    (hs : ∀ (s : R) x, A.rho x = 0 → f (s * x 3) = ε s • f (x 3))
    (act : ∀ x m, A.rho m = 0 → f (A.br x m 3) =
      ε (x 0) • W.E₁ (f (m 3)) + ε (x 1) • W.E₂ (f (m 3)))
    (jac : ∀ x y z, f (J A.br x y z 3) = det₃ ε x y z • W.basis (0,0)) :
    ∃ σ : Fiber (RingHom.ker ε) (LinearMap.ker A.rho) →ₗ[ℝ] (Grid N → ℝ),
      Function.Surjective σ ∧
      (∀ m : LinearMap.ker A.rho, σ (red (RingHom.ker ε) m) = W.coordinates (f (m.val 3))) ∧
      (∀ x m, σ ((A.cover ε hpA).action (red (RingHom.ker ε) x) m) =
        ε (x 0) • t₁ ℝ N (σ m) + ε (x 1) • t₂ ℝ N (σ m)) ∧
      ∀ x y z, σ ((A.cover ε hpA).ternary (red (RingHom.ker ε) x)
        (red (RingHom.ker ε) y) (red (RingHom.ker ε) z)) =
          det₃ ε x y z • monomials ℝ N (0,0) := by
  obtain ⟨g, sur, ev, action, ternary⟩ := A.residue_surjection ε hpA W f hs act jac
  refine ⟨W.coordinates.toLinearMap.comp g, W.coordinates.surjective.comp sur, ?_, ?_, ?_⟩
  · intro m
    exact congrArg W.coordinates (ev m)
  · intro x m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, action, map_add, map_smul,
      W.coordinates_first, W.coordinates_second]
  · intro x y z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ternary, map_smul, ← W.orbit_origin,
      W.coordinates_orbit]

end SingFoli.FrameModel.Frame
