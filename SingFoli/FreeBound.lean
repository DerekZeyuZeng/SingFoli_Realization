import SingFoli.Obstruction
import SingFoli.FreeFiber
import SingFoli.Descent

/-!
# The lower bound in coordinates

For a free presentation, the residue map can be specified on sections of
the kernel. This statement removes the need to construct maps on quotients,
prove that the coordinate forms are independent or identify either fiber
dimension separately.
-/

noncomputable section

namespace SingFoli.Obstruction

open Jacobi Syzygy

variable {k R V P : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [AddCommGroup V] [Module k V] [AddCommGroup P] [Module R P]
  {N r : ℕ} [NeZero N] (ε : R →ₐ[k] k)
  {A : Cover (RingHom.ker ε) (Fin r → R)} {C : Cover (RingHom.ker ε) (Fin 8 → R)}
  {br : P → P → P} {symb : P → R → R}

/-- Evaluation of the first three coordinate covectors on the oriented triple. -/
def det₃ (x y z : Fin 8 → R) : k :=
  ε (x 0) * (ε (y 1) * ε (z 2) - ε (z 1) * ε (y 2)) +
  ε (y 0) * (ε (z 1) * ε (x 2) - ε (x 1) * ε (z 2)) +
  ε (z 0) * (ε (x 1) * ε (y 2) - ε (y 1) * ε (x 2))

/-- The raw data on a free cover used by the obstruction argument. In
particular the coefficient map need not be assumed surjective. -/
theorem rank_of_free_presentation
    (source : Presentation A br symb) (target : Presentation C br symb)
    (minimal : ∀ x ∈ C.K, ∀ i, ε (x i) = 0)
    (strict : ∀ x y z, J A.br x y z = 0)
    (abelian : ∀ x y i, ε (C.br x y i) = 0)
    (W : ResidueAction k V N) (f : C.K → V)
    (ha : ∀ x y, f (x+y) = f x + f y)
    (hs : ∀ (s : R) x, f (s • x) = ε s • f x)
    (act : ∀ x m, f (C.actK x m) =
      ε (x 0) • W.E₁ (f m) + ε (x 1) • W.E₂ (f m))
    (jac : ∀ x y z, f (C.jacK x y z) = det₃ ε x y z • W.basis (0,0)) :
    8 + N ≤ r := by
  let I := RingHom.ker ε
  let e := FreeFiber.equiv ε (Fin 8)
  let a (i : Fin 8) := (LinearMap.proj i : (Fin 8 → k) →ₗ[k] k).comp e.toLinearMap
  have coord (i : Fin 8) (x : Fin 8 → R) : a i (red I x) = ε (x i) :=
    congrFun (FreeFiber.equiv_red ε (Fin 8) x) i
  have hC : C.Minimal := fun x hx => (FreeFiber.mem_iff ε (Fin 8) x).mpr (minimal x hx)
  have hab : ∀ x y, C.bracket x y = 0 := by
    intro x y
    obtain ⟨u,rfl⟩ := red_surj I x
    obtain ⟨v,rfl⟩ := red_surj I y
    rw [C.bracket_red]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((FreeFiber.mem_iff ε (Fin 8) _).mpr (abelian u v))
  have dim (n : ℕ) : Module.finrank k (Fiber I (Fin n → R)) = n :=
    (FreeFiber.finrank_eq ε (Fin n)).trans (Fintype.card_fin n)
  letI : FiniteDimensional k (Fiber I (Fin r → R)) :=
    FreeFiber.finite ε (Fin r)
  obtain ⟨g,hg⟩ := Descent.descend ε f ha hs
  suffices h : 8 + N ≤ Module.finrank k (Fiber I (Fin r → R)) by rwa [dim] at h
  refine rank_of_presentation source target hC strict hab (dim 8) (a 0) (a 1) (a 2)
    ?_ W g ?_ ?_
  · refine ⟨red I (Pi.single 0 1), red I (Pi.single 1 1), red I (Pi.single 2 1), ?_⟩
    repeat rw [coord]
    simp [Pi.single_apply]
  · intro x m
    obtain ⟨u,rfl⟩ := red_surj I x
    obtain ⟨v,rfl⟩ := red_surj I m
    rw [C.action_red, hg, hg, coord, coord, act]
  · intro x y z
    obtain ⟨u,rfl⟩ := red_surj I x
    obtain ⟨v,rfl⟩ := red_surj I y
    obtain ⟨w,rfl⟩ := red_surj I z
    rw [C.ternary_red, hg, jac]
    unfold Koszul.volume det₃
    repeat rw [coord]

end SingFoli.Obstruction
