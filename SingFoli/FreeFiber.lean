import SingFoli.Jacobi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Fibers of free presentations

For an augmented algebra, the quotient by the augmentation ideal times a
finite free module is evaluated coordinatewise. In particular the dimension
used in the isotropy bound is the cardinality of the original frame.
-/

noncomputable section
namespace SingFoli.FreeFiber

open Jacobi
open scoped Pointwise

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
  (ε : R →ₐ[k] k) (I : Type*) [Fintype I]

/-- A tuple belongs to the product submodule precisely when every entry
belongs to the augmentation ideal. -/
theorem mem_iff (x : I → R) :
    x ∈ RingHom.ker ε • (⊤ : Submodule R (I → R)) ↔ ∀ i, ε (x i) = 0 := by
  classical
  constructor
  · intro h
    refine Submodule.smul_induction_on h ?_ ?_
    · intro r hr v _ i
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, (RingHom.mem_ker (f := ε)).mp hr, zero_mul]
    · intro v w hv hw i
      rw [Pi.add_apply, map_add, hv i, hw i, add_zero]
  · intro h
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ ?_
    intro i _
    have he : Pi.single i (x i) = x i • (Pi.single i 1 : I → R) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [hj]
    rw [he]
    exact Submodule.smul_mem_smul ((RingHom.mem_ker (f := ε)).mpr (h i)) Submodule.mem_top

theorem red_eq_iff (x y : I → R) :
    red (RingHom.ker ε) x = red (RingHom.ker ε) y ↔ ∀ i, ε (x i) = ε (y i) := by
  rw [Jacobi.red_eq, mem_iff ε I]
  simp only [Pi.sub_apply, map_sub, sub_eq_zero]

private def eval (v : Fiber (RingHom.ker ε) (I → R)) : I → k :=
  fun i => ε ((Function.surjInv (red_surj (RingHom.ker ε)) v) i)

private theorem eval_red (x : I → R) :
    eval ε I (red (RingHom.ker ε) x) = fun i => ε (x i) := by
  funext i
  exact (red_eq_iff ε I _ _).mp
    (Function.rightInverse_surjInv (red_surj (RingHom.ker ε)) (red (RingHom.ker ε) x)) i

/-- The linear equivalence induced by the augmentation on every entry. -/
def equiv : Fiber (RingHom.ker ε) (I → R) ≃ₗ[k] (I → k) where
  toFun := eval ε I
  invFun y := red (RingHom.ker ε) (fun i => algebraMap k R (y i))
  left_inv v := by
    obtain ⟨x,rfl⟩ := red_surj (RingHom.ker ε) v
    rw [eval_red, red_eq_iff ε I]
    intro i
    exact ε.commutes (ε (x i))
  right_inv y := by
    rw [eval_red]
    funext i
    exact ε.commutes (y i)
  map_add' v w := by
    obtain ⟨x,rfl⟩ := red_surj (RingHom.ker ε) v
    obtain ⟨y,rfl⟩ := red_surj (RingHom.ker ε) w
    rw [← map_add, eval_red, eval_red, eval_red]
    funext i
    exact map_add ε _ _
  map_smul' a v := by
    obtain ⟨x,rfl⟩ := red_surj (RingHom.ker ε) v
    rw [← IsScalarTower.algebraMap_smul R a, ← map_smul, eval_red, eval_red]
    funext i
    change ε (algebraMap k R a * x i) = a * ε (x i)
    rw [map_mul, ε.commutes]
    rfl

@[simp] theorem equiv_red (x : I → R) :
    equiv ε I (red (RingHom.ker ε) x) = fun i => ε (x i) := eval_red ε I x

theorem finite : Module.Finite k (Fiber (RingHom.ker ε) (I → R)) :=
  Module.Finite.equiv (equiv ε I).symm

theorem finrank_eq :
    Module.finrank k (Fiber (RingHom.ker ε) (I → R)) = Fintype.card I :=
  (equiv ε I).finrank_eq.trans (Module.finrank_pi k)

end SingFoli.FreeFiber
