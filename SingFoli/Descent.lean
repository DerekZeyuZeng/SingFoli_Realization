import SingFoli.Jacobi
import Mathlib.Algebra.Algebra.Tower
import Mathlib.RingTheory.Ideal.Maps

/-!
# Descent to the residue fiber

An additive map transforming scalars by an augmentation annihilates the product
of its kernel with the whole source module. It therefore factors uniquely through
the residue fiber. No finite generation or freeness hypothesis on the source is needed.
-/

namespace SingFoli.Descent

open SingFoli.Jacobi

variable {k R M V : Type*} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [AddCommGroup V] [Module k V]
  (ε : R →ₐ[k] k) [Module k (Fiber (RingHom.ker ε) M)]
  [IsScalarTower k R (Fiber (RingHom.ker ε) M)]

omit [IsScalarTower k R (Fiber (RingHom.ker ε) M)] in
/-- The map on the fiber is determined by its composite with reduction. -/
theorem fiber_ext {g h : Fiber (RingHom.ker ε) M →ₗ[k] V}
    (he : ∀ x, g (red (RingHom.ker ε) x) = h (red (RingHom.ker ε) x)) : g = h := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := red_surj (RingHom.ker ε) y
  exact he x

/-- The factorization of an additive map with scalar action through `ε`. -/
theorem descend (f : M → V) (ha : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (r : R) x, f (r • x) = ε r • f x) :
    ∃ g : Fiber (RingHom.ker ε) M →ₗ[k] V, ∀ x, g (red (RingHom.ker ε) x) = f x := by
  let I := RingHom.ker ε
  have hz {x : M} (hx : x ∈ I • (⊤ : Submodule R M)) : f x = 0 := by
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr y _
      have he : ε r = 0 := RingHom.mem_ker.mp hr
      rw [hs, he, zero_smul]
    · intro u v hu hv
      rw [ha, hu, hv, add_zero]
  have equal {x y : M} (h : red I x = red I y) : f x = f y := by
    have hxy := hz (red_eq.mp h)
    calc
      f x = f (x - y + y) := by rw [sub_add_cancel]
      _ = f y := by rw [ha, hxy, zero_add]
  let G (y : Fiber I M) := f (Function.surjInv (red_surj I) y)
  have hG (x : M) : G (red I x) = f x :=
    equal (Function.surjInv_eq (red_surj I) (red I x))
  refine ⟨{ toFun := G, map_add' := ?_, map_smul' := ?_ }, hG⟩
  · intro x y
    obtain ⟨u, rfl⟩ := red_surj I x
    obtain ⟨v, rfl⟩ := red_surj I y
    rw [← map_add, hG, hG, hG, ha]
  · intro c y
    obtain ⟨v, rfl⟩ := red_surj I y
    change G (c • red I v) = c • G (red I v)
    rw [← IsScalarTower.algebraMap_smul R c (red I v), ← map_smul, hG, hG, hs,
      ε.commutes]
    rfl

end SingFoli.Descent
