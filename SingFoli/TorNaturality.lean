import SingFoli.TorComparison
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Compatibility of reduction maps and vanishing in positive degrees

The comparison maps are components of a natural transformation of functors
on chain complexes. In particular they commute with every lift of a transition
map of coefficient modules. A flat source gives vanishing in positive degrees
for the target. We also record the scalar calculation for base change to a
quotient, retaining its module structure over the quotient ring.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex TensorProduct

namespace SingFoli.Stalk

universe u

variable {R : Type u} [CommRing R]

/-- Base change preserves addition of linear maps. -/
instance extendScalars_additive {S : Type u} [CommRing S] (f : R →+* S) :
    (ModuleCat.extendScalars.{u,u,u} f).Additive where
  map_add {M N} {g h} := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    letI := f.toAlgebra
    change (1 : S) ⊗ₜ[R] (g x + h x) = (1 : S) ⊗ₜ[R] (g x) + (1 : S) ⊗ₜ[R] (h x)
    exact TensorProduct.tmul_add _ _ _

/-- Scalars in the ideal act by zero after extension to the quotient. -/
theorem extendScalars_kill (I : Ideal R) (q : R) (hq : q ∈ I) (X : ModuleCat.{u} R) :
    (ModuleCat.extendScalars (Ideal.Quotient.mk I)).map (q • 𝟙 X) = 0 := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  letI := (Ideal.Quotient.mk I).toAlgebra
  change (1 : R ⧸ I) ⊗ₜ[R] (q • x) = 0
  have h : q • (1 : R ⧸ I) = 0 := by
    change Ideal.Quotient.mk I q * 1 = 0
    rw [mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
  rw [← TensorProduct.smul_tmul, h, TensorProduct.zero_tmul]

variable {E F N : Type u} [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F] [AddCommGroup N] [Module R N]

/-- The comparison commutes with maps of resolutions of the coefficient modules. -/
theorem tensor_comparison_naturality (p : E →ₗ[R] F)
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ L) :
    (((tensoringLeft _).obj (ModuleCat.of R E)).mapHomologicalComplex _).map φ ≫
        (NatTrans.mapHomologicalComplex ((tensoringLeft _).map (ModuleCat.ofHom p)) _).app L =
      (NatTrans.mapHomologicalComplex ((tensoringLeft _).map (ModuleCat.ofHom p)) _).app K ≫
        (((tensoringLeft _).obj (ModuleCat.of R F)).mapHomologicalComplex _).map φ :=
  NatTrans.mapHomologicalComplex_naturality _ φ

/-- Flatness of the first argument implies that no positive Tor groups remain. -/
theorem tor_flat_zero [Module.Flat R E] (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n+1)).obj (ModuleCat.of R E)).obj (ModuleCat.of R N)) := by
  let P := projectiveResolution (ModuleCat.of R N)
  let T := (tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R E)
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj T (n+1))
  erw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact Module.Flat.lTensor_shortComplex_exact (ModuleCat.of R E)
    (P.complex.sc (n+1)) (P.complex_exactAt_succ n)

/-- Positive Tor groups vanish for a quotient of a flat module with kernel
on which a scalar annihilating the coefficient module acts bijectively. -/
theorem tor_comparison_vanish [Module.Flat R E] (p : E →ₗ[R] F)
    (sur : Function.Surjective p) (q : R)
    (hM : Function.Bijective fun x : LinearMap.ker p => q • x)
    (hN : ∀ y : N, q • y = 0) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n+1)).obj (ModuleCat.of R F)).obj (ModuleCat.of R N)) := by
  haveI := tor_comparison p sur q hM hN (n+1)
  exact IsZero.of_epi (((Tor (ModuleCat.{u} R) (n+1)).map (ModuleCat.ofHom p)).app (ModuleCat.of R N))
    (tor_flat_zero n)

end SingFoli.Stalk
