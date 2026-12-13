import SingFoli.TorVanishing
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# Derived comparison for a cover with a divisible kernel

For a surjection E → F, suppose multiplication by q is bijective on its
kernel and q annihilates N. Tensoring the short exact sequence with any
projective resolution of N preserves exactness degree by degree. The
complex given by the kernel is acyclic, so the resulting map is a
quasi-isomorphism. The map is induced by the original surjection and thus
is natural in the coefficient module.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex

namespace SingFoli.Stalk

universe u

private theorem quasiIso_of_acyclic_kernel {C ι : Type*} [Category C] [Abelian C]
    {c : ComplexShape ι} (S : ShortComplex (HomologicalComplex C c))
    (hs : S.ShortExact) (hz : ∀ i, IsZero (S.X₁.homology i)) : QuasiIso S.g := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  haveI : Mono (homologyMap S.g i) :=
    (hs.homology_exact₂ i).mono_g ((hz i).eq_zero_of_src _)
  haveI : Epi (homologyMap S.g i) := by
    by_cases hi : ∃ j, c.Rel i j
    · obtain ⟨j,hij⟩ := hi
      exact (hs.homology_exact₃ i j hij).epi_f ((hz j).eq_zero_of_tgt _)
    · haveI := hs.epi_g
      exact epi_homologyMap_of_epi_of_not_rel S.g i (not_exists.mp hi)
  exact isIso_of_mono_of_epi _

variable {R E F N : Type u} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F] [AddCommGroup N] [Module R N]

/-- The comparison map on complexes computing the left derived tensor product. -/
theorem tensor_comparison (p : E →ₗ[R] F) (sur : Function.Surjective p)
    (q : R) (hM : Function.Bijective fun x : LinearMap.ker p => q • x)
    (hN : ∀ y : N, q • y = 0) (P : ProjectiveResolution (ModuleCat.of R N)) :
    QuasiIso ((NatTrans.mapHomologicalComplex
      ((tensoringLeft (ModuleCat.{u} R)).map (ModuleCat.ofHom p)) _).app P.complex) := by
  let i := (LinearMap.ker p).subtype
  let T := tensoringLeft (ModuleCat.{u} R)
  let a := (NatTrans.mapHomologicalComplex (T.map (ModuleCat.ofHom i)) _).app P.complex
  let b := (NatTrans.mapHomologicalComplex (T.map (ModuleCat.ofHom p)) _).app P.complex
  have hex : Function.Exact i p := LinearMap.exact_iff.mpr (by simp [i])
  have he (n : ℕ) : Function.Exact (i.rTensor (P.complex.X n)) (p.rTensor (P.complex.X n)) :=
    rTensor_exact (P.complex.X n) hex sur
  have hw : a ≫ b = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    exact ModuleCat.hom_ext (LinearMap.ext (he n).apply_apply_eq_zero)
  let S := ShortComplex.mk a b hw
  apply quasiIso_of_acyclic_kernel S
  · apply shortExact_of_degreewise_shortExact
    intro n
    haveI : Module.Projective R (P.complex.X n) :=
      IsProjective.iff_projective.{u,u}.mpr (P.projective n)
    apply ShortComplex.ShortExact.mk'
    · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr (he n)
    · apply (ModuleCat.mono_iff_injective _).mpr
      exact Module.Flat.rTensor_preserves_injective_linearMap (M := P.complex.X n) i
        (LinearMap.ker p).injective_subtype
    · exact (ModuleCat.epi_iff_surjective _).mpr (LinearMap.rTensor_surjective (P.complex.X n) sur)
  · intro n
    exact IsZero.of_iso (tor_vanish q hM hN n)
      (P.isoLeftDerivedObj (T.obj (ModuleCat.of R (LinearMap.ker p))) n).symm

/-- The natural transformation induced on Tor is invertible at N, in all degrees. -/
theorem tor_comparison (p : E →ₗ[R] F) (sur : Function.Surjective p)
    (q : R) (hM : Function.Bijective fun x : LinearMap.ker p => q • x)
    (hN : ∀ y : N, q • y = 0) (n : ℕ) :
    IsIso (((Tor (ModuleCat.{u} R) n).map (ModuleCat.ofHom p)).app (ModuleCat.of R N)) := by
  let P := projectiveResolution (ModuleCat.of R N)
  let α := (tensoringLeft (ModuleCat.{u} R)).map (ModuleCat.ofHom p)
  change IsIso ((NatTrans.leftDerived α n).app (ModuleCat.of R N))
  rw [ProjectiveResolution.leftDerived_app_eq α P]
  haveI := tensor_comparison p sur q hM hN P
  haveI : IsIso ((homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) n).map
      ((NatTrans.mapHomologicalComplex α _).app P.complex)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp (inferInstanceAs (QuasiIsoAt _ n))
  infer_instance

end SingFoli.Stalk
