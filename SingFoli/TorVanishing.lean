import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Vanishing of derived tensor products by a scalar argument

A scalar annihilating the second argument acts by zero on its projective
resolution up to homotopy. After tensoring, the same endomorphism is
invertible if the scalar acts invertibly on the first argument. This proves
vanishing of the complex in the homotopy category, hence of all Tor groups.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace SingFoli.Stalk

universe u

section

variable {R : Type*} [CommRing R] {C : Type*} [Category C] [Abelian C]
  [HasProjectiveResolutions C] [CategoryTheory.Linear R C]

/-- A scalar which annihilates an object and becomes invertible after
applying a functor to a resolution forces the result to be contractible. -/
private theorem resolution_zero (F : C ⥤ C) [F.Additive] (q : R) (N : C)
    (hN : q • 𝟙 N = 0) (hF : ∀ X : C, IsIso (F.map (q • 𝟙 X))) :
    IsZero (F.leftDerivedToHomotopyCategory.obj N) := by
  let P := projectiveResolution N
  let T := F.mapHomologicalComplex (ComplexShape.down ℕ)
  let K := T ⋙ HomotopyCategory.quotient C (ComplexShape.down ℕ)
  let g := q • 𝟙 P.complex
  haveI hg : IsIso (T.map g) := by
    haveI : ∀ i : ℕ, IsIso ((T.map g).f i) := fun i => hF (P.complex.X i)
    exact HomologicalComplex.Hom.isIso_of_components _
  haveI hk : IsIso (K.map g) := (HomotopyCategory.quotient C _).map_isIso _
  let e := P.isoLeftDerivedToHomotopyCategoryObj F
  refine IsZero.of_iso (IsZero.of_mono_eq_zero (K.map g) ?_) e
  have comm : g.f 0 ≫ P.π.f 0 = P.π.f 0 ≫ (0 : N ⟶ N) := by
    change (q • 𝟙 (P.complex.X 0)) ≫ P.π.f 0 = _
    rw [← hN, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
    erw [Category.comp_id]
  have hg' := ProjectiveResolution.isoLeftDerivedToHomotopyCategoryObj_hom_naturality
    (0 : N ⟶ N) P P g comm F
  have hz := ProjectiveResolution.isoLeftDerivedToHomotopyCategoryObj_hom_naturality
    (0 : N ⟶ N) P P 0 (by simp) F
  have he : e.hom ≫ K.map g = e.hom ≫ K.map 0 := hg'.symm.trans hz
  rw [cancel_epi, Functor.map_zero] at he
  exact he

end

variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Contractibility of the tensor product with a projective resolution of N. -/
theorem derived_tensor_zero (q : R) (hM : Function.Bijective fun x : M => q • x)
    (hN : ∀ y : N, q • y = 0) :
    IsZero (((tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R M)).leftDerivedToHomotopyCategory.obj
      (ModuleCat.of R N)) := by
  let A := ModuleCat.of R M
  let B := ModuleCat.of R N
  haveI : Mono (q • 𝟙 A) := (ModuleCat.mono_iff_injective _).mpr hM.injective
  haveI : Epi (q • 𝟙 A) := (ModuleCat.epi_iff_surjective _).mpr hM.surjective
  haveI : IsIso (q • 𝟙 A) := isIso_of_mono_of_epi _
  apply resolution_zero _ q B
  · exact ModuleCat.hom_ext (LinearMap.ext hN)
  · intro X
    have he : ((tensoringLeft (ModuleCat.{u} R)).obj A).map (q • 𝟙 X) =
        ((tensoringRight (ModuleCat.{u} R)).obj X).map (q • 𝟙 A) := by
      rw [Functor.map_smul, Functor.map_smul, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      rfl
    rw [he]
    infer_instance

/-- All Tor groups vanish, including the ordinary tensor product in degree zero. -/
theorem tor_vanish (q : R) (hM : Function.Bijective fun x : M => q • x)
    (hN : ∀ y : N, q • y = 0) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) n).obj (ModuleCat.of R M)).obj (ModuleCat.of R N)) :=
  (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) n).map_isZero
    (derived_tensor_zero q hM hN)

end SingFoli.Stalk
