import SingFoli.TorNaturality
import SingFoli.AugmentedComparison

/-!
# Derived base change of a projective presentation

For a surjection from a projective module, we prepend that module to a
projective resolution of the kernel. A scalar acting invertibly on the
kernel and killed by an additive functor makes the image of the kernel
resolution contractible. Consequently the new differential into degree
zero vanishes and the map from the original projective module induces
an isomorphism in every degree. The result for extension of scalars
retains the module structure over the quotient ring.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace SingFoli.Stalk

universe u

section General

variable {C D : Type*} [Category C] [Abelian C] [HasProjectiveResolutions C]
    [Category D] [Abelian D] (G : C ⥤ D) [G.Additive]

/-- A scalar acting invertibly on the resolved object acts invertibly on
its derived image. If it vanishes on every term, that image is zero. -/
theorem resolution_killed {R : Type*} [CommRing R] [CategoryTheory.Linear R C]
    (q : R) (hG : ∀ X : C, G.map (q • 𝟙 X) = 0)
    {K : C} [IsIso (q • 𝟙 K)] (P : ProjectiveResolution K) :
    IsZero (G.leftDerivedToHomotopyCategory.obj K) := by
  let g := q • 𝟙 P.complex
  have comm : g.f 0 ≫ P.π.f 0 = P.π.f 0 ≫ (q • 𝟙 K) := by
    change (q • 𝟙 (P.complex.X 0)) ≫ P.π.f 0 = _
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp]
    erw [Category.comp_id]
  have hz : (G.mapHomologicalComplex _).map g = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    exact hG (P.complex.X n)
  refine IsZero.of_mono_eq_zero
    (G.leftDerivedToHomotopyCategory.map (q • 𝟙 K) ≫
      (P.isoLeftDerivedToHomotopyCategoryObj G).hom) ?_
  rw [ProjectiveResolution.isoLeftDerivedToHomotopyCategoryObj_hom_naturality
    _ P P g comm G, Functor.comp_map, hz, Functor.map_zero, comp_zero]

private theorem at_zero {K L : ChainComplex D ℕ} (g : K ⟶ L)
    (hk : K.d 1 0 = 0) (hl : L.d 1 0 = 0) [IsIso (g.f 0)] :
    QuasiIsoAt g 0 := by
  rw [ChainComplex.quasiIsoAt₀_iff]
  refine (ShortComplex.quasiIso_iff_of_zeros' _
    (show K.d 0 0 = 0 by simp) hl (show L.d 0 0 = 0 by simp)).mpr ?_
  exact ⟨(ShortComplex.exact_iff_mono _ hk).mpr (inferInstanceAs (Mono (g.f 0))),
    inferInstanceAs (Epi (g.f 0))⟩

/-- Compare a projective object with a resolution beginning in that object. -/
private theorem compare_augmented {X Y : C} [Projective X] (f : X ⟶ Y)
    (Q : ProjectiveResolution Y) (a : X ≅ Q.complex.X 0) (ha : a.hom ≫ Q.π.f 0 = f)
    (hd : G.map (Q.complex.d 1 0) = 0)
    (he : ∀ n : ℕ, ((G.mapHomologicalComplex _).obj Q.complex).ExactAt (n+1))
    (n : ℕ) : IsIso ((G.leftDerived n).map f) := by
  let P := ProjectiveResolution.self X
  let g : P.complex ⟶ Q.complex := (ChainComplex.fromSingle₀Equiv Q.complex X).symm a.hom
  have hg : g.f 0 = a.hom := ChainComplex.fromSingle₀Equiv_symm_apply_f_zero a.hom
  have hw : g.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f := by
    change g.f 0 ≫ Q.π.f 0 = 𝟙 _ ≫ f
    rw [hg, ha, Category.id_comp]
  let T := G.mapHomologicalComplex (ComplexShape.down ℕ)
  have hq : QuasiIsoAt (T.map g) n := by
    cases n with
    | zero =>
      haveI : IsIso ((T.map g).f 0) := by
        change IsIso (G.map (g.f 0))
        rw [hg]
        infer_instance
      refine at_zero _ ?_ hd
      change G.map (((ChainComplex.single₀ C).obj X).d 1 0) = 0
      rw [single_obj_d, Functor.map_zero]
    | succ n =>
      refine (quasiIsoAt_iff_exactAt' _ _ (he n)).mpr ?_
      exact ShortComplex.exact_of_isZero_X₂ _ (G.map_isZero
        (isZero_single_obj_X (ComplexShape.down ℕ) 0 X (n+1) (by simp)))
  haveI : IsIso ((T ⋙ homologyFunctor D _ n).map g) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp hq
  exact IsIso.of_isIso_fac_right
    (ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P Q g hw G n)

/-- The comparison is a quasi-isomorphism on any pair of projective resolutions. -/
theorem map_lift_quasiIso {X Y : C} (f : X ⟶ Y)
    (h : ∀ n, IsIso ((G.leftDerived n).map f))
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) :
    QuasiIso ((G.mapHomologicalComplex _).map (ProjectiveResolution.lift f P Q)) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  haveI := h n
  exact IsIso.of_isIso_fac_left
    (ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P Q _
      (ProjectiveResolution.lift_commutes_zero f P Q) G n).symm

end General

variable {R E F : Type u} [CommRing R] [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F]

/-- The image of any resolution of a module on which q acts bijectively
is acyclic when the functor kills multiplication by q. -/
theorem resolution_exact {D : Type*} [Category D] [Abelian D]
    (G : ModuleCat.{u} R ⥤ D) [G.Additive] (q : R)
    (hG : ∀ X : ModuleCat.{u} R, G.map (q • 𝟙 X) = 0)
    (hM : Function.Bijective fun x : E => q • x)
    (P : ProjectiveResolution (ModuleCat.of R E)) (n : ℕ) :
    ((G.mapHomologicalComplex _).obj P.complex).ExactAt n := by
  let K := ModuleCat.of R E
  haveI : Mono (q • 𝟙 K) := (ModuleCat.mono_iff_injective _).mpr hM.injective
  haveI : Epi (q • 𝟙 K) := (ModuleCat.epi_iff_surjective _).mpr hM.surjective
  haveI : IsIso (q • 𝟙 K) := isIso_of_mono_of_epi _
  have hz := resolution_killed G q hG P
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact IsZero.of_iso
    ((HomotopyCategory.homologyFunctor D (ComplexShape.down ℕ) n).map_isZero hz)
    (P.isoLeftDerivedObj G n).symm

variable [Module.Projective R E]

/-- The comparison is an isomorphism for every additive functor killing
the scalar. No exactness of the functor on general sequences is required. -/
theorem derived_comparison {D : Type*} [Category D] [Abelian D]
    (p : E →ₗ[R] F) (sur : Function.Surjective p)
    (G : ModuleCat.{u} R ⥤ D) [G.Additive] (q : R)
    (hG : ∀ X : ModuleCat.{u} R, G.map (q • 𝟙 X) = 0)
    (hM : Function.Bijective fun x : LinearMap.ker p => q • x) (n : ℕ) :
    IsIso ((G.leftDerived n).map (ModuleCat.ofHom p)) := by
  let P := projectiveResolution (ModuleCat.of R (LinearMap.ker p))
  have he := resolution_exact G q hG hM P
  haveI : Projective (ModuleCat.of R E) :=
    IsProjective.iff_projective.{u,u}.mp (inferInstance : Module.Projective R E)
  apply compare_augmented G (ModuleCat.ofHom p) (augmented p sur P) (Iso.refl _)
  · exact (Category.id_comp _).trans (augmented_π₀ p sur P)
  · exact augmented_d_zero p sur P G he
  · exact augmented_exact p sur P G he

/-- Derived extension of scalars along R → R/I preserves the comparison as
an isomorphism of modules over R/I, in every homological degree. -/
theorem baseChange_iso (p : E →ₗ[R] F) (sur : Function.Surjective p)
    (I : Ideal R) (q : R) (hq : q ∈ I)
    (hM : Function.Bijective fun x : LinearMap.ker p => q • x) (n : ℕ) :
    IsIso (((ModuleCat.extendScalars (Ideal.Quotient.mk I)).leftDerived n).map
      (ModuleCat.ofHom p)) :=
  derived_comparison p sur _ q (extendScalars_kill I q hq) hM n

/-- On the complexes of quotient modules the actual lift of the comparison
is a quasi-isomorphism, independently of the chosen projective resolutions. -/
theorem baseChange_quasiIso (p : E →ₗ[R] F) (sur : Function.Surjective p)
    (I : Ideal R) (q : R) (hq : q ∈ I)
    (hM : Function.Bijective fun x : LinearMap.ker p => q • x)
    (P : ProjectiveResolution (ModuleCat.of R E)) (Q : ProjectiveResolution (ModuleCat.of R F)) :
    QuasiIso (((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex _).map
      (ProjectiveResolution.lift (ModuleCat.ofHom p) P Q)) :=
  map_lift_quasiIso _ _ (baseChange_iso p sur I q hq hM) P Q

end SingFoli.Stalk
