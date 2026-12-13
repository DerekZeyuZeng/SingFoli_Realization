import SingFoli.BaseChange
import SingFoli.Stalk

/-!
# Reduction of a projective cover at all orders

A single scalar in the ideal acts bijectively on the kernel. Its powers
give the comparison with the same map of modules at every level. Resolving
the second argument gives a natural transformation on Tor, while resolving
the first gives a comparison of complexes over the quotient ring.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Pointwise

namespace SingFoli.Stalk

variable {R E F : Type} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]

/-- The ordinary and derived comparisons induced by p at all powers of m. -/
structure ReductionTower (p : E →ₗ[R] F) (m : Ideal R) : Prop where
  /-- On representatives the reductions are induced by the same p. -/
  reductions : ∀ j : ℕ, ∃ e : (E ⧸ ((m ^ j) • (⊤ : Submodule R E))) ≃ₗ[R]
      (F ⧸ ((m ^ j) • (⊤ : Submodule R F))),
    ∀ x : E, e (Submodule.Quotient.mk x) = Submodule.Quotient.mk (p x)
  /-- The derived tensor of the kernel with the quotient ring is contractible. -/
  kernel_contractible : ∀ j : ℕ, IsZero
    (((tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R (LinearMap.ker p))).leftDerivedToHomotopyCategory.obj
      (ModuleCat.of R (R ⧸ m ^ j)))
  /-- Quasi-isomorphism obtained by resolving the quotient ring. -/
  derived_reduction : ∀ (j : ℕ) (P : ProjectiveResolution (ModuleCat.of R (R ⧸ m ^ j))),
    QuasiIso ((NatTrans.mapHomologicalComplex
      ((tensoringLeft (ModuleCat.{0} R)).map (ModuleCat.ofHom p)) _).app P.complex)
  /-- The positive Tor groups vanish. -/
  tor_vanish : ∀ j n : ℕ, IsZero
    (((Tor (ModuleCat.{0} R) (n+1)).obj (ModuleCat.of R F)).obj (ModuleCat.of R (R ⧸ m ^ j)))
  /-- In every degree the comparison on Tor is an isomorphism. -/
  tor_reduction : ∀ j n : ℕ, IsIso
    (((Tor (ModuleCat.{0} R) n).map (ModuleCat.ofHom p)).app (ModuleCat.of R (R ⧸ m ^ j)))
  /-- Resolving E and F gives a quasi-isomorphism over the quotient itself. -/
  reduction_quasiIso : ∀ (j : ℕ) (P : ProjectiveResolution (ModuleCat.of R E))
      (Q : ProjectiveResolution (ModuleCat.of R F)),
    QuasiIso (((ModuleCat.extendScalars (Ideal.Quotient.mk (m ^ j))).mapHomologicalComplex _).map
      (ProjectiveResolution.lift (ModuleCat.ofHom p) P Q))
  /-- The induced maps of derived extensions of scalars are isomorphisms. -/
  reduction_iso : ∀ j n : ℕ, IsIso
    (((ModuleCat.extendScalars (Ideal.Quotient.mk (m ^ j))).leftDerived n).map (ModuleCat.ofHom p))

/-- A regular scalar dividing every relation gives all ordinary and
derived comparisons for a projective cover. -/
theorem reduction_tower [Module.Projective R E] (p : E →ₗ[R] F) (sur : Function.Surjective p)
    (m : Ideal R) (q : R) (hq : q ∈ m) (hinj : ∀ x : E, q • x = 0 → x = 0)
    (hdiv : ∀ x ∈ LinearMap.ker p, ∃ y ∈ LinearMap.ker p, q • y = x) :
    ReductionTower p m := by
  have hM : Function.Bijective fun x : LinearMap.ker p => q • x := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply hinj
      rw [smul_sub, sub_eq_zero]
      exact congrArg Subtype.val h
    · intro x
      obtain ⟨y, hy, he⟩ := hdiv x.val x.property
      exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  have hb (j : ℕ) : Function.Bijective fun x : LinearMap.ker p => q ^ j • x := by
    induction j with
    | zero =>
      simp only [pow_zero, one_smul]
      exact Function.bijective_id
    | succ j ih =>
      simp only [pow_succ', mul_smul]
      exact hM.comp ih
  have hz (j : ℕ) (y : R ⧸ m ^ j) : q ^ j • y = 0 := by
    change Ideal.Quotient.mk (m ^ j) (q ^ j) * y = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hq j), zero_mul]
  exact {
    reductions := reductions p sur m (divisible m hq _ hdiv)
    kernel_contractible := fun j => derived_tensor_zero (q ^ j) (hb j) (hz j)
    derived_reduction := fun j => tensor_comparison p sur (q ^ j) (hb j) (hz j)
    tor_vanish := fun j => tor_comparison_vanish p sur (q ^ j) (hb j) (hz j)
    tor_reduction := fun j => tor_comparison p sur (q ^ j) (hb j) (hz j)
    reduction_quasiIso := fun j => baseChange_quasiIso p sur (m ^ j) (q ^ j)
      (Ideal.pow_mem_pow hq j) (hb j)
    reduction_iso := fun j => baseChange_iso p sur (m ^ j) (q ^ j)
      (Ideal.pow_mem_pow hq j) (hb j) }

/-- The reduction tower for the presentation of the image of a map. -/
def ImageTower (g : E →ₗ[R] F) (m : Ideal R) : Prop := ReductionTower g.rangeRestrict m

/-- Apply the criterion directly to the relations of the generating map. -/
theorem image_tower [Module.Projective R E] (g : E →ₗ[R] F) (m : Ideal R) (q : R)
    (hq : q ∈ m) (hinj : ∀ x : E, q • x = 0 → x = 0)
    (hdiv : ∀ x ∈ LinearMap.ker g, ∃ y ∈ LinearMap.ker g, q • y = x) : ImageTower g m := by
  refine reduction_tower g.rangeRestrict g.surjective_rangeRestrict m q hq hinj ?_
  rwa [LinearMap.ker_rangeRestrict]

end SingFoli.Stalk
