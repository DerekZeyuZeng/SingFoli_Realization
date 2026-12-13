import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Resolving a quotient from a projective resolution of its kernel

Splice the augmentation of the kernel resolution with its inclusion into
the projective module. In positive degrees the resulting resolution has the
same objects as the kernel resolution, shifted by one.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace SingFoli.Stalk

universe u

variable {R E F : Type u} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F] (p : E →ₗ[R] F)
  (sur : Function.Surjective p) (P : ProjectiveResolution (ModuleCat.of R (LinearMap.ker p)))

private def augX : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R E
  | n + 1 => P.complex.X n

private def augD : ∀ n, augX p P (n + 1) ⟶ augX p P n
  | 0 => P.π.f 0 ≫ ModuleCat.ofHom (LinearMap.ker p).subtype
  | n + 1 => P.complex.d (n + 1) n

private theorem aug_sq (n : ℕ) : augD p P (n + 1) ≫ augD p P n = 0 := by
  cases n with
  | zero =>
    change P.complex.d 1 0 ≫ P.π.f 0 ≫ ModuleCat.ofHom (LinearMap.ker p).subtype = 0
    rw [← Category.assoc, P.complex_d_comp_π_f_zero, zero_comp]
  | succ n => exact P.complex.d_comp_d (n + 2) (n + 1) n

private def augChain : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (augX p P) (augD p P) (aug_sq p P)

private theorem aug_d₀ : (augChain p P).d 1 0 =
    P.π.f 0 ≫ ModuleCat.ofHom (LinearMap.ker p).subtype :=
  ChainComplex.of_d (augX p P) (augD p P) (aug_sq p P) 0

private theorem aug_d (n : ℕ) : (augChain p P).d (n + 2) (n + 1) = P.complex.d (n + 1) n :=
  ChainComplex.of_d (augX p P) (augD p P) (aug_sq p P) (n + 1)

private theorem aug_comp : (augChain p P).d 1 0 ≫ ModuleCat.ofHom p = 0 := by
  rw [aug_d₀]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact ((P.π.f 0) x).property

private theorem aug_exact₀ : (ShortComplex.mk _ _ (aug_comp p P)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  have hs := (ModuleCat.epi_iff_surjective (P.π.f 0)).mp inferInstance
  obtain ⟨y, hy⟩ := hs (⟨x, hx⟩ : LinearMap.ker p)
  refine ⟨y, ?_⟩
  change (augChain p P).d 1 0 y = x
  rw [aug_d₀]
  exact congrArg Subtype.val hy

private theorem aug_exact_succ (n : ℕ) : (augChain p P).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  change (augChain p P).d (n + 1) n x = 0 at hx
  change ∃ y, (augChain p P).d (n + 2) (n + 1) y = x
  rw [aug_d]
  cases n with
  | zero =>
    rw [aug_d₀] at hx
    have h₀ : P.π.f 0 x = 0 := Subtype.ext hx
    exact (ShortComplex.moduleCat_exact_iff _).mp P.exact₀ x h₀
  | succ n =>
    rw [aug_d] at hx
    exact (ShortComplex.moduleCat_exact_iff _).mp (P.exact_succ n) x hx

variable [Module.Projective R E]

/-- The projective resolution obtained by adjoining the given surjection
to the projective resolution of its kernel. -/
def augmented (p : E →ₗ[R] F) (sur : Function.Surjective p)
    (P : ProjectiveResolution (ModuleCat.of R (LinearMap.ker p))) :
    ProjectiveResolution (ModuleCat.of R F) where
  complex := augChain p P
  projective n := by
    cases n with
    | zero => exact IsProjective.iff_projective.{u,u}.mp (inferInstance : Module.Projective R E)
    | succ n => exact P.projective n
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom p, aug_comp p P⟩
  quasiIso := ⟨fun n => by
    cases n
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · exact ⟨aug_exact₀ p P, (ModuleCat.epi_iff_surjective (ModuleCat.ofHom p)).mpr sur⟩
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt']
      · apply aug_exact_succ
      · apply ChainComplex.exactAt_succ_single_obj⟩

theorem augmented_d (n : ℕ) :
    (augmented p sur P).complex.d (n + 2) (n + 1) = P.complex.d (n + 1) n :=
  aug_d p P n

theorem augmented_d₀ :
    (augmented p sur P).complex.d 1 0 = P.π.f 0 ≫ ModuleCat.ofHom (LinearMap.ker p).subtype :=
  aug_d₀ p P

theorem augmented_π₀ : (augmented p sur P).π.f 0 = ModuleCat.ofHom p := rfl

end SingFoli.Stalk
