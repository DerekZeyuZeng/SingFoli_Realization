import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Ordinary reductions at the accumulation point (§8)

These are algebraic consequences of division of relations by a fixed element
of the maximal ideal (the squared radius in the paper). They concern ordinary
modules and their quotients. The derived comparison requires additional work.
-/

noncomputable section
namespace SingFoli.Stalk
open scoped Pointwise
open Function

variable {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]

/-- A nonzero kernel divisible by the maximal ideal cannot be finitely generated. -/
theorem not_finitely_presented [Module.Finite R E] (p : E →ₗ[R] F) (sur : Surjective p)
    (m : Ideal R) (locality : m ≤ Ideal.jacobson ⊥) (nonzero : (LinearMap.ker p) ≠ ⊥)
    (div : (LinearMap.ker p) ≤ m • (LinearMap.ker p)) : ¬ Module.FinitePresentation R F := by
  intro h
  exact nonzero (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m (LinearMap.ker p)
    (Module.FinitePresentation.fg_ker p sur) div locality)

/-- The division argument required in Proposition 8.1. -/
theorem divisible (m : Ideal R) {q : R} (hq : q ∈ m) (S : Submodule R E)
    (h : ∀ x ∈ S, ∃ y ∈ S, q • y = x) : S ≤ m • S := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := h x hx
  exact Submodule.smul_mem_smul hq hy

theorem all_powers (m : Ideal R) (S : Submodule R E) (h : S ≤ m • S) (j : ℕ) :
    S ≤ (m ^ j) • (⊤ : Submodule R E) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_smul]
    exact h.trans (Submodule.smul_le.mpr fun _ hr _ hy => Submodule.smul_mem_smul hr (ih hy))

/-- The cover induces an isomorphism after every ordinary finite-order reduction.
The formula on representatives supplies compatibility with transition maps. -/
theorem reductions (p : E →ₗ[R] F) (sur : Surjective p)
    (m : Ideal R) (div : (LinearMap.ker p) ≤ m • (LinearMap.ker p)) (j : ℕ) :
    ∃ e : (E ⧸ ((m ^ j) • (⊤ : Submodule R E))) ≃ₗ[R]
        (F ⧸ ((m ^ j) • (⊤ : Submodule R F))),
      ∀ x : E, e (Submodule.Quotient.mk x) = Submodule.Quotient.mk (p x) := by
  let U := (m ^ j) • (⊤ : Submodule R E)
  let V := (m ^ j) • (⊤ : Submodule R F)
  have hm : U.map p = V := by
    unfold U V
    rw [Submodule.map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr sur]
  have hk : V.comap p = U := by
    rw [← hm, Submodule.comap_map_eq, sup_eq_left.mpr (all_powers m (LinearMap.ker p) div j)]
  let g : (E ⧸ U) →ₗ[R] (F ⧸ V) := U.mapQ V p hk.ge
  have inj : Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro z hz
    obtain ⟨x,rfl⟩ := U.mkQ_surjective z
    change Submodule.Quotient.mk (p x) = (0 : F ⧸ V) at hz
    change Submodule.Quotient.mk x = (0 : E ⧸ U)
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    have hp : p x ∈ V := (Submodule.Quotient.mk_eq_zero V).mp hz
    exact hk.le (show x ∈ V.comap p from hp)
  have onto : Surjective g := by
    intro z
    obtain ⟨y,rfl⟩ := V.mkQ_surjective z
    obtain ⟨x,rfl⟩ := sur y
    exact ⟨U.mkQ x,rfl⟩
  exact ⟨LinearEquiv.ofBijective g ⟨inj,onto⟩, fun _ => rfl⟩

end SingFoli.Stalk

namespace SingFoli.Stalk

variable {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]

/-- Finite presentation of the image of a given generating map. -/
def PresentedImage (p : E →ₗ[R] F) : Prop := Module.FinitePresentation R (LinearMap.range p)

theorem not_presented_image [Module.Finite R E] (p : E →ₗ[R] F)
    (m : Ideal R) (locality : m ≤ Ideal.jacobson ⊥) (nonzero : LinearMap.ker p ≠ ⊥)
    {q : R} (hq : q ∈ m) (h : ∀ x ∈ LinearMap.ker p, ∃ y ∈ LinearMap.ker p, q • y = x) :
    ¬ PresentedImage p := by
  refine not_finitely_presented p.rangeRestrict p.surjective_rangeRestrict m locality ?_ ?_
  · rwa [LinearMap.ker_rangeRestrict]
  · rw [LinearMap.ker_rangeRestrict]
    exact divisible m hq _ h

end SingFoli.Stalk
