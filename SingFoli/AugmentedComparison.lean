import SingFoli.AugmentedResolution
import Mathlib.Algebra.Homology.Additive

/-!
# Acyclicity and the spliced resolution

After applying an additive functor that kills the homology of the kernel
resolution, all the positive degrees of the spliced resolution are exact.
At the splice the incoming differential is epi, so the outgoing differential
vanishes.
-/

open CategoryTheory CategoryTheory.Limits

namespace SingFoli.Stalk

universe u

variable {D : Type*} [Category D] [Abelian D]

private theorem epi_of_exact_zero {K : ChainComplex D ℕ} (h : K.ExactAt 0) :
    Epi (K.d 1 0) := by
  have he : (ShortComplex.mk _ _ (K.d_comp_d 1 0 0)).Exact :=
    (K.exactAt_iff' 1 0 0 (by simp) (by simp)).mp h
  exact he.epi_f (K.shape 0 0 (by simp))

private theorem exact_succ_iff (K : ChainComplex D ℕ) (n : ℕ) :
    K.ExactAt (n + 1) ↔ (ShortComplex.mk _ _ (K.d_comp_d (n + 2) (n + 1) n)).Exact :=
  K.exactAt_iff' (n + 2) (n + 1) n (by simp) (by simp)

private theorem exact_of_same_d {A B C : D} {f f' : A ⟶ B} {g g' : B ⟶ C}
    {a : f ≫ g = 0} {a' : f' ≫ g' = 0} (hf : f = f') (hg : g = g')
    (h : (ShortComplex.mk f' g' a').Exact) : (ShortComplex.mk f g a).Exact := by
  subst f
  subst g
  exact h

variable {R E F : Type u} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F] [Module.Projective R E]
  (p : E →ₗ[R] F) (sur : Function.Surjective p)
  (P : ProjectiveResolution (ModuleCat.of R (LinearMap.ker p)))
  (G : ModuleCat.{u} R ⥤ D) [G.Additive]
  (h : ∀ n, ((G.mapHomologicalComplex _).obj P.complex).ExactAt n)

include h

private theorem mapped_epi : Epi (G.map ((augmented p sur P).complex.d 2 1)) := by
  rw [augmented_d p sur P 0]
  exact epi_of_exact_zero (h 0)

/-- The differential into the projective term is zero after applying the functor. -/
theorem augmented_d_zero : G.map ((augmented p sur P).complex.d 1 0) = 0 := by
  let Q := (G.mapHomologicalComplex _).obj (augmented p sur P).complex
  haveI : Epi (Q.d 2 1) := mapped_epi p sur P G h
  change Q.d 1 0 = 0
  rw [← cancel_epi (Q.d 2 1), Q.d_comp_d, comp_zero]

/-- The spliced resolution remains exact in every positive degree. -/
theorem augmented_exact (n : ℕ) :
    ((G.mapHomologicalComplex _).obj (augmented p sur P).complex).ExactAt (n + 1) := by
  let Q := (G.mapHomologicalComplex _).obj (augmented p sur P).complex
  let K := (G.mapHomologicalComplex _).obj P.complex
  have hd (m : ℕ) : Q.d (m + 2) (m + 1) = K.d (m + 1) m :=
    congrArg (fun f => G.map f) (augmented_d p sur P m)
  apply (exact_succ_iff Q n).mpr
  cases n with
  | zero =>
    have hz : Q.d 1 0 = 0 := augmented_d_zero p sur P G h
    exact ((ShortComplex.mk _ _ (Q.d_comp_d 2 1 0)).exact_iff_epi hz).mpr
      (mapped_epi p sur P G h)
  | succ n =>
    exact exact_of_same_d (hd (n + 1)) (hd n) ((exact_succ_iff K n).mp (h (n + 1)))

end SingFoli.Stalk
