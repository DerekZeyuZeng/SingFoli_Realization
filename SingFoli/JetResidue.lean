import SingFoli.JetEdge
import SingFoli.JetPair
import SingFoli.JetNormalize
import SingFoli.WeightedGrid

/-!
# The coefficient map of Proposition 5.3 by finite differentiation

The two edge extractions are applied successively. All identities here hold
for every commutative real algebra equipped with the indicated coordinate
derivations and augmentation, without regularity or Noetherian assumptions.
-/

noncomputable section
namespace SingFoli.Jet.Axes
open Syzygy

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  (T : Axes R) (ε : R →ₐ[ℝ] ℝ)

def extract (N : ℕ) : R →ₗ[ℝ] (Grid N → ℝ) :=
  LinearMap.pi fun i =>
    (ε.toLinearMap.comp (T.select false N i.1.val)).comp (T.select true N i.2.val)

theorem extract_apply (N : ℕ) (f : R) (i j : Fin N) :
    T.extract ε N f (i,j) =
    ε (T.select false N i.val (T.select true N j.val f)) := rfl

variable {T ε} {N : ℕ} {f : R}

theorem both_V (T : Axes R) (N : ℕ) : T.Both N (T.V false N * T.V true N) := by
  intro u
  cases u with
  | false => rw [mul_comm]; exact (T.rel_V false N).mul _
  | true => exact (T.rel_V true N).mul _

theorem centered_of_coord (h : ∀ i, ε (T.c i) = 0) (u : Bool) :
    T.Centered u ε.toLinearMap := by
  constructor <;> intro f <;> simp [h]

variable (h : ∀ i, ε (T.c i) = 0)
include h

theorem extract_mul (hf : T.Both N f) (r : R) :
    T.extract ε N (r*f) = ε r • T.extract ε N f := by
  funext ⟨i,j⟩
  have h₁ := centered_of_coord h false
  have h₂ := centered_other (centered_of_coord h true) N i.val
  have step := select_mul h₂ (hf true) r j.isLt
  change ε (T.select false N i.val (T.select true N j.val (r*f))) =
    ε r * ε (T.select false N i.val (T.select true N j.val f))
  exact step.trans ((select_mul h₁ ((hf false).other_select j.val) r i.isLt).trans
    (map_mul ε r _))

theorem extract_E₁ (hf : T.Both N f) :
    T.extract ε N (T.E false f) = (weighted N).E₁ (T.extract ε N f) := by
  funext ⟨i,j⟩
  rw [weighted_first, extract_apply, select_other_E]
  exact select_E (centered_of_coord h false) ((hf false).other_select j.val) i.isLt

theorem extract_E₂ (hf : T.Both N f) :
    T.extract ε N (T.E true f) = (weighted N).E₂ (T.extract ε N f) := by
  funext ⟨i,j⟩
  rw [weighted_second]
  exact select_E (centered_other (centered_of_coord h true) N i.val) (hf true) j.isLt

/-- The two pure powers give the origin vector in the product basis. -/
theorem extract_V [NeZero N] :
    T.extract ε N (T.V false N * T.V true N) = (weighted N).basis (0,0) := by
  funext ⟨i,j⟩
  have h₁ := centered_of_coord h false
  have h₂ := centered_of_coord h true
  have step := select_mul (centered_other h₂ N i.val) (T.rel_V true N) (T.V false N) j.isLt
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at step
  have step' := select_mul h₁ (T.rel_V false N) (T.select true N j.val (T.V true N)) i.isLt
  have left := select_V h₁ i.isLt
  have right := select_V h₂ j.isLt
  simp only [AlgHom.toLinearMap_apply, map_one] at step' left right
  rw [weighted_origin, extract_apply, step, mul_comm, step', map_mul, left, right]
  split_ifs <;> simp_all

end SingFoli.Jet.Axes
