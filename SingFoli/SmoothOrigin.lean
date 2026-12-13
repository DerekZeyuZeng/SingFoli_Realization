import SingFoli.SmoothSystem
import SingFoli.Minimal

/-!
# The point leaf in the smooth chart

At the translated center, polynomial evaluation is the constant coefficient
followed by the scalar inclusion. Thus the coefficients of the two exceptional
commutators give the zero bracket on the minimal fiber.
-/

noncomputable section
namespace SingFoli.SmoothModel

open SingFoli.Anchors SingFoli.Syzygy.Origin MvPolynomial

theorem ev_center (p : Space) (f : R) :
    ev p p f = algebraMap ℚ ℝ (constantCoeff f) := by
  apply f.induction_on
  · intro a
    simp
  · intro f g hf hg
    simp only [map_add, hf, hg]
  · intro f j _
    have hj : read j 0 = 0 := by
      cases j with
      | s i => cases i <;> rfl
      | _ => rfl
    simp [hj]

/-- All eight generators vanish at the center. -/
theorem generators_center (p : Space) {N : ℕ} (h : 0 < N) (i : Fin 8) :
    generators p N i p = 0 := by
  fin_cases i <;>
    simp [generators, gen, E, T, U, A, B, field_add, field_smul, Anchors.p, q, d,
      read, zero_pow (Nat.ne_of_gt h)]

private theorem structure_origin (N : ℕ) (i j : Fin 8) (k : Vertical) :
    constantCoeff (structureVector N i j k) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [structureVector, (brackets_origin N k).1, (brackets_origin N k).2]

/-- Every structure function of the actual smooth system vanishes at the center. -/
theorem structure_center (p : Space) {N : ℕ} (hN : Even N) (i j k : Fin 8) :
    (system p hN).c (i, j, k) p = 0 := by
  change ev p p (extend (structureVector N i j) k) = 0
  rw [ev_center]
  unfold extend
  split <;> simp [structure_origin]

/-- Lemma 5.1 for the translated smooth model, in terms of the ordered frame. -/
theorem smooth_origin (p : Space) {N : ℕ} (hN : Even N) (h : 2 ≤ N) :
    (system p hN).MinimalAt p ∧ (∀ i, (system p hN).X i p = 0) ∧
      (∀ i j k, (system p hN).c (i, j, k) p = 0) :=
  ⟨system_minimal p hN h, generators_center p (by omega : 0 < N), structure_center p hN⟩

end SingFoli.SmoothModel
