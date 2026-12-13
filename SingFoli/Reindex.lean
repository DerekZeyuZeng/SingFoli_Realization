import SingFoli.Accumulation
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# From a frame with an extra kernel summand to a realization

This isolates the last indexing step in §6. Adding zero-anchor generators
preserves the module of germs, including its smooth coefficient condition.
Reordering a finite frame preserves the anchor and Jacobi equations.
-/

noncomputable section

open Filter VectorField
open scoped Topology ContDiff

namespace SingFoli.Accumulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I J : Type*} [Fintype I] [Fintype J]

/-- Relabel the three indices of the structure functions together. -/
def relabel (e : J ≃ I) (c : I × I × I → E → ℝ) (t : J × J × J) : E → ℝ :=
  c (e t.1, e t.2.1, e t.2.2)

/-- Reindexing commutes with the coordinate expression of a nested bracket. -/
theorem nested_reindex (e : J ≃ I) (X : I → E → E) (c : I × I × I → E → ℝ)
    (x : E) (i j k l : J) :
    nested (X ∘ e) (relabel e c) x i j k l = nested X c x (e i) (e j) (e k) (e l) := by
  exact congrArg (fun s : ℝ => fderiv ℝ (c (e j, e k, e l)) x (X (e i) x) + s)
    (e.sum_comp (fun m => c (e j, e k, m) x * c (e i, m, e l) x))

theorem FrameAt.reindex {X : I → E → E} {c : I × I × I → E → ℝ} {x : E}
    (h : FrameAt X c x) (e : J ≃ I) : FrameAt (X ∘ e) (relabel e c) x := by
  obtain ⟨hX, hc, hs, ha, hj⟩ := h
  refine ⟨fun i => hX (e i), fun t => hc (e t.1, e t.2.1, e t.2.2),
    fun i j k => hs (e i) (e j) (e k), ?_, ?_⟩
  · intro i j
    exact (ha (e i) (e j)).trans
      (e.sum_comp (fun k => c (e i, e j, k) x • X k x)).symm
  · intro i j k l
    rw [nested_reindex, nested_reindex, nested_reindex]
    exact hj (e i) (e j) (e k) (e l)

/-- Equality on germs under a change of labels. -/
theorem germSpan_reindex (e : J ≃ I) (X : I → E → E) (x : E) :
    germSpan (X ∘ e) x = germSpan X x := by
  apply Set.Subset.antisymm
  · rintro Z ⟨g, hg, hZ⟩
    refine ⟨g ∘ e.symm, ?_, ?_⟩
    · filter_upwards [hg] with y hy
      exact fun i => hy (e.symm i)
    · filter_upwards [hZ] with y hy
      rw [hy]
      exact Fintype.sum_equiv e _ _ (fun j => by simp)
  · rintro Z ⟨g, hg, hZ⟩
    refine ⟨g ∘ e, ?_, ?_⟩
    · filter_upwards [hg] with y hy
      exact fun j => hy (e j)
    · filter_upwards [hZ] with y hy
      exact hy.trans (e.sum_comp (fun i => g i y • X i y)).symm

/-- Extra zero-anchor generators preserve the smooth span at every point. -/
theorem germSpan_extra (X : I → E → E) (Y : I ⊕ J → E → E)
    (hx : ∀ i, Y (.inl i) = X i) (hz : ∀ j, Y (.inr j) = 0) (x : E) :
    germSpan X x = germSpan Y x := by
  apply Set.Subset.antisymm
  · rintro Z ⟨g, hg, hZ⟩
    refine ⟨Sum.elim g (fun _ => fun _ => 0), ?_, ?_⟩
    · filter_upwards [hg] with y hy
      rintro (i | j)
      · exact hy i
      · exact contDiffAt_const
    · filter_upwards [hZ] with y hy
      simpa [Fintype.sum_sum_type, hx, hz] using hy
  · rintro Z ⟨g, hg, hZ⟩
    refine ⟨fun i => g (.inl i), ?_, ?_⟩
    · filter_upwards [hg] with y hy
      exact fun i => hy (.inl i)
    · filter_upwards [hZ] with y hy
      simpa [Fintype.sum_sum_type, hx, hz] using hy

/-- A global frame on the enlarged bundle gives a local realization of rank
`8 + N` at every point as soon as the extra `N` generators have zero anchor. -/
theorem realizable_extra {N : ℕ} (X : Fin 8 → E → E) (Y : Fin 8 ⊕ Fin N → E → E)
    (c : (Fin 8 ⊕ Fin N) × (Fin 8 ⊕ Fin N) × (Fin 8 ⊕ Fin N) → E → ℝ)
    (h : ∀ x, FrameAt Y c x) (hx : ∀ i, Y (.inl i) = X i) (hz : ∀ i, Y (.inr i) = 0)
    (x : E) : Realizable X (8 + N) x := by
  let e : Fin (8 + N) ≃ Fin 8 ⊕ Fin N := finSumFinEquiv.symm
  refine ⟨Y ∘ e, relabel e c, Eventually.of_forall fun y => ?_⟩
  exact ⟨(h y).reindex e, (germSpan_extra X Y hx hz y).trans (germSpan_reindex e Y y).symm⟩

end SingFoli.Accumulation
