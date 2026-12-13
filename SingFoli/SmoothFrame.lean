import SingFoli.SmoothEval
import SingFoli.Accumulation
import SingFoli.Enlargement

/-!
# Evaluation of polynomial frame equations

A polynomial bracket compatible with its anchor and satisfying Jacobi
gives a smooth Lie algebroid frame in every translated chart. The nested
frame bracket includes the directional derivative of each structure
function, obtained from the Leibniz rule before evaluation.
-/

noncomputable section

namespace SingFoli.SmoothModel

open SingFoli.Anchors SingFoli.Syzygy.Origin SingFoli.Accumulation
open SingFoli.Enlargement

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem expand_section (v : I → R) :
    ∑ i, v i • (unitVec i : I → R) = v := by
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · simp [unitVec]
  · intro i _ hi
    simp [unitVec, Ne.symm hi]
  · simp

private theorem anchor_expand (A : Table I R) (v : I → R) :
    A.ρ v = ∑ i, v i • A.ρ (unitVec i) := by
  simpa only [map_sum, map_smul] using congrArg A.ρ (expand_section v).symm

omit [DecidableEq I] in
private def bracket_additive (A : Table I R) (u : I → R) : (I → R) →+ (I → R) where
  toFun := A.bracket u
  map_add' := A.bracket_add u
  map_zero' := by simpa using A.leibniz u 0 0

/-- Expansion in the second argument, including the anchor derivative. -/
theorem bracket_component (A : Table I R) (u v : I → R) (l : I) :
    A.bracket u v l = A.ρ u (v l) + ∑ m, v m * A.bracket u (unitVec m) l := by
  have h := congrArg (bracket_additive A u) (expand_section v).symm
  rw [map_sum] at h
  change A.bracket u v = ∑ m, A.bracket u (v m • unitVec m) at h
  have hd : ∑ m, A.ρ u (v m) * (unitVec m : I → R) l = A.ρ u (v l) := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun (expand_section (fun m => A.ρ u (v m))) l
  rw [h]
  simp only [A.leibniz, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib]
  rw [hd, add_comm]

/-- An anchor-compatible bracket induces the smooth frame commutator,
even if Jacobi has not yet been imposed. -/
theorem smooth_commutator (p x : Space) (A : Table I R) (hc : A.Compatible)
    (u v : I → R) :
    VectorField.lieBracket ℝ (field p (A.ρ u)) (field p (A.ρ v)) x =
      ∑ m, ev p x (A.bracket u v m) • field p (A.ρ (unitVec m)) x := by
  have h : ⁅A.ρ u, A.ρ v⁆ = A.ρ (A.bracket u v) := by
    apply Derivation.ext
    intro f
    rw [Derivation.commutator_apply]
    exact (hc u v f).symm
  rw [field_lie, h, anchor_expand A (A.bracket u v)]
  exact field_sum p x (A.bracket u v) (fun m => A.ρ (unitVec m))

/-- Evaluation commutes with the right-nested frame bracket. -/
theorem smooth_nested (p x : Space) (A : Table I R) (i j k l : I) :
    nested (fun i => field p (A.ρ (unitVec i)))
      (fun t y => ev p y (A.bracket (unitVec t.1) (unitVec t.2.1) t.2.2)) x i j k l =
    ev p x (A.bracket (unitVec i) (A.bracket (unitVec j) (unitVec k)) l) := by
  unfold nested
  dsimp only
  rw [ev_deriv, bracket_component A (unitVec i) (A.bracket (unitVec j) (unitVec k)) l]
  simp only [map_add, map_sum, map_mul]

/-- A compatible polynomial table with Jacobi satisfies the smooth frame
equations on the whole translated chart. -/
theorem smooth_frame (p x : Space) (A : Table I R) (hc : A.Compatible)
    (hj : ∀ u v w, A.bracket u (A.bracket v w) + A.bracket v (A.bracket w u) +
      A.bracket w (A.bracket u v) = 0) :
    FrameAt (fun i => field p (A.ρ (unitVec i)))
      (fun t y => ev p y (A.bracket (unitVec t.1) (unitVec t.2.1) t.2.2)) x := by
  refine ⟨fun i => (field_smooth p (A.ρ (unitVec i))).contDiffAt,
    fun t => (ev_smooth p (A.bracket (unitVec t.1) (unitVec t.2.1) t.2.2)).contDiffAt,
    ?_, fun i j => smooth_commutator p x A hc (unitVec i) (unitVec j), ?_⟩
  · intro i j k
    simp only [A.skew (unitVec i) (unitVec j), Pi.neg_apply, map_neg]
  · intro i j k l
    rw [smooth_nested p x A i j k l, smooth_nested p x A j k i l, smooth_nested p x A k i j l]
    simpa only [Pi.add_apply, Pi.zero_apply, map_add, map_zero] using
      congrArg (ev p x) (congrFun (hj (unitVec i) (unitVec j) (unitVec k)) l)

end SingFoli.SmoothModel
