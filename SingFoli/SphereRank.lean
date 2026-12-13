import SingFoli.SphereSpan
import SingFoli.SphereField
import SingFoli.SphereFrame

/-!
# Local realizing rank on the sphere

All neighborhood conditions refer to a single choice of frame. Equality
of the images means equality of smooth germ modules at each point of
that neighborhood. No regularity is required of extensions of local data
outside the neighborhood.
-/

noncomputable section

open scoped Manifold Topology
open SingFoli.Syzygy.Origin SingFoli.Accumulation VectorField

namespace SingFoli.SphereModel

variable {m r : ℕ}

def MRealizable (X : Fin m → ∀ x : S, TangentSpace I x) (r : ℕ) (p : S) : Prop :=
  ∃ (Y : Fin r → ∀ x : S, TangentSpace I x) (c : Fin r × Fin r × Fin r → S → ℝ),
    ∀ᶠ x in 𝓝 p, MFrameAt Y c x ∧ MGermSpan X x = MGermSpan Y x

theorem pullback_realizable {X : Fin m → ∀ x : S, TangentSpace I x} (y : Space)
    (h : MRealizable X r (chart.symm y)) :
    Realizable (fun i => mpullback J I chart.symm (X i)) r y := by
  obtain ⟨Y,c,hY⟩ := h
  refine ⟨fun i => mpullback J I chart.symm (Y i), fun t => c t ∘ chart.symm, ?_⟩
  filter_upwards [(chart_symm_smooth.continuous.tendsto y).eventually hY] with v hv
  exact ⟨frame_pullback Y c v hv.1, pullback_span v hv.2⟩

theorem lifted_rank {B : System (Fin m) Space} {y : Space} (hm : B.MinimalAt y)
    (hn : ∀ r, ¬ Realizable B.X r y) :
    MMinimalAt (fun i => liftField (B.X i)) (chart.symm y) ∧
    (∀ (k : ℕ) (Z : Fin k → ∀ x : S, TangentSpace I x),
      MGermSpan (fun i => liftField (B.X i)) (chart.symm y) =
      MGermSpan Z (chart.symm y) → m ≤ k) ∧
    ∀ r, ¬ MRealizable (fun i => liftField (B.X i)) r (chart.symm y) := by
  have he : (fun i => mpullback J I chart.symm (liftField (B.X i))) = B.X :=
    funext fun i => pullback_liftField (B.X i)
  refine ⟨minimal_of_pullback y hm (fun i => pullback_liftField (B.X i)), ?_, ?_⟩
  · intro k Z hz
    have h := pullback_span y hz
    rw [he] at h
    exact hm.le_of_germSpan_eq h
  · intro r hr
    have h := pullback_realizable y hr
    rw [he] at h
    exact hn r h

end SingFoli.SphereModel
