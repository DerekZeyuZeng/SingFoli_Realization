import SingFoli.SphereChart
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Transport of the chart vector fields to the sphere

We use the inverse of the differential of the chart on its source. The
inverse chart takes the closed support ball to a compact set missing the
pole, so extension by zero agrees with the zero section near the pole.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open SingFoli.Syzygy.Origin VectorField

namespace SingFoli.SphereModel

open Classical in
/-- A vector field in chart coordinates, extended by zero across the pole. -/
def liftField (X : Space → Space) (x : S) : TangentSpace I x :=
  if x ∈ chart.source then mpullback I J chart X x else 0

theorem liftField_of_mem (X : Space → Space) {x : S} (hx : x ∈ chart.source) :
    liftField X x = mpullback I J chart X x := by
  rw [liftField, if_pos hx]

theorem liftField_of_notMem (X : Space → Space) {x : S} (hx : x ∉ chart.source) :
    liftField X x = 0 := by
  rw [liftField, if_neg hx]

theorem liftField_eqOn (X : Space → Space) {x : S} (hx : x ∈ chart.source) :
    ∀ᶠ y in 𝓝 x, liftField X y = mpullback I J chart X y :=
  (chart.open_source.eventually_mem hx).mono fun _ hy => liftField_of_mem X hy

theorem liftField_zero_near (X : Space → Space)
    (hs : tsupport X ⊆ Metric.closedBall (0 : Space) (9 / 16)) {x : S}
    (hx : x ∉ chart.source) : ∀ᶠ y in 𝓝 x, liftField X y = 0 := by
  filter_upwards [chart_complement_near (isCompact_closedBall (0 : Space) (9 / 16)) hx] with y hy
  by_cases h : y ∈ chart.source
  · have hz : X (chart y) = 0 := by
      by_contra ne
      exact hy h (hs (subset_tsupport X ne))
    rw [liftField_of_mem X h, mpullback_apply, hz, map_zero]
  · exact liftField_of_notMem X h

theorem chart_invertible {x : S} (hx : x ∈ chart.source) :
    (mfderiv I J chart x).IsInvertible :=
  ⟨chart_diff.mfderiv hx, rfl⟩

/-- Smoothness as a section of the intrinsic tangent bundle. -/
theorem liftField_smooth (X : Space → Space) (hX : ContDiff ℝ ∞ X)
    (hs : tsupport X ⊆ Metric.closedBall (0 : Space) (9 / 16)) :
    ContMDiff I I.tangent ∞ (fun x : S => (liftField X x : TangentBundle I S)) := by
  intro x
  by_cases hx : x ∈ chart.source
  · have hv := (contMDiffAt_vectorSpace_iff_contDiffAt
        (V := X) (x := chart x) (𝕜 := ℝ)).mpr hX.contDiffAt
    have hc := chart_smooth.contMDiffAt (chart.open_source.mem_nhds hx)
    apply (ContMDiffAt.mpullback_vectorField_preimage (V := X) hv hc
      (chart_invertible hx) le_rfl).congr_of_eventuallyEq
    filter_upwards [liftField_eqOn X hx] with y hy
    rw [hy]
  · have hz : ContMDiff I I.tangent ∞
        (fun y : S => ((0 : TangentSpace I y) : TangentBundle I S)) :=
      Bundle.contMDiff_zeroSection ℝ (TangentSpace I : S → Type _)
    apply (hz x).congr_of_eventuallyEq
    filter_upwards [liftField_zero_near X hs hx] with y hy
    rw [hy]

/-- The inverse chart recovers the initial field, without any support assumption. -/
theorem pullback_liftField (X : Space → Space) :
    mpullback J I chart.symm (liftField X) = X := by
  funext x
  have hi := chart_invertible (chart_symm_mem x)
  rw [mpullback_apply, liftField_of_mem X (chart_symm_mem x), mpullback_apply,
    ← hi.inverse_comp_apply_of_left, comp_symm_deriv, ContinuousLinearMap.inverse_id]
  exact congrArg X (chart_right x)

end SingFoli.SphereModel
