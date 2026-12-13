import SingFoli.Syzygy
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The stereographic chart for §7

The eleven real coordinates used by the polynomial system carry the product
norm. Composing stereographic projection with a continuous linear equivalence
places this coordinate system on the complement of a pole in the unit sphere.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open SingFoli.Syzygy.Origin

namespace SingFoli.SphereModel

abbrev Ambient := EuclideanSpace ℝ (Fin 12)
abbrev S : Type := Metric.sphere (0 : Ambient) 1
abbrev I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 11))
abbrev J := 𝓘(ℝ, Space)

/-- The first coordinate vector is the point omitted by the chart. -/
def pole : S :=
  ⟨EuclideanSpace.single 0 1, by simp [Metric.mem_sphere, EuclideanSpace.norm_single]⟩

private def changeBasis : EuclideanSpace ℝ (Fin 11) ≃L[ℝ] Space :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [Space, finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_fin_fun])

/-- Mathlib chooses the stereographic chart at a point by projecting
from its antipode. -/
private def stereo : PartialHomeomorph S (EuclideanSpace ℝ (Fin 11)) :=
  chartAt (EuclideanSpace ℝ (Fin 11)) (-pole)

private theorem stereo_source : stereo.source = {pole}ᶜ := by
  letI : Fact (Module.finrank ℝ Ambient = 11 + 1) := ⟨finrank_euclideanSpace_fin⟩
  change (stereographic' 11 (- -pole)).source = _
  rw [stereographic'_source, neg_neg]

private theorem stereo_target : stereo.target = Set.univ := by
  letI : Fact (Module.finrank ℝ Ambient = 11 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact stereographic'_target (n := 11) (- -pole)

/-- The chart used to transplant the compactly supported smooth system. -/
def chart : PartialHomeomorph S Space :=
  stereo.trans changeBasis.toHomeomorph.toPartialHomeomorph

theorem chart_source : chart.source = {pole}ᶜ := by
  simp [chart, PartialHomeomorph.trans_source, stereo_source]

@[simp] theorem chart_target : chart.target = Set.univ := by
  simp [chart, PartialHomeomorph.trans_target, stereo_target]

@[simp] theorem chart_right (y : Space) : chart (chart.symm y) = y :=
  chart.right_inv (by simp)

theorem chart_symm_mem (y : Space) : chart.symm y ∈ chart.source :=
  chart.map_target (by simp)

theorem chart_smooth : ContMDiffOn I J ∞ chart chart.source := by
  have hs : ContMDiffOn I I ∞ stereo stereo.source := contMDiffOn_chart
  have hb : ContMDiff I J ∞ changeBasis := changeBasis.contDiff.contMDiff
  exact (hb.comp_contMDiffOn hs).mono (fun _ h => h.1)

theorem chart_symm_smooth : ContMDiff J I ∞ chart.symm := by
  have hs : ContMDiffOn I I ∞ stereo.symm stereo.target := contMDiffOn_chart_symm
  have hb : ContMDiff J I ∞ changeBasis.symm := changeBasis.symm.contDiff.contMDiff
  rw [stereo_target, contMDiffOn_univ] at hs
  exact hs.comp hb

theorem chart_diff : chart.MDifferentiable I J := by
  have h : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  exact ⟨chart_smooth.mdifferentiableOn h, (chart_symm_smooth.mdifferentiable h).mdifferentiableOn⟩

private def chartDiffeo : PartialDiffeomorph I J S Space ∞ where
  toPartialEquiv := chart.toPartialEquiv
  open_source := chart.open_source
  open_target := chart.open_target
  contMDiffOn_toFun := chart_smooth
  contMDiffOn_invFun := chart_symm_smooth.contMDiffOn

theorem chart_local {x : S} (hx : x ∈ chart.source) :
    IsLocalDiffeomorphAt I J ∞ chart x :=
  ⟨chartDiffeo, hx, fun _ _ => rfl⟩

theorem chart_symm_local (y : Space) : IsLocalDiffeomorphAt J I ∞ chart.symm y :=
  ⟨chartDiffeo.symm, show y ∈ chart.target from by simp, fun _ _ => rfl⟩

theorem symm_comp_deriv {x : S} (hx : x ∈ chart.source) :
    (mfderiv J I chart.symm (chart x)).comp (mfderiv I J chart x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) :=
  chart_diff.symm_comp_deriv hx

theorem comp_symm_deriv (y : Space) :
    (mfderiv I J chart (chart.symm y)).comp (mfderiv J I chart.symm y) =
      ContinuousLinearMap.id ℝ (TangentSpace J y) :=
  chart_diff.comp_symm_deriv (by simp)


/-- Compact subsets of the coordinate space stay away from the omitted pole. -/
theorem chart_complement_near {K : Set Space} (hK : IsCompact K)
    {x : S} (hx : x ∉ chart.source) :
    ∀ᶠ y in 𝓝 x, y ∈ chart.source → chart y ∉ K := by
  have hclosed : IsClosed (chart.symm '' K) :=
    (hK.image chart_symm_smooth.continuous).isClosed
  have hout : x ∈ (chart.symm '' K)ᶜ := by
    rintro ⟨z, _, rfl⟩
    exact hx (chart_symm_mem z)
  filter_upwards [hclosed.isOpen_compl.mem_nhds hout] with y hy hmem hK'
  exact hy ⟨chart y, hK', chart.left_inv hmem⟩

open scoped Classical

/-- Extend a scalar coefficient from the chart by zero. -/
def liftScalar (f : Space → ℝ) (x : S) : ℝ :=
  if x ∈ chart.source then f (chart x) else 0

theorem liftScalar_of_mem (f : Space → ℝ) {x : S} (hx : x ∈ chart.source) :
    liftScalar f x = f (chart x) := if_pos hx

theorem liftScalar_smooth (f : Space → ℝ) (h : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Metric.closedBall (0 : Space) (9/16)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (liftScalar f) := by
  intro x
  by_cases hx : x ∈ chart.source
  · have H : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (f ∘ chart) x :=
      (h.contMDiff (chart x)).comp x (chart_smooth.contMDiffAt (chart.open_source.mem_nhds hx))
    apply H.congr_of_eventuallyEq
    filter_upwards [chart.open_source.mem_nhds hx] with y hy
    exact liftScalar_of_mem f hy
  · apply ContMDiffAt.congr_of_eventuallyEq
      (contMDiffAt_const (c := (0 : ℝ)))
    filter_upwards [chart_complement_near (isCompact_closedBall (0 : Space) (9/16)) hx] with y hy
    by_cases hmem : y ∈ chart.source
    · rw [liftScalar_of_mem f hmem]
      by_contra hne
      exact hy hmem (hs (subset_closure (show chart y ∈ Function.support f from hne)))
    · exact if_neg hmem

end SingFoli.SphereModel
