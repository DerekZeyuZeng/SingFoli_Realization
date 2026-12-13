import SingFoli.SphereChart
import SingFoli.Accumulation
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Intrinsic frame equations on the sphere

The anchor is a family of tangent vector fields on the sphere. Both the
anchor equation and the derivative term of the Jacobi equation are natural
under the stereographic chart. This gives the Euclidean frame equations
for the pulled-back fields, with the same number of frame elements.
-/

noncomputable section

open scoped Manifold ContDiff
open SingFoli.Syzygy.Origin VectorField

namespace SingFoli.SphereModel

variable {ι : Type} [Fintype ι]

/-- Intrinsic coefficient of a right-nested bracket of frame elements. -/
def mnested (Y : ι → ∀ x : S, TangentSpace I x) (c : ι × ι × ι → S → ℝ)
    (x : S) (i j k l : ι) : ℝ :=
  let d : ℝ := mfderiv I 𝓘(ℝ, ℝ) (c (j,k,l)) x (Y i x)
  d + ∑ m, c (j,k,m) x * c (i,m,l) x

/-- The frame equations at a point of the sphere, stated on its tangent bundle.
A realization requires these identities on a neighborhood. -/
def MFrameAt (Y : ι → ∀ x : S, TangentSpace I x) (c : ι × ι × ι → S → ℝ)
    (x : S) : Prop :=
  (∀ i, ContMDiffAt I I.tangent ∞ (fun z => (Y i z : TangentBundle I S)) x) ∧
  (∀ t, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (c t) x) ∧
  (∀ i j k, c (i,j,k) x = - c (j,i,k) x) ∧
  (∀ i j, mlieBracket I (Y i) (Y j) x = ∑ k, c (i,j,k) x • Y k x) ∧
  (∀ i j k l, mnested Y c x i j k l + mnested Y c x j k i l + mnested Y c x k i j l = 0)

private theorem one_le_smooth : (1 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)

private theorem need_two : minSmoothness ℝ 2 ≤ ∞ := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)

private theorem inv_diff (y : Space) : (mfderiv J I chart.symm y).IsInvertible :=
  ⟨chart_diff.symm.mfderiv (show y ∈ chart.target by simp), rfl⟩

/-- Directional derivatives of a scalar function commute with chart pullback. -/
theorem derivative_pullback (f : S → ℝ) (V : ∀ z : S, TangentSpace I z) (y : Space)
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f (chart.symm y)) :
    fderiv ℝ (f ∘ chart.symm) y (mpullback J I chart.symm V y) =
      mfderiv I 𝓘(ℝ, ℝ) f (chart.symm y) (V (chart.symm y)) := by
  have he : mfderiv J I chart.symm y (mpullback J I chart.symm V y) = V (chart.symm y) :=
    ((inv_diff y).inverse_apply_eq.mp rfl).symm
  have h := mfderiv_comp_apply y (hf.mdifferentiableAt one_le_smooth)
    ((chart_symm_smooth y).mdifferentiableAt one_le_smooth) (mpullback J I chart.symm V y)
  rw [mfderiv_eq_fderiv, he] at h
  exact h

private theorem flat_lie (V W : Space → Space) :
    mlieBracket J V W = lieBracket ℝ V W := by
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin_univ]

/-- Compatibility of the intrinsic and Euclidean Lie brackets. -/
theorem bracket_pullback (V W : ∀ z : S, TangentSpace I z) (y : Space)
    (hV : ContMDiffAt I I.tangent ∞ (fun z => (V z : TangentBundle I S)) (chart.symm y))
    (hW : ContMDiffAt I I.tangent ∞ (fun z => (W z : TangentBundle I S)) (chart.symm y)) :
    lieBracket ℝ (mpullback J I chart.symm V) (mpullback J I chart.symm W) y =
      mpullback J I chart.symm (mlieBracket I V W) y := by
  haveI : IsManifold I (minSmoothness ℝ 2) S := IsManifold.of_le (n := ω) le_top
  rw [← flat_lie]
  exact (mpullback_mlieBracket (I := J) (I' := I) (f := chart.symm) (V := V) (W := W)
    (x₀ := y) (hV.mdifferentiableAt one_le_smooth) (hW.mdifferentiableAt one_le_smooth)
    (chart_symm_smooth y) need_two).symm

theorem nested_pullback (Y : ι → ∀ x : S, TangentSpace I x)
    (c : ι × ι × ι → S → ℝ) (y : Space)
    (hc : ∀ t, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (c t) (chart.symm y)) (i j k l : ι) :
    Accumulation.nested (fun i => mpullback J I chart.symm (Y i))
      (fun t => c t ∘ chart.symm) y i j k l = mnested Y c (chart.symm y) i j k l := by
  exact congrArg (fun d : ℝ => d + ∑ m, c (j,k,m) (chart.symm y) * c (i,m,l) (chart.symm y))
    (derivative_pullback (c (j,k,l)) (Y i) y (hc (j,k,l)))

/-- Pulling back a smooth sphere frame gives a smooth frame on the chart. -/
theorem frame_pullback (Y : ι → ∀ x : S, TangentSpace I x)
    (c : ι × ι × ι → S → ℝ) (y : Space) (h : MFrameAt Y c (chart.symm y)) :
    Accumulation.FrameAt (fun i => mpullback J I chart.symm (Y i))
      (fun t => c t ∘ chart.symm) y := by
  obtain ⟨hY, hc, hs, hb, hj⟩ := h
  refine ⟨?_, ?_, hs, ?_, ?_⟩
  · intro i
    apply (contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ)
      (V := mpullback J I chart.symm (Y i)) (x := y)).mp
    exact ContMDiffAt.mpullback_vectorField_preimage (V := Y i)
      (hY i) (chart_symm_smooth y) (inv_diff y) le_rfl
  · intro t
    exact ((hc t).comp y (chart_symm_smooth y)).contDiffAt
  · intro i j
    rw [bracket_pullback _ _ y (hY i) (hY j), mpullback_apply, hb, map_sum]
    exact Finset.sum_congr rfl (fun k _ => map_smul _ _ _)
  · intro i j k l
    rw [nested_pullback Y c y hc, nested_pullback Y c y hc, nested_pullback Y c y hc]
    exact hj i j k l

end SingFoli.SphereModel
