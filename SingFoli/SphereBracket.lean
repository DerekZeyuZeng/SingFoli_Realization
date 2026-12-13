import SingFoli.SphereField
import SingFoli.Accumulation
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# The anchor equation in the stereographic chart

On the chart the bracket is natural under the pullback of vector fields.
At the pole both anchored fields vanish, which suffices for the pointwise
bracket identity without a support condition.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open VectorField

namespace SingFoli.SphereModel

open Accumulation Syzygy.Origin

private theorem euclidean_bracket (X Y : Space → Space) :
    mlieBracket J X Y = lieBracket ℝ X Y := by
  change mlieBracketWithin 𝓘(ℝ, Space) X Y Set.univ = _
  rw [mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin_univ]

private theorem chart_bracket (B : System (Fin 8) Space) (i j : Fin 8)
    {x : S} (hx : x ∈ chart.source) :
    mlieBracket I (liftField (B.X i)) (liftField (B.X j)) x =
      mpullback I J chart (lieBracket ℝ (B.X i) (B.X j)) x := by
  have hn : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hd (k : Fin 8) :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt (V := B.X k) (x := chart x)
      (n := ∞) (𝕜 := ℝ)).mpr (B.smoothX k).contDiffAt).mdifferentiableAt
        (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hc := chart_smooth.contMDiffAt (chart.open_source.mem_nhds hx)
  rw [← euclidean_bracket, mpullback_mlieBracket (V := B.X i) (W := B.X j)
    (hd i) (hd j) hc hn]
  exact Filter.EventuallyEq.mlieBracket_vectorField_eq
    (liftField_eqOn (B.X i) hx) (liftField_eqOn (B.X j) hx)

/-- The lifted vector fields satisfy the given system of structure equations. -/
theorem lift_bracket (B : System (Fin 8) Space) (i j : Fin 8) (x : S) :
    mlieBracket I (liftField (B.X i)) (liftField (B.X j)) x =
      ∑ k, liftScalar (B.c (i,j,k)) x • liftField (B.X k) x := by
  by_cases hx : x ∈ chart.source
  · rw [chart_bracket B i j hx, mpullback_apply]
    let L : Space →ₗ[ℝ] TangentSpace I x := (mfderiv I J chart x).inverse.toLinearMap
    change L (lieBracket ℝ (B.X i) (B.X j) (chart x)) = _
    rw [B.bracket, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, liftScalar_of_mem _ hx, liftField_of_mem _ hx]
    rfl
  · change mlieBracketWithin I _ _ Set.univ x = _
    rw [mlieBracketWithin_eq_zero_of_eq_zero (liftField_of_notMem _ hx)
      (liftField_of_notMem _ hx)]
    simp only [liftField_of_notMem _ hx, smul_zero, Finset.sum_const_zero]

end SingFoli.SphereModel
