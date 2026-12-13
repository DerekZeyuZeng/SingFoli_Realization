import SingFoli.GermStalk
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The flat abelian comparison in §8

The eight coordinate fields transverse to the ninth coordinate are scaled by
`expNegInvGlue (z ^ 2)`. Their brackets vanish identically. The multiplier is
flat at zero and strictly positive away from the hyperplane `z = 0`.
-/

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace SingFoli.SmoothModel

open SingFoli.Accumulation SingFoli.Syzygy.Origin SingFoli.SmoothGerm
open SingFoli.Anchors (Coord VF)
open MvPolynomial (pderiv)

/-- The first eight coordinates, in the order of the real chart. -/
def comparisonCoord : Fin 8 → Coord :=
  ![.x false, .x true, .y false, .y true, .a false, .a true, .b false, .b true]

private theorem coord_injective : Function.Injective comparisonCoord := by
  have h : ∀ i j, comparisonCoord i = comparisonCoord j → i = j := by decide
  exact fun {_ _} => h _ _

private theorem coord_ne_z (i : Fin 8) : comparisonCoord i ≠ .z := by
  fin_cases i <;> decide

private def axis (i : Fin 8) : Space := field 0 (pderiv (comparisonCoord i) : VF) 0

private def zProj : Space →L[ℝ] ℝ := fderiv ℝ (read .z) 0

private theorem zProj_apply (x : Space) : zProj x = read .z x := fderiv_read _ _ _

private def glueField (i : Fin 8) (t : ℝ) : Space := expNegInvGlue t • axis i

private theorem glue_smooth (i : Fin 8) : ContDiff ℝ ∞ (glueField i) :=
  expNegInvGlue.contDiff.smul contDiff_const

/-- On the negative half-line the field vanishes locally. Continuity of
every derivative extends this vanishing to the endpoint. -/
private theorem glue_flat (i : Fin 8) (d : ℕ) :
    iteratedFDeriv ℝ d (glueField i) 0 = 0 := by
  have hs : tsupport (glueField i) ⊆ Ici (0 : ℝ) := by
    apply closure_minimal _ isClosed_Ici
    intro t ht
    by_contra hn
    apply ht
    rw [glueField, expNegInvGlue.zero_of_nonpos (lt_of_not_ge hn).le, zero_smul]
  have hc := ((glue_smooth i).continuous_iteratedFDeriv
    (mod_cast le_top : (d : WithTop ℕ∞) ≤ ∞)).continuousAt (x := 0)
  apply tendsto_nhds_unique (hc.continuousWithinAt (s := Iio 0))
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  symm
  by_contra h
  exact (not_le.mpr (show t < 0 from ht)) (hs (support_iteratedFDeriv_subset d h))

private def compCurve (i : Fin 8) (t : ℝ) : Space := glueField i (t ^ 2)

private theorem curve_smooth (i : Fin 8) : ContDiff ℝ ∞ (compCurve i) :=
  (glue_smooth i).comp (contDiff_id.pow 2)

private theorem transverse (i j : Fin 8) (x : Space) :
    fderiv ℝ (compCurve i ∘ zProj) x (compCurve j (zProj x)) = 0 := by
  have hi := (curve_smooth i).differentiable (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hz : zProj (axis j) = 0 := by
    rw [zProj_apply, axis, read_partial, if_neg (coord_ne_z j)]
  rw [fderiv_comp x (hi _) (zProj.differentiableAt), ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ (compCurve i) (zProj x) (zProj (expNegInvGlue (zProj x ^ 2) • axis j)) = 0
  rw [map_smul, hz, smul_zero, map_zero]

/-- The abelian action with multiplier `exp (-1 / z²)` off the hyperplane. -/
def comparison : System (Fin 8) Space where
  X i := compCurve i ∘ zProj
  c _ := 0
  smoothX i := (curve_smooth i).comp zProj.contDiff
  smoothC _ := contDiff_const
  bracket i j x := by
    change fderiv ℝ (compCurve j ∘ zProj) x (compCurve i (zProj x)) -
      fderiv ℝ (compCurve i ∘ zProj) x (compCurve j (zProj x)) = _
    simp only [transverse, sub_zero, Pi.zero_apply, zero_smul, Finset.sum_const_zero]

theorem comparison_X (i : Fin 8) (x : Space) :
    comparison.X i x = expNegInvGlue (read .z x ^ 2) •
      field 0 (pderiv (comparisonCoord i) : VF) 0 := by
  rw [← zProj_apply]
  rfl

theorem comparison_c (t : Fin 8 × Fin 8 × Fin 8) : comparison.c t = 0 := rfl

/-- All derivatives vanish by the higher chain rule. Each term contains
a derivative of the outer one-sided glue function evaluated at zero. -/
theorem comparison_flat (i : Fin 8) : SmoothFlat (comparison.X i) := by
  refine ⟨comparison.smoothX i, ?_⟩
  intro d
  let g : Space → ℝ := fun x => zProj x ^ 2
  have hg : ContDiff ℝ ∞ g := zProj.contDiff.pow 2
  have hz : g 0 = 0 := by simp [g]
  change iteratedFDeriv ℝ d (glueField i ∘ g) 0 = 0
  rw [iteratedFDeriv_comp (glue_smooth i).contDiffAt hg.contDiffAt (mod_cast le_top), hz]
  apply Finset.sum_eq_zero
  intro c _
  apply ContinuousMultilinearMap.ext
  intro w
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  simp only [ftaylorSeries, glue_flat, ContinuousMultilinearMap.zero_apply]

private theorem component_sum (a : Fin 8 → ℝ) (x : Space) (j : Fin 8) :
    fderiv ℝ (read (comparisonCoord j)) 0 (∑ i, a i • comparison.X i x) =
      a j * expNegInvGlue (read .z x ^ 2) := by
  rw [map_sum]
  simp only [comparison_X, map_smul, fderiv_read, read_partial, coord_injective.eq_iff,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The eight generators form a free basis of their image on germs.
Continuity rules out relations supported in the hyperplane. -/
theorem comparison_free : Function.Injective (imageMap comparison) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  funext j
  change u j = 0
  apply SmoothGerm.ext
  refine EventuallyEq.trans ?_ rep_zero.symm
  apply cancel_read_eventually .z ((rep_smooth (u j)).mono fun _ hy => hy.continuousAt)
  filter_upwards [(imageMap_zero comparison u).mp hu] with x hx
  by_cases hz : read .z x = 0
  · exact mul_eq_zero_of_left hz _
  have hp := expNegInvGlue.pos_of_pos (sq_pos_of_ne_zero hz)
  have h := component_sum (fun i => rep (u i) x) x j
  rw [hx, map_zero] at h
  exact mul_eq_zero_of_right _ ((mul_eq_zero.mp h.symm).resolve_right hp.ne')

/-- The commuting fields themselves give a rank-eight local frame. -/
theorem comparison_realizable : Realizable comparison.X 8 0 := by
  refine ⟨comparison.X, comparison.c, Eventually.of_forall fun x => ⟨?_, rfl⟩⟩
  refine ⟨fun i => (comparison.smoothX i).contDiffAt,
    fun t => (comparison.smoothC t).contDiffAt, ?_, fun i j => comparison.bracket i j x, ?_⟩
  · intro i j k
    simp [comparison_c]
  · intro i j k l
    simp [nested, comparison_c]

end SingFoli.SmoothModel
