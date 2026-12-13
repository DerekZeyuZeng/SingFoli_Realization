import SingFoli.SmoothGerm
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Analysis.NormedSpace.Real

/-!
# Local algebra of smooth germs

The augmentation ideal lies in the Jacobson radical. A smooth germ represented
by a function nonvanishing off the origin acts injectively by multiplication.
-/

noncomputable section

open Filter
open scoped Topology

namespace SingFoli.SmoothGerm

open SingFoli.Syzygy.Origin

/-- A germ with nonzero value at zero has a smooth reciprocal nearby. -/
theorem isUnit_of_eval_ne_zero {f : R} (hf : ε f ≠ 0) : IsUnit f := by
  rw [ε_apply] at hf
  have hn := (rep_smooth f).self_of_nhds.continuousAt.eventually_ne hf
  have hi : SmoothNear (fun y => (rep f y)⁻¹) := by
    filter_upwards [rep_smooth f, hn] with y hy hne using hy.inv hne
  apply isUnit_of_mul_eq_one f (mk _ hi)
  apply ext
  filter_upwards [rep_mul f (mk _ hi), rep_mk _ hi, rep_one, hn] with y hm he ho hne
  rw [hm, he, ho, mul_inv_cancel₀ hne]

/-- The Jacobson radical criterion needed for Nakayama's lemma. -/
theorem jacobson : RingHom.ker ε ≤ Ideal.jacobson (⊥ : Ideal R) := by
  intro f hf
  have hz : ε f = 0 := RingHom.mem_ker.mp hf
  apply Ideal.mem_jacobson_bot.mpr
  intro g
  apply isUnit_of_eval_ne_zero
  simp [hz]

/-- Cancel a function with no zeros away from the origin. Continuity
recovers the value of the second factor at the possible exceptional point. -/
theorem regular_at_zero {q : Space → ℝ} (hq : SmoothNear q)
    (hne : ∀ x, x ≠ 0 → q x ≠ 0) (f : R) (h : mk q hq * f = 0) : f = 0 := by
  have hm := rep_mul (mk q hq) f
  rw [h] at hm
  have hz : ∀ᶠ y in 𝓝 (0 : Space), q y * rep f y = 0 := by
    filter_upwards [hm, rep_mk q hq, rep_zero] with y he hq' ho
    rw [← hq', ← he, ho]
  have hp : rep f =ᶠ[𝓝[≠] (0 : Space)] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin, hz.filter_mono nhdsWithin_le_nhds] with y hy hprod
    exact (mul_eq_zero.mp hprod).resolve_left (hne y hy)
  have hc : ContinuousAt (rep f) 0 := (rep_smooth f).self_of_nhds.continuousAt
  have h0 : rep f 0 = 0 :=
    tendsto_nhds_unique' (Real.punctured_nhds_module_neBot (0 : Space))
      (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hp.symm)
  apply ext
  refine EventuallyEq.trans ?_ rep_zero.symm
  filter_upwards [hz] with y hy
  by_cases hne' : y = 0
  · exact hne' ▸ h0
  · exact (mul_eq_zero.mp hy).resolve_left (hne y hne')

end SingFoli.SmoothGerm
