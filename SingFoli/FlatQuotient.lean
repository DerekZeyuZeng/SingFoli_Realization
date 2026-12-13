import SingFoli.FlatDecay
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Division of a flat function by powers of a positive quadratic form

The coordinates carry the product norm. We use a Euclidean norm in the
denominator, so its square is smooth, and compare norms using the inverse
linear equivalence. Decay at order `2*j+1` gives derivative zero at the
origin for the quotient by the `j`-th power of the quadratic form.
-/

noncomputable section

open scoped ContDiff Topology
open Asymptotics Filter SingFoli.Syzygy.Origin

namespace SingFoli.SmoothModel

private def coordinates : Space ≃L[ℝ] EuclideanSpace ℝ (Fin 11) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [Space, finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_fin_fun])

/-- A fixed smooth quadratic form with zero locus the origin. -/
def q (x : Space) : ℝ := ‖coordinates x‖ ^ 2

theorem q_smooth : ContDiff ℝ ∞ q := coordinates.contDiff.norm_sq ℝ

@[simp] theorem q_zero : q 0 = 0 := by simp [q]

theorem q_ne {x : Space} (hx : x ≠ 0) : q x ≠ 0 :=
  pow_ne_zero _ (norm_ne_zero_iff.mpr (coordinates.map_ne_zero_iff.mpr hx))

private theorem norm_comparison :
    (fun x : Space => ‖x‖) =O[𝓝 (0 : Space)] (fun x => ‖coordinates x‖) := by
  apply IsBigO.of_bound ‖coordinates.symm.toContinuousLinearMap‖
  apply Eventually.of_forall
  intro x
  rw [norm_norm, norm_norm]
  have h := coordinates.symm.toContinuousLinearMap.le_opNorm (coordinates x)
  change ‖coordinates.symm (coordinates x)‖ ≤ _ at h
  rwa [coordinates.symm_apply_apply] at h

/-- Division by a power of `q`, using the zero value of division by zero in ℝ. -/
theorem quotient_deriv_zero {f : Space → ℝ}
    (hf : ∀ᶠ x in 𝓝 (0 : Space), ContDiffAt ℝ ∞ f x)
    (h0 : ∀ n : ℕ, iteratedFDeriv ℝ n f 0 = 0) (j : ℕ) :
    HasFDerivAt (fun x => f x / q x ^ j) (0 : Space →L[ℝ] ℝ) 0 := by
  have hf0 : f 0 = 0 := by
    apply norm_eq_zero.mp
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ), h0 0, norm_zero]
  have hd : f =o[𝓝 (0 : Space)] (fun x => ‖x‖ * q x ^ j) := by
    apply (flat_decay hf h0 (2*j+1)).trans_isBigO
    simpa only [q, pow_succ', pow_mul] using
      (isBigO_refl (fun x : Space => ‖x‖) (𝓝 (0 : Space))).mul ((norm_comparison.pow 2).pow j)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  filter_upwards [isLittleO_iff.mp hd hε] with x hx
  simp only [zero_add, hf0, zero_div, sub_zero, ContinuousLinearMap.zero_apply]
  by_cases hx0 : x = 0
  · simp [hx0, hf0]
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (pow_ne_zero j (q_ne hx0)))]
    rwa [norm_mul, norm_norm, ← mul_assoc] at hx

end SingFoli.SmoothModel
