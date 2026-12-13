import SingFoli.Syzygy
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Decay of a flat germ in §8

At the successor step a bound on the derivative over the closed ball
of radius `‖x‖` gains one power of that radius by the mean value inequality.
The induction includes normed targets so it also applies to the derivative.
-/

open scoped Topology ContDiff
open Filter Asymptotics Metric SingFoli.Syzygy.Origin

namespace SingFoli.SmoothModel

private theorem flat_estimate {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Space → F),
      (∀ᶠ x in 𝓝 (0 : Space), ContDiffAt ℝ ∞ f x) →
      (∀ n : ℕ, iteratedFDeriv ℝ n f 0 = 0) →
      ∀ᶠ x in 𝓝 (0 : Space), ‖f x‖ ≤ ε * ‖x‖ ^ d := by
  induction d with
  | zero =>
    intro F _ _ f hf h0
    have hz : ‖f 0‖ = 0 := by
      simpa only [norm_iteratedFDeriv_zero, norm_zero] using congrArg norm (h0 0)
    have ht := hf.self_of_nhds.continuousAt.tendsto.norm
    rw [hz] at ht
    simpa only [pow_zero, mul_one] using
      (ht.eventually (gt_mem_nhds hε)).mono (fun _ hx => le_of_lt hx)
  | succ d ih =>
    intro F _ _ f hf h0
    have hz : f 0 = 0 := by
      apply norm_eq_zero.mp
      simpa only [norm_iteratedFDeriv_zero, norm_zero] using congrArg norm (h0 0)
    have hd : ∀ᶠ x in 𝓝 (0 : Space), ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
      hf.mono (fun _ hx => hx.fderiv_right le_rfl)
    have hflat : ∀ n, iteratedFDeriv ℝ n (fderiv ℝ f) 0 = 0 := by
      intro n
      apply norm_eq_zero.mp
      rw [norm_iteratedFDeriv_fderiv, h0, norm_zero]
    obtain ⟨r, hr, hb⟩ := eventually_nhds_iff_ball.mp (hf.and (ih (fderiv ℝ f) hd hflat))
    filter_upwards [ball_mem_nhds (0 : Space) hr] with x hx
    have hxr : ‖x‖ < r := by simpa only [mem_ball, dist_zero_right] using hx
    have hs : closedBall (0 : Space) ‖x‖ ⊆ ball (0 : Space) r :=
      closedBall_subset_ball hxr
    have hdif : ∀ y ∈ closedBall (0 : Space) ‖x‖, DifferentiableAt ℝ f y :=
      fun y hy => (hb y (hs hy)).1.differentiableAt
        (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    have hbound : ∀ y ∈ closedBall (0 : Space) ‖x‖, ‖fderiv ℝ f y‖ ≤ ε * ‖x‖ ^ d := by
      intro y hy
      have hyx : ‖y‖ ≤ ‖x‖ := by simpa only [mem_closedBall, dist_zero_right] using hy
      exact (hb y (hs hy)).2.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hyx d) hε.le)
    have hmv := (convex_closedBall (0 : Space) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      hdif hbound (mem_closedBall_self (norm_nonneg x))
      (show x ∈ closedBall (0 : Space) ‖x‖ by simp)
    simpa only [hz, sub_zero, pow_succ, mul_assoc] using hmv

/-- A smooth scalar germ with all derivatives zero is little-o of every
nonnegative integer power of the norm, including the constant power. -/
theorem flat_decay {f : Space → ℝ}
    (hf : ∀ᶠ x in 𝓝 (0 : Space), ContDiffAt ℝ ∞ f x)
    (h0 : ∀ n : ℕ, iteratedFDeriv ℝ n f 0 = 0) (d : ℕ) :
    f =o[𝓝 (0 : Space)] (fun x => ‖x‖ ^ d) := by
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [flat_estimate hε d f hf h0] with x hx
  simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) d)] using hx

end SingFoli.SmoothModel
