import SingFoli.Accumulation
import SingFoli.Syzygy
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Repeated Rolle along the accumulating rays

For each order, the derivative along each sufficiently short ray has a zero
strictly away from the origin. Continuity along convergent subsequences gives
vanishing at the origin in every unit direction, providing the second endpoint
for Rolle's theorem at the next order.
-/

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace SingFoli.SmoothModel

open SingFoli.Accumulation SingFoli.Syzygy.Origin

/-- The diagonal of the iterated Fréchet derivative. -/
def radial (f : Space → ℝ) (d : ℕ) (x u : Space) : ℝ :=
  iteratedFDeriv ℝ d f x (fun _ => u)

variable {v : ℕ → Space} {f : Space → ℝ}

private theorem smooth_iterated {x : Space} (h : ContDiffAt ℝ ∞ f x) (d : ℕ) :
    ContDiffAt ℝ ∞ (iteratedFDeriv ℝ d f) x := by
  apply h.iteratedFDeriv_right
  apply le_of_eq
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.cast_succ, ← add_assoc, ih]; rfl

private theorem radial_deriv (d : ℕ) (u : Space) {t : ℝ}
    (hf : ContDiffAt ℝ ∞ f (t • u)) :
    HasDerivAt (fun s : ℝ => radial f d (s • u) u) (radial f (d + 1) (t • u) u) t := by
  have hline : HasDerivAt (fun s : ℝ => s • u) u t := by
    simpa using (hasDerivAt_id' t).smul_const u
  have hi := (smooth_iterated hf d).differentiableAt
    (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  have hdiff := hi.hasFDerivAt.comp_hasDerivAt t hline
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => Space) ℝ (fun _ => u)
  exact L.hasFDerivAt.comp_hasDerivAt t hdiff

private theorem scale_limit : Tendsto scale atTop (𝓝 (0 : ℝ)) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp (tendsto_add_atTop_nat 1)

private def RayZeros (v : ℕ → Space) (f : Space → ℝ) (d : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ a : ℝ, 0 < a ∧ a ≤ scale n ∧ radial f d (a • v n) (v n) = 0

private theorem radial_limit
    (hd : ∀ u : Space, ‖u‖ = 1 → ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 u))
    (hf : ContDiffAt ℝ ∞ f 0) {d : ℕ} (hz : RayZeros v f d)
    (u : Space) (hu : ‖u‖ = 1) : radial f d 0 u = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hz
  choose! a ha using hN
  have ht : Tendsto a atTop (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds scale_limit
      ((eventually_ge_atTop N).mono (fun n hn => (ha n hn).1.le))
      ((eventually_ge_atTop N).mono (fun n hn => (ha n hn).2.1))
  obtain ⟨φ, hφ, hvφ⟩ := hd u hu
  have hx : Tendsto (fun n => a (φ n) • v (φ n)) atTop (𝓝 (0 : Space)) := by
    simpa only [zero_smul, Function.comp_def] using (ht.comp hφ.tendsto_atTop).smul hvφ
  have hi := (smooth_iterated hf d).continuousAt.tendsto.comp hx
  have hu' : Tendsto (fun n (_ : Fin d) => v (φ n)) atTop (𝓝 (fun _ : Fin d => u)) :=
    tendsto_pi_nhds.mpr (fun _ => hvφ)
  have he : Tendsto (fun n => radial f d (a (φ n) • v (φ n)) (v (φ n)))
      atTop (𝓝 (radial f d 0 u)) := hi.eval hu'
  apply tendsto_nhds_unique he
  exact tendsto_const_nhds.congr' ((hφ.tendsto_atTop.eventually (eventually_ge_atTop N)).mono
    (fun n hn => (ha (φ n) hn).2.2.symm))

/-- Vanishing on all sufficiently late centers forces all iterated directional
derivatives at the accumulation point to vanish in every unit direction. -/
theorem radial_zero (hv : ∀ n, ‖v n‖ = 1)
    (hd : ∀ u : Space, ‖u‖ = 1 → ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 u))
    (hf : ∀ᶠ x in 𝓝 (0 : Space), ContDiffAt ℝ ∞ f x)
    (hz : ∀ᶠ n in atTop, f (center v n) = 0)
    (d : ℕ) (u : Space) (hu : ‖u‖ = 1) : radial f d 0 u = 0 := by
  refine radial_limit hd hf.self_of_nhds ?_ u hu
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hf
  induction d with
  | zero =>
    filter_upwards [hz] with n hn
    exact ⟨scale n, scale_pos n, le_rfl, hn⟩
  | succ d ih =>
    have small : ∀ᶠ n in atTop, scale n < ε := scale_limit.eventually (gt_mem_nhds hε)
    have hzero := radial_limit hd hf.self_of_nhds ih
    filter_upwards [ih, small] with n hn he
    obtain ⟨a, ha, hale, haz⟩ := hn
    have hs (s : ℝ) (hh : s ∈ Icc 0 a) : ContDiffAt ℝ ∞ f (s • v n) := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hh.1, hv, mul_one]
      exact hh.2.trans_lt (hale.trans_lt he)
    have hder (s : ℝ) (hs' : s ∈ Icc 0 a) := radial_deriv d (v n) (hs s hs')
    have hends : radial f d ((0 : ℝ) • v n) (v n) = radial f d (a • v n) (v n) := by
      rw [zero_smul, hzero (v n) (hv n), haz]
    obtain ⟨b, hb, hbz⟩ := exists_hasDerivAt_eq_zero
      (f := fun t : ℝ => radial f d (t • v n) (v n))
      (f' := fun t : ℝ => radial f (d + 1) (t • v n) (v n)) ha
      (fun s hs' => (hder s hs').continuousAt.continuousWithinAt)
      hends (fun s hs' => hder s (Ioo_subset_Icc_self hs'))
    exact ⟨b, hb.1, hb.2.le.trans hale, hbz⟩

end SingFoli.SmoothModel
