import SingFoli.RadialGerm
import SingFoli.Polarization
import Mathlib.Analysis.NormedSpace.Real

/-!
# Vanishing of mixed jets from radial flatness

Polarization preserves the hypothesis of vanishing diagonal derivatives after
one constant directional differentiation. Induction removes the last argument
of the iterated Fréchet derivative at each step.
-/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace SingFoli.SmoothGerm

open SingFoli.Syzygy.Origin

private theorem same_jet {f g : Space → ℝ} (h : f =ᶠ[𝓝 0] g) (n : ℕ) :
    iteratedFDeriv ℝ n f 0 = iteratedFDeriv ℝ n g 0 := by
  have hw : f =ᶠ[𝓝[Set.univ] 0] g := by simpa using h
  simpa only [iteratedFDerivWithin_univ] using
    hw.iteratedFDerivWithin_eq (𝕜 := ℝ) h.eq_of_nhds n

/-- All mixed derivatives vanish if every power of every constant
directional derivative vanishes at zero. -/
theorem mixed_zero {f : R}
    (h : ∀ (n : ℕ) (u : Space), ε (((dir u) ^ n) f) = 0) (n : ℕ) :
    iteratedFDeriv ℝ n (rep f) 0 = 0 := by
  induction n generalizing f with
  | zero =>
    apply ContinuousMultilinearMap.ext
    intro m
    simpa [ε_apply] using h 0 0
  | succ n ih =>
    apply ContinuousMultilinearMap.ext
    intro m
    let v := m (Fin.last n)
    have hp := SingFoli.Jet.polarize dir dir_commute ε.toLinearMap f h v
    have hz := ih (f := dir v f) hp
    let L : (Space →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have he : rep (dir v f) =ᶠ[𝓝 0] L ∘ fderiv ℝ (rep f) := rep_dir v f
    have hs : ContDiffAt ℝ ∞ (fderiv ℝ (rep f)) 0 :=
      (rep_smooth f).self_of_nhds.fderiv_right le_rfl
    have hn : (n : WithTop ℕ∞) ≤ ∞ :=
      WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤)
    rw [same_jet he n, L.iteratedFDeriv_comp_left hs hn] at hz
    rw [iteratedFDeriv_succ_apply_right]
    exact DFunLike.congr_fun hz (Fin.init m)

/-- A zero vector can also be written as a scalar multiple of a unit
vector. This avoids imposing any positive-order assumption on the jet. -/
private theorem unit_factor (v : Space) : ∃ u : Space, ‖u‖ = 1 ∧ ‖v‖ • u = v := by
  by_cases hv : v = 0
  · obtain ⟨u, hu⟩ := exists_norm_eq Space zero_le_one
    exact ⟨u, hu, by simp [hv]⟩
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- Testing the diagonal derivatives on just the unit sphere suffices
for the entire Taylor series to vanish. -/
theorem radial_flat {f : Space → ℝ} (hf : SmoothNear f)
    (h : ∀ (n : ℕ) (u : Space), ‖u‖ = 1 → iteratedFDeriv ℝ n f 0 (fun _ => u) = 0)
    (n : ℕ) : iteratedFDeriv ℝ n f 0 = 0 := by
  rw [← same_jet (rep_mk f hf) n]
  apply mixed_zero
  intro k v
  rw [dir_pow, same_jet (rep_mk f hf) k]
  obtain ⟨u, hu, huv⟩ := unit_factor v
  have he := (iteratedFDeriv ℝ k f 0).map_smul_univ (fun _ => ‖v‖) (fun _ => u)
  rw [h k u hu, smul_zero] at he
  simpa only [huv] using he

end SingFoli.SmoothGerm
