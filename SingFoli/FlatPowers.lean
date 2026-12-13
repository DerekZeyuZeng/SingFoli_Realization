import SingFoli.FlatDivision
import SingFoli.SmoothGerm

/-!
# Flat scalar germs lie in every power of the augmentation ideal
-/

noncomputable section
namespace SingFoli.SmoothGerm

open Filter Syzygy.Origin SmoothModel
open scoped Topology ContDiff

def radius : R := mk q (Eventually.of_forall fun _ => q_smooth.contDiffAt)

theorem radius_mem : radius ∈ RingHom.ker ε := RingHom.mem_ker.mpr q_zero

theorem rep_radius : rep radius =ᶠ[𝓝 0] q := rep_mk q _

theorem flat_mem {f : Space → ℝ} (hf : SmoothNear f)
    (h0 : ∀ n : ℕ, iteratedFDeriv ℝ n f 0 = 0) (j : ℕ) :
    mk f hf ∈ (RingHom.ker ε)^j := by
  by_cases hj : j = 0
  · simp [hj]
  have hs := divide_flat_pow hf h0 j hj
  have he : mk f hf = radius ^ j * mk (fun y => f y / q y ^ j) hs := by
    apply SmoothGerm.ext
    filter_upwards [rep_mk f hf, rep_mul (radius ^ j) (mk _ hs), rep_pow radius j,
      rep_radius, rep_mk _ hs] with x hx hm hp hq hv
    rw [hx, hm, hp, hq, hv]
    by_cases hz : x = 0
    · subst x
      have hzero : ‖f 0‖ = 0 := by rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ), h0, norm_zero]
      simp [norm_eq_zero.mp hzero]
    · exact (mul_div_cancel₀ _ (pow_ne_zero j (q_ne hz))).symm
  rw [he]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow radius_mem j)

end SingFoli.SmoothGerm
