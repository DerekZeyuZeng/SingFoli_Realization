import SingFoli.FlatQuotient
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smooth division of flat relation coefficients

A derivative of f / q^j is the difference of a quotient with numerator
a directional derivative of f and a smooth multiple of f / q^(2j).
Induction on the required differentiability order works simultaneously
for all positive powers. The finite dimensionality of the source lets us
test differentiability of the derivative by evaluation on fixed vectors.
-/

noncomputable section
namespace SingFoli.SmoothModel

open Filter Syzygy.Origin
open scoped ContDiff Topology

variable {U : Set Space} {f : Space → ℝ}

private theorem derivative_flat (ho : IsOpen U) (hu : (0 : Space) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hz : ∀ n : ℕ, iteratedFDeriv ℝ n f 0 = 0)
    (v : Space) (n : ℕ) :
    iteratedFDeriv ℝ n (fun x => fderiv ℝ f x v) 0 = 0 := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen ho le_rfl
  have hfd : iteratedFDeriv ℝ n (fderiv ℝ f) 0 = 0 := by
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_fderiv, hz, norm_zero]
  have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤)
  ext m
  rw [← iteratedFDerivWithin_of_isOpen n ho hu,
      iteratedFDerivWithin_clm_apply_const_apply ho.uniqueDiffOn hd hn hu,
      iteratedFDerivWithin_of_isOpen n ho hu, hfd]
  rfl

private theorem quotient_formula (x : Space) (v : Space) (g : Space → ℝ) (hx : g x ≠ 0)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f y / g y) x v =
      fderiv ℝ f x v / g x - (f x / (g x * g x)) * fderiv ℝ g x v := by
  have he : (fun y => f y / g y * g y) =ᶠ[𝓝 x] f := by
    filter_upwards [hg.continuousAt.eventually_ne hx] with y hy
    exact div_mul_cancel₀ _ hy
  have hh := congrArg (fun L : Space →L[ℝ] ℝ => L v) (he.fderiv_eq (𝕜 := ℝ))
  have hh' : DifferentiableAt ℝ (fun y => f y / g y) x := by
    simp only [div_eq_mul_inv]
    exact hf.mul (hg.inv hx)
  change fderiv ℝ (fun y => f y / g y * g y) x v = fderiv ℝ f x v at hh
  rw [fderiv_mul hh' hg, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at hh
  rw [← hh]
  field_simp
  ring

private theorem quotient_order (ho : IsOpen U) (hu : (0 : Space) ∈ U) (n : ℕ)
    (hf : ContDiffOn ℝ ∞ f U) (hz : ∀ k : ℕ, iteratedFDeriv ℝ k f 0 = 0)
    (j : ℕ) (hj : j ≠ 0) :
    ContDiffOn ℝ n (fun x => f x / q x ^ j) U := by
  induction n generalizing f j
  all_goals
    have hn : ∀ᶠ x in 𝓝 (0 : Space), ContDiffAt ℝ ∞ f x := by
      filter_upwards [ho.mem_nhds hu] with x hx
      exact hf.contDiffAt (ho.mem_nhds hx)
    have hq : ContDiff ℝ ∞ (fun x => q x ^ j) := q_smooth.pow j
    have hdf : DifferentiableOn ℝ f U := hf.differentiableOn
      (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
    have hdq : Differentiable ℝ (fun x => q x ^ j) := hq.differentiable
      (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
    have hd : DifferentiableOn ℝ (fun x => f x / q x ^ j) U := by
      intro x hx
      by_cases h : x = 0
      · subst x
        exact (quotient_deriv_zero hn hz j).differentiableAt.differentiableWithinAt
      · exact ((hf.contDiffAt (ho.mem_nhds hx)).div (hq.contDiffAt (x := x))
          (pow_ne_zero _ (q_ne h))).differentiableAt
          (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)) |>.differentiableWithinAt
  · exact contDiffOn_zero.mpr hd.continuousOn
  · rename_i n ih
    rw [Nat.cast_succ]
    apply contDiffOn_succ_of_fderiv_apply hd (by simp)
    intro v
    have hdf' : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen ho le_rfl
    have ha := ih (f := fun x => fderiv ℝ f x v) (hdf'.clm_apply contDiffOn_const)
      (derivative_flat ho hu hf hz v) j hj
    have hb := ih hf hz (j+j) (by omega)
    have hc : ContDiffOn ℝ n (fun x => fderiv ℝ (fun y => q y ^ j) x v) U :=
      ((hq.fderiv_right (m := ∞) le_rfl).contDiffOn.clm_apply contDiffOn_const).of_le
        (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤))
    apply (ha.sub (hb.mul hc)).congr
    intro x hx
    rw [fderivWithin_of_isOpen ho hx]
    by_cases he : x = 0
    · subst x
      simp [q_zero, zero_pow hj, zero_pow (show j+j ≠ 0 by omega),
        (quotient_deriv_zero hn hz j).fderiv]
    · rw [pow_add]
      exact quotient_formula x v (fun y => q y ^ j) (pow_ne_zero _ (q_ne he))
        ((hdf x hx).differentiableAt (ho.mem_nhds hx)) (hdq x)

/-- Division by a positive power of the quadratic form, with the value zero at zero. -/
theorem divide_flat_pow (hf : ∀ᶠ x in 𝓝 (0 : Space), ContDiffAt ℝ ∞ f x)
    (hz : ∀ n : ℕ, iteratedFDeriv ℝ n f 0 = 0) (j : ℕ) (hj : j ≠ 0) :
    ∀ᶠ x in 𝓝 (0 : Space), ContDiffAt ℝ ∞ (fun y => f y / q y ^ j) x := by
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hf
  have hf' : ContDiffOn ℝ ∞ f U := fun x hx => (show ContDiffAt ℝ ∞ f x from hU hx).contDiffWithinAt
  have hd : ContDiffOn ℝ ∞ (fun x => f x / q x ^ j) U := by
    apply contDiffOn_infty.mpr
    intro n
    exact quotient_order ho hu n hf' hz j hj
  filter_upwards [ho.mem_nhds hu] with x hx
  exact hd.contDiffAt (ho.mem_nhds hx)

theorem divide_flat (hf : ∀ᶠ x in 𝓝 (0 : Space), ContDiffAt ℝ ∞ f x)
    (hz : ∀ n : ℕ, iteratedFDeriv ℝ n f 0 = 0) :
    ∀ᶠ x in 𝓝 (0 : Space), ContDiffAt ℝ ∞ (fun y => f y / q y) x := by
  simpa only [pow_one] using divide_flat_pow hf hz 1 one_ne_zero

end SingFoli.SmoothModel
