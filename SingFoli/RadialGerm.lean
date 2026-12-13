import SingFoli.SmoothGerm

/-!
# Directional derivatives of smooth germs

Constant vector fields give commuting endomorphisms of the real vector
space of smooth germs. Applying a power of such an endomorphism and then
evaluating at zero recovers the corresponding diagonal Taylor derivative.
-/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace SingFoli.SmoothGerm

open SingFoli.Syzygy.Origin

private def constD (u : Space) : Derivation ℝ R R :=
  D (fun _ => u) (Eventually.of_forall fun _ => contDiffAt_const)

private theorem rep_constD (u : Space) (f : R) :
    rep (constD u f) =ᶠ[𝓝 0] fun x => fderiv ℝ (rep f) x u :=
  rep_D _ _ f

/-- Differentiation on germs is real-linear in the constant direction. -/
def dir : Space →ₗ[ℝ] Module.End ℝ R where
  toFun u := (constD u).toLinearMap
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro f
    change constD (u + v) f = constD u f + constD v f
    apply ext
    filter_upwards [rep_constD (u + v) f, rep_add (constD u f) (constD v f),
      rep_constD u f, rep_constD v f] with x h ha hu hv
    rw [h, ha, hu, hv, map_add]
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro f
    change constD (c • u) f = c • constD u f
    apply ext
    filter_upwards [rep_constD (c • u) f, rep_smul c (constD u f),
      rep_constD u f] with x h hs hu
    rw [h, hs, hu, map_smul]

theorem rep_dir (u : Space) (f : R) :
    rep (dir u f) =ᶠ[𝓝 0] fun x => fderiv ℝ (rep f) x u :=
  rep_constD u f

/-- Commutativity follows from the vanishing bracket of constant fields. -/
theorem dir_commute (u v : Space) : Commute (dir u) (dir v) := by
  apply LinearMap.ext
  intro f
  apply sub_eq_zero.mp
  change ⁅constD u, constD v⁆ f = 0
  unfold constD
  rw [D_lie]
  apply ext
  refine (rep_D _ _ f).trans ?_
  filter_upwards [rep_zero] with x h
  simp [h, VectorField.lieBracket, fderiv_const]

/-- The equality of representatives holds on a neighborhood for each order. -/
theorem rep_dir_pow (f : R) (n : ℕ) (u : Space) :
    rep (((dir u) ^ n) f) =ᶠ[𝓝 0] fun x => iteratedFDeriv ℝ n (rep f) x (fun _ => u) := by
  induction n with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    filter_upwards [rep_dir u (((dir u) ^ n) f), ih.fderiv (𝕜 := ℝ), rep_smooth f]
      with x h hd hx
    have hn : (1 : WithTop ℕ∞) + n ≤ ∞ :=
      WithTop.coe_le_coe.mpr (le_top : (1 + (n : ℕ∞)) ≤ ⊤)
    have hdiff := (hx.iteratedFDeriv_right hn).differentiableAt le_rfl
    rw [h, hd, fderiv_continuousMultilinear_apply_const_apply hdiff,
      iteratedFDeriv_succ_apply_left]
    rfl

theorem dir_pow (f : R) (n : ℕ) (u : Space) :
    ε (((dir u) ^ n) f) = iteratedFDeriv ℝ n (rep f) 0 (fun _ => u) := by
  rw [ε_apply]
  exact (rep_dir_pow f n u).eq_of_nhds

end SingFoli.SmoothGerm
