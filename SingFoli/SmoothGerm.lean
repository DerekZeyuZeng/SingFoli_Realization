import SingFoli.Syzygy
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Germ
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.Abel

/-!
# The real ring of smooth germs in the eleven-dimensional chart

A germ is represented by a function that is smooth throughout some neighborhood
of zero. Representatives elsewhere are arbitrary. All comparison rules use
eventual equality at the origin.
-/

noncomputable section
open Filter
open scoped Topology ContDiff

namespace SingFoli.SmoothGerm

open SingFoli.Syzygy.Origin

/-- Smoothness throughout a neighborhood. -/
abbrev SmoothNear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Space → F) :=
  ∀ᶠ y in 𝓝 (0 : Space), ContDiffAt ℝ ∞ f y

/-- The subring of germs admitting a smooth representative near the origin. -/
def smoothRing : Subring (Germ (𝓝 (0 : Space)) ℝ) where
  carrier := {u | ∃ f : Space → ℝ, SmoothNear f ∧ Germ.ofFun f = u}
  zero_mem' := ⟨fun _ => 0, Eventually.of_forall (fun _ => contDiffAt_const), rfl⟩
  one_mem' := ⟨fun _ => 1, Eventually.of_forall (fun _ => contDiffAt_const), rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨fun x => f x + g x, ?_, rfl⟩
    filter_upwards [hf, hg] with y hy hz using hy.add hz
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨fun x => -f x, ?_, rfl⟩
    filter_upwards [hf] with y hy using hy.neg
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨fun x => f x * g x, ?_, rfl⟩
    filter_upwards [hf, hg] with y hy hz using hy.mul hz

abbrev R : Type := ↥smoothRing

def mk (f : Space → ℝ) (hf : SmoothNear f) : R := ⟨Germ.ofFun f, ⟨f, hf, rfl⟩⟩

private def constants : ℝ →+* R where
  toFun c := mk (fun _ => c) (Eventually.of_forall fun _ => contDiffAt_const)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance : Algebra ℝ R := constants.toAlgebra

/-- The augmentation given by evaluation at the origin. -/
def ε : R →ₐ[ℝ] ℝ where
  toRingHom := Germ.valueRingHom.comp smoothRing.subtype
  commutes' _ := rfl

@[simp] theorem ε_mk (f : Space → ℝ) (hf : SmoothNear f) : ε (mk f hf) = f 0 := rfl

private theorem exists_rep (f : R) :
    ∃ g : Space → ℝ, SmoothNear g ∧ Germ.ofFun g = f.val := f.property

def rep (f : R) : Space → ℝ := (exists_rep f).choose

theorem rep_smooth (f : R) : SmoothNear (rep f) := (exists_rep f).choose_spec.1

private theorem of_rep (f : R) : Germ.ofFun (rep f) = f.val := (exists_rep f).choose_spec.2

@[simp] theorem mk_rep (f : R) : mk (rep f) (rep_smooth f) = f := Subtype.ext (of_rep f)

theorem rep_mk (f : Space → ℝ) (hf : SmoothNear f) : rep (mk f hf) =ᶠ[𝓝 0] f :=
  Germ.coe_eq.mp (of_rep (mk f hf))

theorem ε_apply (f : R) : ε f = rep f 0 := by
  exact (congrArg ε (mk_rep f)).symm

theorem ext {f g : R} (h : rep f =ᶠ[𝓝 0] rep g) : f = g := by
  apply Subtype.ext
  rw [← of_rep f, ← of_rep g]
  exact h.germ_eq

theorem mk_eq {f g : Space → ℝ} {hf : SmoothNear f} {hg : SmoothNear g} :
    mk f hf = mk g hg ↔ f =ᶠ[𝓝 0] g :=
  ⟨fun e => Germ.coe_eq.mp (congrArg Subtype.val e), fun h => Subtype.ext h.germ_eq⟩

theorem rep_zero : rep 0 =ᶠ[𝓝 0] fun _ => 0 := Germ.coe_eq.mp (of_rep 0)

theorem rep_one : rep 1 =ᶠ[𝓝 0] fun _ => 1 := Germ.coe_eq.mp (of_rep 1)

theorem rep_const (c : ℝ) : rep (algebraMap ℝ R c) =ᶠ[𝓝 0] fun _ => c :=
  Germ.coe_eq.mp (of_rep (algebraMap ℝ R c))

theorem rep_add (f g : R) : rep (f + g) =ᶠ[𝓝 0] fun x => rep f x + rep g x := by
  apply Germ.coe_eq.mp
  change Germ.ofFun (rep (f + g)) = (Germ.ofFun (rep f) + Germ.ofFun (rep g) :
    Germ (𝓝 (0 : Space)) ℝ)
  rw [of_rep, of_rep, of_rep]
  rfl

theorem rep_mul (f g : R) : rep (f * g) =ᶠ[𝓝 0] fun x => rep f x * rep g x := by
  apply Germ.coe_eq.mp
  change Germ.ofFun (rep (f * g)) = (Germ.ofFun (rep f) * Germ.ofFun (rep g) :
    Germ (𝓝 (0 : Space)) ℝ)
  rw [of_rep, of_rep, of_rep]
  rfl

theorem rep_neg (f : R) : rep (-f) =ᶠ[𝓝 0] fun x => -rep f x := by
  apply Germ.coe_eq.mp
  change Germ.ofFun (rep (-f)) = -(Germ.ofFun (rep f) : Germ (𝓝 (0 : Space)) ℝ)
  rw [of_rep, of_rep]
  rfl

theorem rep_sub (f g : R) : rep (f - g) =ᶠ[𝓝 0] fun x => rep f x - rep g x := by
  rw [sub_eq_add_neg]
  filter_upwards [rep_add f (-g), rep_neg g] with y ha hn
  rw [ha, hn, sub_eq_add_neg]

theorem rep_smul (c : ℝ) (f : R) : rep (c • f) =ᶠ[𝓝 0] fun x => c • rep f x := by
  rw [Algebra.smul_def]
  filter_upwards [rep_mul (algebraMap ℝ R c) f, rep_const c] with y hm hc
  rw [hm, hc, smul_eq_mul]

theorem rep_pow (f : R) (n : ℕ) : rep (f ^ n) =ᶠ[𝓝 0] fun x => rep f x ^ n := by
  induction n with
  | zero => simpa using rep_one
  | succ n ih =>
    rw [pow_succ]
    filter_upwards [rep_mul (f^n) f, ih] with y hm he
    rw [hm, he, pow_succ]

theorem rep_sum {I : Type*} [Fintype I] (f : I → R) :
    rep (∑ i, f i) =ᶠ[𝓝 0] fun x => ∑ i, rep (f i) x := by
  classical
  suffices ∀ s : Finset I, rep (∑ i ∈ s, f i) =ᶠ[𝓝 0] fun x => ∑ i ∈ s, rep (f i) x from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using rep_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [rep_add (f i) (∑ j ∈ s, f j), ih] with y ha he
    rw [ha, he, Finset.sum_insert hi]

/-- The differential of a smooth germ applied to a smooth vector field is smooth. -/
theorem act_smooth (X : Space → Space) (hX : SmoothNear X)
    (f : Space → ℝ) (hf : SmoothNear f) :
    SmoothNear (fun y => fderiv ℝ f y (X y)) := by
  filter_upwards [hX, hf] with x hx h
  exact (h.fderiv_right le_rfl).clm_apply hx

private def act (X : Space → Space) (hX : SmoothNear X) (f : R) : R :=
  mk _ (act_smooth X hX (rep f) (rep_smooth f))

private theorem rep_act (X : Space → Space) (hX : SmoothNear X) (f : R) :
    rep (act X hX f) =ᶠ[𝓝 0] fun y => fderiv ℝ (rep f) y (X y) :=
  rep_mk _ _

private theorem diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space → F} {x : Space} (hf : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ f x :=
  hf.differentiableAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))

private def actLinear (X : Space → Space) (hX : SmoothNear X) : R →ₗ[ℝ] R where
  toFun := act X hX
  map_add' := by
    intro f g
    apply ext
    filter_upwards [rep_act X hX (f + g), rep_add (act X hX f) (act X hX g),
      rep_act X hX f, rep_act X hX g, (rep_add f g).fderiv (𝕜 := ℝ),
      rep_smooth f, rep_smooth g] with x lhs rhs hf hg hd hy hz
    rw [lhs, rhs, hf, hg, hd, fderiv_add (diff hy) (diff hz)]
    rfl
  map_smul' := by
    intro c f
    apply ext
    filter_upwards [rep_act X hX (c • f), rep_smul c (act X hX f), rep_act X hX f,
      (rep_smul c f).fderiv (𝕜 := ℝ), rep_smooth f] with x lhs rhs hf hd hy
    change rep (act X hX (c • f)) x = rep (c • act X hX f) x
    rw [lhs, rhs, hf, hd, fderiv_const_smul (diff hy)]
    rfl

/-- Acting on the smooth germ ring by a vector field defined near the origin. -/
def D (X : Space → Space) (hX : SmoothNear X) : Derivation ℝ R R :=
  Derivation.mk' (actLinear X hX) (by
    intro f g
    change act X hX (f * g) = f * act X hX g + g * act X hX f
    apply ext
    filter_upwards [rep_act X hX (f * g), rep_add (f * act X hX g) (g * act X hX f),
      rep_mul f (act X hX g), rep_mul g (act X hX f), rep_act X hX f, rep_act X hX g,
      (rep_mul f g).fderiv (𝕜 := ℝ), rep_smooth f, rep_smooth g]
      with x lhs rhs hf hg hf' hg' hd hy hz
    rw [lhs, rhs, hf, hg, hf', hg', hd, fderiv_mul (diff hy) (diff hz)]
    rfl)

theorem rep_D (X : Space → Space) (hX : SmoothNear X) (f : R) :
    rep (D X hX f) =ᶠ[𝓝 0] fun y => fderiv ℝ (rep f) y (X y) :=
  rep_act X hX f

theorem D_mk (X : Space → Space) (hX : SmoothNear X) (f : Space → ℝ) (hf : SmoothNear f) :
    D X hX (mk f hf) = mk (fun y => fderiv ℝ f y (X y)) (act_smooth X hX f hf) := by
  apply ext
  filter_upwards [rep_D X hX (mk f hf), (rep_mk f hf).fderiv (𝕜 := ℝ),
    rep_mk _ (act_smooth X hX f hf)] with x h h' he
  rw [h, h', he]

theorem lie_smooth (X Y : Space → Space) (hX : SmoothNear X) (hY : SmoothNear Y) :
    SmoothNear (VectorField.lieBracket ℝ X Y) := by
  filter_upwards [hX, hY] with x hx hy
  exact hx.lieBracket_vectorField hy le_rfl

/-- The two Hessian contributions cancel by symmetry at every point where the
fields and the representative of the germ are smooth. -/
theorem D_lie (X Y : Space → Space) (hX : SmoothNear X) (hY : SmoothNear Y) :
    ⁅D X hX, D Y hY⁆ = D (VectorField.lieBracket ℝ X Y) (lie_smooth X Y hX hY) := by
  apply Derivation.ext
  intro f
  rw [Derivation.commutator_apply]
  apply ext
  filter_upwards [rep_sub (D X hX (D Y hY f)) (D Y hY (D X hX f)),
    rep_D X hX (D Y hY f), rep_D Y hY (D X hX f),
    rep_D _ (lie_smooth X Y hX hY) f, (rep_D X hX f).fderiv (𝕜 := ℝ),
    (rep_D Y hY f).fderiv (𝕜 := ℝ), rep_smooth f, hX, hY]
    with x hs hl hr hb hdx hdy hf hx hy
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (rep f)) x := hf.fderiv_right le_rfl
  have hsymm := hf.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  rw [hs, hl, hr, hb, hdx, hdy, fderiv_clm_apply (diff hd) (diff hy),
    fderiv_clm_apply (diff hd) (diff hx)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, VectorField.lieBracket, map_sub]
  rw [hsymm (X x) (Y x)]
  abel

end SingFoli.SmoothGerm
