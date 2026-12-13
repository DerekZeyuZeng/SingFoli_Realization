import SingFoli.SphereSpan
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Involutivity of the intrinsic module of germs

The argument works in a chart centered at the point in question, including
the pole of the fixed stereographic chart. A finite linear combination in
the chart satisfies the Leibniz formula for the Lie bracket. Pullback
naturality transports the result back to the intrinsic tangent bundle.
-/

noncomputable section
open Filter VectorField
open scoped Manifold ContDiff Topology

namespace SingFoli.SphereModel

open SingFoli.Accumulation
variable {m : ℕ}

private theorem one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)

section Euclidean
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Fin m → E → E} {a : E} {U V : E → E}

/-- A section in a smooth germ span is smooth on a neighborhood. -/
private theorem smooth_member (hx : ∀ᶠ x in 𝓝 a, ∀ i, ContDiffAt ℝ ∞ (X i) x)
    (hu : U ∈ germSpan X a) : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ U x := by
  obtain ⟨g, hg, he⟩ := hu
  have he' : U =ᶠ[𝓝 a] (fun x => ∑ i, g i x • X i x) := he
  filter_upwards [hx, hg, he'.eventuallyEq_nhds] with x hX hG h
  exact (ContDiffAt.sum (f := fun i y => g i y • X i y)
    (fun i _ => (hG i).smul (hX i))).congr_of_eventuallyEq h

/-- Differentiate each summand, including its scalar coefficient. -/
private theorem leibniz_sum (X : Fin m → E → E) (g : Fin m → E → ℝ)
    (U : E → E) (x : E) (hx : ∀ i, ContDiffAt ℝ ∞ (X i) x)
    (hg : ∀ i, ContDiffAt ℝ ∞ (g i) x) :
    lieBracket ℝ U (fun y => ∑ i, g i y • X i y) x =
      ∑ i, (g i x • lieBracket ℝ U (X i) x + fderiv ℝ (g i) x (U x) • X i x) := by
  have dg (i) := (hg i).differentiableAt one_le_infty
  have dx (i) := (hx i).differentiableAt one_le_infty
  rw [lieBracket, fderiv_sum (A := fun i y => g i y • X i y)
    (fun i _ => (dg i).smul (dx i)), ContinuousLinearMap.sum_apply, map_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_smul (dg i) (dx i), ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, map_smul, lieBracket, smul_sub]
  abel

/-- The normalizer of a smooth germ span can be tested on generators. -/
private theorem normalizes (hx : ∀ᶠ x in 𝓝 a, ∀ i, ContDiffAt ℝ ∞ (X i) x)
    (hu : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ U x)
    (hb : ∀ i, lieBracket ℝ U (X i) ∈ germSpan X a)
    (hv : V ∈ germSpan X a) : lieBracket ℝ U V ∈ germSpan X a := by
  obtain ⟨g, hg, he⟩ := hv
  unfold germSpan at hb
  simp only [Set.mem_setOf_eq] at hb
  choose c hc hbr using hb
  refine ⟨fun j x => (∑ i, g i x * c i j x) + fderiv ℝ (g j) x (U x), ?_, ?_⟩
  · filter_upwards [hu, hg, eventually_all.mpr hc] with x hU hG hC
    intro j
    exact (ContDiffAt.sum (f := fun i y => g i y * c i j y)
      (fun i _ => (hG i).mul (hC i j))).add (((hG j).fderiv_right le_rfl).clm_apply hU)
  · have he' : V =ᶠ[𝓝 a] (fun x => ∑ i, g i x • X i x) := he
    filter_upwards [hx, hg, he'.eventuallyEq_nhds, eventually_all.mpr hbr] with x hX hG h hB
    rw [Filter.EventuallyEq.lieBracket_vectorField_eq (EventuallyEq.refl _ U) h,
      leibniz_sum X g U x hX hG]
    simp only [hB, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]

private theorem swap_membership (h : lieBracket ℝ U V ∈ germSpan X a) :
    lieBracket ℝ V U ∈ germSpan X a := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨fun i x => -g i x, ?_, ?_⟩
  · filter_upwards [hg] with x hx
    exact fun i => (hx i).neg
  · filter_upwards [he] with x hx
    rw [lieBracket_swap, hx]
    simp only [neg_smul, Finset.sum_neg_distrib]

/-- Local involutivity in a real normed space. -/
theorem germSpan_bracket (hx : ∀ᶠ x in 𝓝 a, ∀ i, ContDiffAt ℝ ∞ (X i) x)
    (hb : ∀ i j, lieBracket ℝ (X i) (X j) ∈ germSpan X a)
    (hu : U ∈ germSpan X a) (hv : V ∈ germSpan X a) :
    lieBracket ℝ U V ∈ germSpan X a :=
  normalizes hx (smooth_member hx hu)
    (fun i => swap_membership (normalizes hx (hx.mono fun _ h => h i) (hb i) hu)) hv

end Euclidean

private abbrev Model := EuclideanSpace ℝ (Fin 11)
private abbrev localChart (p : S) : PartialHomeomorph S Model := chartAt Model p

private theorem need_two_local : minSmoothness ℝ 2 ≤ ∞ := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)

private theorem model_bracket (U V : Model → Model) :
    mlieBracket I U V = lieBracket ℝ U V := by
  change mlieBracketWithin 𝓘(ℝ, Model) U V Set.univ = _
  rw [mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin_univ]

private theorem in_chart (p : S) : p ∈ (localChart p).source := mem_chart_source Model p

private theorem chart_at (p : S) {x : S} (hx : x ∈ (localChart p).source) :
    ContMDiffAt I I ∞ (localChart p) x := by
  have h : ContMDiffOn I I ∞ (localChart p) (localChart p).source := contMDiffOn_chart
  exact h.contMDiffAt ((localChart p).open_source.mem_nhds hx)

private theorem inverse_at (p : S) {y : Model} (hy : y ∈ (localChart p).target) :
    ContMDiffAt I I ∞ (localChart p).symm y := by
  have h : ContMDiffOn I I ∞ (localChart p).symm (localChart p).target := contMDiffOn_chart_symm
  exact h.contMDiffAt ((localChart p).open_target.mem_nhds hy)

private theorem inv_at (p : S) {y : Model} (hy : y ∈ (localChart p).target) :
    (mfderiv I I (localChart p).symm y).IsInvertible := by
  have h : (localChart p).MDifferentiable I I := mdifferentiable_chart p
  exact ⟨h.symm.mfderiv hy, rfl⟩

private abbrev localField (p : S) (V : ∀ x : S, TangentSpace I x) : Model → Model :=
  mpullback I I (localChart p).symm V

private theorem recover (p : S) (V : ∀ x : S, TangentSpace I x) {x : S}
    (hx : x ∈ (localChart p).source) :
    mpullback I I (localChart p) (localField p V) x = V x := by
  have h : (localChart p).MDifferentiable I I := mdifferentiable_chart p
  have hi := inv_at p ((localChart p).map_source hx)
  rw [mpullback_apply, localField, mpullback_apply, ← hi.inverse_comp_apply_of_left,
    h.symm_comp_deriv hx, ContinuousLinearMap.inverse_id]
  rw [(localChart p).left_inv hx]
  rfl

private theorem coordinate_span {Y : Fin m → ∀ x : S, TangentSpace I x}
    (p : S) {V : ∀ x : S, TangentSpace I x} (h : V ∈ MGermSpan Y p) :
    localField p V ∈ germSpan (fun i => localField p (Y i)) (localChart p p) := by
  obtain ⟨g, hg, he⟩ := h
  have ht := (localChart p).map_source (in_chart p)
  have hs := (localChart p).open_target.eventually_mem ht
  have tend : Tendsto (localChart p).symm (𝓝 (localChart p p)) (𝓝 p) := by
    simpa only [(localChart p).left_inv (in_chart p)] using (inverse_at p ht).continuousAt.tendsto
  refine ⟨fun i => g i ∘ (localChart p).symm, ?_, ?_⟩
  · filter_upwards [hs, tend.eventually hg] with y hy hG
    exact fun i => ((hG i).comp y (inverse_at p hy)).contDiffAt
  · filter_upwards [tend.eventually he] with y hV
    rw [localField, mpullback_apply, hV, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl

private theorem coordinate_smooth (p : S) (Y : Fin m → ∀ x : S, TangentSpace I x)
    (hy : ∀ i, ContMDiff I I.tangent ∞ (fun x : S => (Y i x : TangentBundle I S))) :
    ∀ᶠ y in 𝓝 (localChart p p), ∀ i, ContDiffAt ℝ ∞ (localField p (Y i)) y := by
  filter_upwards [(localChart p).open_target.eventually_mem
    ((localChart p).map_source (in_chart p))] with y ht
  intro i
  apply (contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ)
    (V := localField p (Y i)) (x := y)).mp
  exact ContMDiffAt.mpullback_vectorField_preimage (V := Y i)
    (hy i _) (inverse_at p ht) (inv_at p ht) le_rfl

private theorem coordinate_bracket (p : S) (Y : Fin m → ∀ x : S, TangentSpace I x)
    (hy : ∀ i, ContMDiff I I.tangent ∞ (fun x : S => (Y i x : TangentBundle I S)))
    (hb : ∀ i j, mlieBracket I (Y i) (Y j) ∈ MGermSpan Y p) (i j : Fin m) :
    lieBracket ℝ (localField p (Y i)) (localField p (Y j)) ∈
      germSpan (fun k => localField p (Y k)) (localChart p p) := by
  obtain ⟨g,hg,he⟩ := coordinate_span p (hb i j)
  refine ⟨g,hg,?_⟩
  filter_upwards [he, (localChart p).open_target.eventually_mem
    ((localChart p).map_source (in_chart p))] with y h ht
  haveI : IsManifold I (minSmoothness ℝ 2) S := IsManifold.of_le (n := ω) le_top
  rw [← h, ← model_bracket]
  exact (mpullback_mlieBracket (I := I) (I' := I) (f := (localChart p).symm)
    (V := Y i) (W := Y j) (x₀ := y) ((hy i _).mdifferentiableAt one_le_infty)
    ((hy j _).mdifferentiableAt one_le_infty) (inverse_at p ht) need_two_local).symm

/-- A finite smooth frame whose brackets lie in the germ span at p generates
an involutive module of germs there. The coefficients need only be local. -/
theorem span_bracket_of_mem (Y : Fin m → ∀ x : S, TangentSpace I x) (p : S)
    (hy : ∀ i, ContMDiff I I.tangent ∞ (fun x : S => (Y i x : TangentBundle I S)))
    (hb : ∀ i j, mlieBracket I (Y i) (Y j) ∈ MGermSpan Y p)
    (V W : ∀ x : S, TangentSpace I x) (hv : V ∈ MGermSpan Y p)
    (hw : W ∈ MGermSpan Y p) : mlieBracket I V W ∈ MGermSpan Y p := by
  have hx := coordinate_smooth p Y hy
  have hV := coordinate_span p hv
  have hW := coordinate_span p hw
  obtain ⟨g, hg, he⟩ := germSpan_bracket hx (coordinate_bracket p Y hy hb) hV hW
  have hp := (localChart p).open_source.eventually_mem (in_chart p)
  have ht := (chart_at p (in_chart p)).continuousAt.tendsto
  have recover_near (Z : ∀ x : S, TangentSpace I x) :
      Z =ᶠ[𝓝 p] mpullback I I (localChart p) (localField p Z) :=
    hp.mono fun _ h => (recover p Z h).symm
  refine ⟨fun i => g i ∘ localChart p, ?_, ?_⟩
  · filter_upwards [hp, ht.eventually hg] with x h hG
    exact fun i => (hG i).contMDiffAt.comp x (chart_at p h)
  · filter_upwards [hp, ht.eventually he, ht.eventually (smooth_member hx hV),
      ht.eventually (smooth_member hx hW), (recover_near V).eventuallyEq_nhds,
      (recover_near W).eventuallyEq_nhds] with x h he' sv sw eqv eqw
    haveI : IsManifold I (minSmoothness ℝ 2) S := IsManifold.of_le (n := ω) le_top
    have h1 := ((contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ)
      (V := localField p V) (x := localChart p x)).mpr sv).mdifferentiableAt one_le_infty
    have h2 := ((contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ)
      (V := localField p W) (x := localChart p x)).mpr sw).mdifferentiableAt one_le_infty
    have hbr : mlieBracket I V W x = mlieBracket I
        (mpullback I I (localChart p) (localField p V))
        (mpullback I I (localChart p) (localField p W)) x :=
      Filter.EventuallyEq.mlieBracket_vectorField_eq (I := I) eqv eqw
    rw [hbr, ← mpullback_mlieBracket (I := I) (I' := I) (f := localChart p)
      (V := localField p V) (W := localField p W) (x₀ := x)
      h1 h2 (chart_at p h) need_two_local, model_bracket, mpullback_apply]
    let L : Model →ₗ[ℝ] TangentSpace I x := (mfderiv I I (localChart p) x).inverse.toLinearMap
    change L (lieBracket ℝ (localField p V) (localField p W) (localChart p x)) = _
    rw [he', map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    exact congrArg (fun v : TangentSpace I x => g i (localChart p x) • v) (recover p (Y i) h)

/-- Involutivity of the intrinsic span of the smooth generators on the sphere,
at every point, for any smooth choice of structure functions. -/
theorem span_bracket (Y : Fin m → ∀ x : S, TangentSpace I x)
    (c : Fin m × Fin m × Fin m → S → ℝ)
    (hy : ∀ i, ContMDiff I I.tangent ∞ (fun x : S => (Y i x : TangentBundle I S)))
    (hc : ∀ t, ContMDiff I 𝓘(ℝ, ℝ) ∞ (c t))
    (hb : ∀ i j x, mlieBracket I (Y i) (Y j) x = ∑ k, c (i,j,k) x • Y k x)
    (p : S) (V W : ∀ x : S, TangentSpace I x)
    (hv : V ∈ MGermSpan Y p) (hw : W ∈ MGermSpan Y p) : mlieBracket I V W ∈ MGermSpan Y p :=
  span_bracket_of_mem Y p hy
    (fun i j => ⟨fun k => c (i,j,k), Eventually.of_forall (fun x k => hc (i,j,k) x),
      Eventually.of_forall (hb i j)⟩) V W hv hw

end SingFoli.SphereModel
