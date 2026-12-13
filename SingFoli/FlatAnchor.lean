import SingFoli.FlatPowers
import SingFoli.GermStalk

/-!
# Flat anchors and flat brackets

The action of a flat vector field on a smooth scalar germ is a sum of flat
coordinates times directional derivatives. The commutator formula for
arbitrary linear combinations then places the bracket in every power of
the augmentation ideal times the image module.
-/

noncomputable section
namespace SingFoli.SmoothGerm

open Filter Syzygy.Origin Accumulation GermFrame
open scoped Topology ContDiff Pointwise

private theorem flat_action {Z : Space → Space} (hs : SmoothNear Z) (hz : SmoothFlat Z)
    (f : R) (j : ℕ) : D Z hs f ∈ (RingHom.ker ε)^j := by
  let b := Module.finBasis ℝ Space
  let c := fun i => (b.coord i).toContinuousLinearMap
  have h (i) : SmoothNear (c i ∘ Z) :=
    Eventually.of_forall fun _ => ((c i).contDiff.comp hz.1).contDiffAt
  let u := fun i => mk (c i ∘ Z) (h i)
  have hu (i) : u i ∈ (RingHom.ker ε)^j := by
    refine flat_mem (h i) (fun n => ?_) j
    have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤)
    rw [(c i).iteratedFDeriv_comp_left hz.1.contDiffAt hn, hz.2 n]
    ext v
    exact map_zero (c i)
  have he : ∀ᶠ y in 𝓝 (0 : Space), Z y = ∑ i, rep (u i) y • b i := by
    filter_upwards [eventually_all.mpr (fun i => rep_mk (c i ∘ Z) (h i))] with y hy
    refine (b.sum_repr (Z y)).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg (fun a : ℝ => a • b i) (hy i).symm
  have hb : ∀ i, SmoothNear (fun _ => b i) :=
    fun _ => Eventually.of_forall fun _ => contDiffAt_const
  rw [D_linear u (fun i _ => b i) hb Z hs he f]
  exact Submodule.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ (hu i))

variable (B : System (Fin 8) Space)

private def genD (i : Fin 8) : Derivation ℝ R R :=
  D (B.X i) (Eventually.of_forall fun _ => (B.smoothX i).contDiffAt)

private theorem genD_mem (i : Fin 8) : genD B i ∈ LinearMap.range (imageMap B) := by
  refine ⟨Pi.single i 1, ?_⟩
  change (∑ k, (Pi.single i 1 : Fin 8 → R) k • genD B k) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

private theorem image_apply (u : Fin 8 → R) (f : R) :
    imageMap B u f = ∑ i, u i * genD B i f := by
  rw [imageMap_eq_D]
  exact D_linear u B.X (fun i => Eventually.of_forall fun _ => (B.smoothX i).contDiffAt)
    _ _ (Eventually.of_forall fun _ => rfl) f

/-- Every field in the image sends every smooth germ into every ideal power. -/
theorem anchor_mem (hX : ∀ i, SmoothFlat (B.X i))
    (X : LinearMap.range (imageMap B)) (f : R) (j : ℕ) :
    X.val f ∈ (RingHom.ker ε)^j := by
  obtain ⟨u, hu⟩ := X.property
  rw [← hu, image_apply]
  exact Submodule.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (flat_action _ (hX i) f j))

private theorem genD_bracket (hc : ∀ t, SmoothFlat (B.c t)) (i k : Fin 8) (j : ℕ) :
    ⁅genD B i, genD B k⁆ ∈ (RingHom.ker ε)^j • LinearMap.range (imageMap B) := by
  have hs (l) : SmoothNear (B.c (i,k,l)) :=
    Eventually.of_forall fun _ => (B.smoothC _).contDiffAt
  let u := fun l => mk (B.c (i,k,l)) (hs l)
  have he : ⁅genD B i, genD B k⁆ = imageMap B u := by
    apply Derivation.ext
    intro f
    rw [image_apply, genD, genD, D_lie]
    apply D_linear u B.X (fun m => Eventually.of_forall fun _ => (B.smoothX m).contDiffAt)
    filter_upwards [eventually_all.mpr (fun l => rep_mk _ (hs l))] with y hy
    rw [B.bracket]
    exact Finset.sum_congr rfl fun l _ => congrArg (fun a : ℝ => a • B.X l y) (hy l).symm
  rw [he]
  change (∑ l, u l • genD B l) ∈ _
  exact Submodule.sum_mem _ fun l _ =>
    Submodule.smul_mem_smul (flat_mem (hs l) (hc _).2 j) (genD_mem B l)

private theorem scaled_bracket (P Q : Derivation ℝ R R) (a b : R) :
    ⁅a • P, b • Q⁆ = (a * b) • ⁅P,Q⁆ + a • (P b • Q) - b • (Q a • P) := by
  apply Derivation.ext
  intro f
  simp only [Derivation.commutator_apply, Derivation.smul_apply, Derivation.add_apply,
    Derivation.sub_apply, Derivation.leibniz, smul_eq_mul]
  ring

/-- The commutator vanishes in every ordinary finite-order reduction. -/
theorem bracket_mem (hX : ∀ i, SmoothFlat (B.X i)) (hc : ∀ t, SmoothFlat (B.c t))
    (X Y : LinearMap.range (imageMap B)) (j : ℕ) :
    ⁅X.val,Y.val⁆ ∈ (RingHom.ker ε)^j • LinearMap.range (imageMap B) := by
  obtain ⟨u, hu⟩ := X.property
  obtain ⟨v, hv⟩ := Y.property
  rw [← hu, ← hv]
  change ⁅∑ i, u i • genD B i, ∑ k, v k • genD B k⁆ ∈ _
  rw [sum_lie_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ?_
  rw [scaled_bracket]
  exact sub_mem (add_mem (Submodule.smul_mem _ _ (genD_bracket B hc i k j))
    (Submodule.smul_mem _ _ (Submodule.smul_mem_smul
      (flat_action _ (hX i) (v k) j) (genD_mem B k))))
    (Submodule.smul_mem _ _ (Submodule.smul_mem_smul
      (flat_action _ (hX k) (u i) j) (genD_mem B i)))

end SingFoli.SmoothGerm
