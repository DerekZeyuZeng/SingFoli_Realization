import SingFoli.GermCoord
import SingFoli.GermFrame

/-!
# The stalk at the accumulation point

The germ anchor of a smooth generating family is independent of the choice
of structure functions. An annihilator that is nonzero as a germ produces a
nonzero relation, even if every derivative of the annihilator vanishes at zero.
-/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace SingFoli.SmoothGerm

open SingFoli.Accumulation SingFoli.Syzygy.Origin SingFoli.GermFrame

variable (B : System (Fin 8) Space)

/-- The image of this map is the stalk of the generated module in derivations. -/
def imageMap : (Fin 8 → R) →ₗ[R] Derivation ℝ R R where
  toFun u := ∑ i, u i • D (B.X i) (Eventually.of_forall fun _ => (B.smoothX i).contDiffAt)
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r u := by simp only [Pi.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply]

theorem imageMap_eq_D (u : Fin 8 → R) :
    imageMap B u = D (fun y => ∑ i, rep (u i) y • B.X i y)
      (combination_smooth u B.X (fun i => Eventually.of_forall fun _ => (B.smoothX i).contDiffAt)) := by
  have hs : ∀ i, SmoothNear (B.X i) :=
    fun i => Eventually.of_forall fun _ => (B.smoothX i).contDiffAt
  apply Derivation.ext
  intro f
  let ev : Derivation ℝ R R →+ R := {
    toFun := fun d => d f
    map_add' := fun _ _ => rfl
    map_zero' := rfl }
  change ev (∑ i, u i • D (B.X i) (hs i)) = _
  rw [map_sum]
  exact (D_linear u B.X hs _ _ (Eventually.of_forall fun _ => rfl) f).symm

/-- Germ relations are precisely the coefficient vectors in the kernel. -/
theorem imageMap_zero (u : Fin 8 → R) :
    imageMap B u = 0 ↔
      ∀ᶠ y in 𝓝 (0 : Space), ∑ i, rep (u i) y • B.X i y = 0 := by
  rw [imageMap_eq_D]
  refine ⟨fun h => eventually_zero_of_D_eq_zero h, ?_⟩
  intro h
  apply Derivation.ext
  intro f
  apply SmoothGerm.ext
  have hs : ∀ i, SmoothNear (B.X i) :=
    fun i => Eventually.of_forall fun _ => (B.smoothX i).contDiffAt
  filter_upwards [rep_D _ (combination_smooth u B.X hs) f, h, rep_zero] with y hd he hz
  rw [hd, Derivation.zero_apply, hz]
  change fderiv ℝ (rep f) y (∑ i, rep (u i) y • B.X i y) = 0
  rw [he, map_zero]

/-- A nonzero flat annihilator gives a nonzero kernel element at the origin. -/
theorem imageMap_nonzero
    (h : ∃ f : Space → ℝ, SmoothFlat f ∧ (¬ ∀ᶠ y in 𝓝 (0 : Space), f y = 0) ∧
      ∀ x i, f x • B.X i x = 0) :
    LinearMap.ker (imageMap B) ≠ ⊥ := by
  obtain ⟨f, hf, hn, ha⟩ := h
  have hs : SmoothNear f := Eventually.of_forall fun _ => hf.1.contDiffAt
  let u : Fin 8 → R := fun _ => mk f hs
  have hu : u ∈ LinearMap.ker (imageMap B) := by
    rw [LinearMap.mem_ker, imageMap_zero]
    filter_upwards [rep_mk f hs] with y hy
    exact Finset.sum_eq_zero fun i _ => by
      change rep (mk f hs) y • B.X i y = 0
      rw [hy, ha]
  intro hk
  rw [hk, Submodule.mem_bot] at hu
  have hz : mk f hs = 0 := congrFun hu 0
  apply hn
  filter_upwards [rep_mk f hs, rep_zero] with y hy he
  rw [← hy, hz]
  exact he

end SingFoli.SmoothGerm
