import SingFoli.FlatPowers
import SingFoli.GermLocal
import SingFoli.GermStalk
import SingFoli.DenseModel
import SingFoli.Stalk

/-!
# The relation module at the accumulation point

Multiplication by a fixed element of the augmentation ideal is bijective
on the relation module. This both obstructs finite presentation and
controls reduction modulo every power of the ideal.
-/

noncomputable section
namespace SingFoli.SmoothGerm

open Filter Accumulation Syzygy.Origin SmoothModel
open scoped ContDiff Topology Pointwise

variable {B : System (Fin 8) Space}

theorem divide_relation (hB : FlatRelations B) (u : Fin 8 → R)
    (hu : u ∈ LinearMap.ker (imageMap B)) :
    ∃ w ∈ LinearMap.ker (imageMap B), radius • w = u := by
  have hr := (imageMap_zero B u).mp hu
  have hz := hB (fun i => rep (u i)) (fun i => rep_smooth (u i)) hr
  have hd (i) := divide_flat (rep_smooth (u i)) (hz i)
  let w := fun i => mk (fun y => rep (u i) y / q y) (hd i)
  have hw (i) : rep (w i) =ᶠ[𝓝 0] fun y => rep (u i) y / q y := rep_mk _ (hd i)
  refine ⟨w, LinearMap.mem_ker.mpr ((imageMap_zero B w).mpr ?_), ?_⟩
  · filter_upwards [hr, eventually_all.mpr hw] with y hy he
    calc
      _ = (q y)⁻¹ • ∑ i, rep (u i) y • B.X i y := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [he i, div_eq_inv_mul, mul_smul]
      _ = 0 := by rw [hy, smul_zero]
  · funext i
    change radius * w i = u i
    apply SmoothGerm.ext
    filter_upwards [rep_mul radius (w i), rep_radius, hw i] with x ha hb hc
    rw [ha, hb, hc]
    by_cases h : x = 0
    · subst x
      have he : ‖rep (u i) 0‖ = 0 := by
        rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ), hz i, norm_zero]
      rw [norm_eq_zero.mp he, zero_div, mul_zero]
    · exact mul_div_cancel₀ _ (q_ne h)

theorem radius_regular (x : Fin 8 → R) (h : radius • x = 0) : x = 0 := by
  funext i
  exact regular_at_zero (q := q) (Eventually.of_forall fun _ => q_smooth.contDiffAt)
    (fun _ hx => q_ne hx) (x i) (congrFun h i)

/-- The image of the germ anchor cannot be finitely presented. -/
theorem not_finitely_presented (hB : FlatRelations B)
    (hne : LinearMap.ker (imageMap B) ≠ ⊥) :
    ¬ Stalk.PresentedImage (imageMap B) :=
  Stalk.not_presented_image (imageMap B) _ jacobson hne radius_mem (divide_relation hB)

end SingFoli.SmoothGerm
