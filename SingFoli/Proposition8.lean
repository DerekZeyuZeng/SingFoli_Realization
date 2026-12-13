import SingFoli.DerivedStalk
import SingFoli.FlatExample
import SingFoli.FlatAnchor
import SingFoli.TheoremA

/-!
# Proposition 8.1 in the stereographic coordinates of Theorem A

The dense choice of directions gives one example for the nonrealizability
and the failure of finite presentation. The same statements about all
finite reductions hold for the free, realizable comparison germ.
-/

noncomputable section
namespace SingFoli.SmoothGerm

open Filter Accumulation Syzygy.Origin SmoothModel
open scoped Topology ContDiff Pointwise

variable {B : System (Fin 8) Space}

/-- The comparisons all come from a single fixed map out of R⁸.
In particular the maps on quotients have the same formula at every order. -/
structure FreeReductions (B : System (Fin 8) Space) : Prop where
  tower : Stalk.ImageTower (imageMap B) (RingHom.ker ε)
  anchor : ∀ (X : LinearMap.range (imageMap B)) (f : R) (j : ℕ), X.val f ∈ (RingHom.ker ε)^j
  bracket : ∀ (X Y : LinearMap.range (imageMap B)) (j : ℕ),
    ⁅X.val,Y.val⁆ ∈ (RingHom.ker ε)^j • LinearMap.range (imageMap B)

theorem free_reductions (hB : FlatRelations B)
    (hX : ∀ i, SmoothFlat (B.X i)) (hc : ∀ t, SmoothFlat (B.c t)) :
    FreeReductions B where
  tower := derived_reduction hB
  anchor := anchor_mem B hX
  bracket := bracket_mem B hX hc

theorem comparison_relations : FlatRelations comparison := by
  intro g hg h i n
  let u : Fin 8 → R := fun k => mk (g k) (hg k)
  have hu : imageMap comparison u = 0 := by
    rw [imageMap_zero]
    filter_upwards [h, eventually_all.mpr (fun k => rep_mk (g k) (hg k))] with x hx he
    refine Eq.trans (Finset.sum_congr rfl ?_) hx
    intro k _
    exact congrArg (fun a : ℝ => a • comparison.X k x) (he k)
  have hz : u = 0 := comparison_free (hu.trans (map_zero _).symm)
  have he : g i =ᶠ[𝓝 0] fun _ => (0 : ℝ) :=
    (rep_mk (g i) (hg i)).symm.trans (by
      change rep (u i) =ᶠ[𝓝 0] _
      rw [hz]
      exact rep_zero)
  have hw : g i =ᶠ[𝓝[Set.univ] 0] fun _ => (0 : ℝ) := by simpa using he
  simpa only [iteratedFDerivWithin_univ, iteratedFDeriv_zero_fun, Pi.zero_apply] using
    hw.iteratedFDerivWithin_eq (𝕜 := ℝ) he.eq_of_nhds n

theorem comparison_reductions : FreeReductions comparison := by
  apply free_reductions comparison_relations comparison_flat
  intro t
  rw [comparison_c]
  refine ⟨contDiff_const, fun n => ?_⟩
  change iteratedFDeriv ℝ n (fun _ : Space => (0 : ℝ)) 0 = 0
  rw [iteratedFDeriv_zero_fun, Pi.zero_apply]

/-- A single chart system witnesses the assertions of Theorem A after
lifting and those of Proposition 8.1 in this chart. -/
theorem proposition_8_1 :
    ∃ B : System (Fin 8) Space, B.FlatSupported ∧ B.MinimalAt 0 ∧
      (∀ r, ¬ Realizable B.X r 0) ∧ FlatRelations B ∧
      (¬ Stalk.PresentedImage (imageMap B)) ∧ FreeReductions B ∧
      Realizable comparison.X 8 0 ∧ Function.Injective (imageMap comparison) ∧
      FreeReductions comparison := by
  obtain ⟨B, hs, hm, hn, hf, ha⟩ := dense_counterexample
  exact ⟨B,hs,hm,hn,hf,not_finitely_presented hf (imageMap_nonzero B ha),
    free_reductions hf (fun i => (hs.1 i).1) (fun t => (hs.2 t).1),
    comparison_realizable,comparison_free,comparison_reductions⟩

end SingFoli.SmoothGerm
