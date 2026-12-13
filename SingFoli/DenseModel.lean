import SingFoli.DenseDirections
import SingFoli.MixedJets
import SingFoli.RadialRolle
import SingFoli.TheoremB

/-!
# A choice of the model for §8

The rank obstruction works with any directions. We choose directions
accumulating at every unit vector to control the full Taylor series of
each entry of a relation at the limit point.
-/

noncomputable section
namespace SingFoli.SmoothModel

open Filter Syzygy.Origin Accumulation SmoothGerm
open scoped ContDiff Topology

/-- All smooth relations have flat coefficients at zero. -/
def FlatRelations (B : System (Fin 8) Space) : Prop :=
  ∀ g : Fin 8 → Space → ℝ, (∀ i, SmoothNear (g i)) →
    (∀ᶠ x in 𝓝 (0 : Space), ∑ i, g i x • B.X i x = 0) →
    ∀ i n, iteratedFDeriv ℝ n (g i) 0 = 0

theorem flat_relations {v : ℕ → Space} (hv : ∀ n, ‖v n‖ = 1)
    (hd : ∀ u : Space, ‖u‖ = 1 → ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 u))
    {B : System (Fin 8) Space} (hm : B.Matches (copies v) v) :
    FlatRelations B := by
  intro g hg h i
  have hz := System.relations_eventually_zero hv hm (copies_minimal v)
    (eventually_all.mpr hg) h
  exact radial_flat (hg i) (radial_zero hv hd (hg i) (hz.mono fun _ hn => hn i))

/-- One system for both the geometric counterexample and the stalk calculation. -/
theorem dense_counterexample :
    ∃ B : System (Fin 8) Space, B.FlatSupported ∧ B.MinimalAt 0 ∧
      (∀ r, ¬ Realizable B.X r 0) ∧ FlatRelations B ∧
      ∃ f : Space → ℝ, SmoothFlat f ∧ (¬ ∀ᶠ y in 𝓝 (0 : Space), f y = 0) ∧
        ∀ x i, f x • B.X i x = 0 := by
  obtain ⟨v,hv,hd⟩ := dense_directions
  obtain ⟨B,hB,hm,_,hmin,ha⟩ := concrete_gluing hv
  refine ⟨B,hB,hmin,?_,flat_relations hv hd hm,ha⟩
  intro r hr
  obtain ⟨n, hn, hnr⟩ := ((eventually_realizable hv hm hr).and (eventually_ge_atTop r)).exists
  have := smooth_lower _ r (even_two_mul (n+1)) (by omega) hn
  omega

end SingFoli.SmoothModel
