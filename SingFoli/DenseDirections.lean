import SingFoli.Syzygy
import SingFoli.Accumulation
import Mathlib.Analysis.NormedSpace.Real

/-!
# Choice of directions in §§7–8

Apply the repeated enumeration of a dense sequence to the unit sphere in
the chart. Every direction is then a cluster point, and first countability
gives a convergent subsequence with strictly increasing indices.
-/

open Filter SingFoli.Syzygy.Origin
open scoped Topology

namespace SingFoli.SmoothModel

theorem dense_directions :
    ∃ v : ℕ → Space, (∀ n, ‖v n‖ = 1) ∧
      ∀ u : Space, ‖u‖ = 1 →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 u) := by
  let A := {u : Space // ‖u‖ = 1}
  letI : SecondCountableTopology A :=
    TopologicalSpace.secondCountableTopology_induced A Space Subtype.val
  obtain ⟨w, hw⟩ := exists_norm_eq Space (zero_le_one : (0 : ℝ) ≤ 1)
  letI : Nonempty A := ⟨⟨w, hw⟩⟩
  obtain ⟨d, hd⟩ := Accumulation.exists_dense_tails A
  refine ⟨fun n => (d n).val, fun n => (d n).property, ?_⟩
  intro u hu
  have hcluster : MapClusterPt (⟨u,hu⟩ : A) atTop d := by
    rw [mapClusterPt_iff_frequently]
    intro U hU
    rw [frequently_atTop]
    intro n
    obtain ⟨_, ⟨m, hm, rfl⟩, hmU⟩ := (hd n).inter_nhds_nonempty hU
    exact ⟨m, hm, hmU⟩
  obtain ⟨φ, hφ, hlim⟩ := TopologicalSpace.FirstCountableTopology.tendsto_subseq hcluster
  exact ⟨φ, hφ, continuous_subtype_val.continuousAt.tendsto.comp hlim⟩

end SingFoli.SmoothModel
