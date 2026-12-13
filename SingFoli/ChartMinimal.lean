import SingFoli.Accumulation
import SingFoli.Syzygy
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.FinCases

/-!
# From coordinate equations to minimality and gluing

We use the ordered frame `(e₁,e₂,T,U,A₁,B₁,A₂,B₂)`. Only the five coordinates
needed by Lemma 5.1 are specified. The two vertical coefficients of `T` are free.
The coordinate equations need only hold near each translated center.
-/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace SingFoli.ChartMinimal

open SingFoli.Syzygy.Origin SingFoli.Accumulation

/-- Slots of the three indexed pairs of generators in the frame. -/
def slotE (i : Fin 2) : Fin 8 := ⟨i.val, by omega⟩
def slotA (i : Fin 2) : Fin 8 := ⟨4 + 2 * i.val, by omega⟩
def slotB (i : Fin 2) : Fin 8 := ⟨5 + 2 * i.val, by omega⟩

/-- The linear coordinate projections used to read off a relation. -/
def zCoord : Space →ₗ[ℝ] ℝ where
  toFun v := v.2.2.2.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def aCoord (i : Fin 2) : Space →ₗ[ℝ] ℝ where
  toFun v := v.2.2.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sCoord (i : Fin 2) : Space →ₗ[ℝ] ℝ where
  toFun v := if i = 0 then v.2.2.2.2.2.1 else v.2.2.2.2.2.2
  map_add' _ _ := by split <;> rfl
  map_smul' _ _ := by split <;> rfl

/-- The `∂z`, `∂aᵢ`, and `∂sᵢ` components of (5.3), allowing an arbitrary
vertical component `extra` in the third field. -/
def Components (X : Fin 8 → Space → Space) (p : Space) (N : ℕ)
    (extra : Fin 2 → Space → ℝ) : Prop :=
  ∀ᶠ v in 𝓝 (0 : Space), ∀ j,
    zCoord (X j (p + v)) = (if j = 2 then v.2.2.2.2.1 ^ 2 else 0) ∧
    ∀ i : Fin 2,
      aCoord i (X j (p + v)) = (if j = slotE i then (v.1 i) ^ 2 else 0) ∧
      sCoord i (X j (p + v)) =
        (if j = 3 then (v.1 i)^2 * v.2.2.2.1 i - (v.2.1 i)^2 * v.2.2.1 i else 0) +
        (if j = slotA i then ((v.1 i)^2)^N else 0) +
        (if j = slotB i then ((v.2.1 i)^2)^N else 0) +
        (if j = 2 then extra i v else 0)

/-- Translation of a coefficient tuple to a relation in the notation of §5. -/
def translated (p : Space) (g : Fin 8 → Space → ℝ) : Relation where
  e i v := g (slotE i) (p + v)
  T v := g 2 (p + v)
  U v := g 3 (p + v)
  A i v := g (slotA i) (p + v)
  B i v := g (slotB i) (p + v)

private theorem translate_limit (p : Space) :
    Tendsto (fun v => p + v) (𝓝 (0 : Space)) (𝓝 p) := by
  have h : Tendsto (fun v : Space => v) (𝓝 0) (𝓝 0) := tendsto_id
  simpa using (tendsto_const_nhds (x := p)).add h

/-- Projecting an actual vanishing linear combination gives the scalar equations
used by `relation_at_origin`, with no regularity assumption on the extra term. -/
theorem extract_relation {X : Fin 8 → Space → Space} {p : Space} {N : ℕ}
    {extra : Fin 2 → Space → ℝ} (hX : Components X p N extra)
    {g : Fin 8 → Space → ℝ} (hrel : ∀ᶠ y in 𝓝 p, ∑ j, g j y • X j y = 0) :
    ∀ᶠ v in 𝓝 (0 : Space), (translated p g).Vanishes N extra v := by
  filter_upwards [hX, (translate_limit p).eventually hrel] with v hv he
  have proj (L : Space →ₗ[ℝ] ℝ) :
      ∑ j, L (X j (p + v)) * g j (p + v) = 0 := by
    have hh := congrArg L he
    rw [map_sum, map_zero] at hh
    simp only [map_smul, smul_eq_mul] at hh
    simpa only [mul_comm] using hh
  refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
  · simpa only [translated, fun j => (hv j).1, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] using proj zCoord
  · simpa only [translated, fun j => ((hv j).2 i).1, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] using proj (aCoord i)
  · simpa only [translated, fun j => ((hv j).2 i).2, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] using proj (sCoord i)

/-- Lemma 5.1 at a translated center. Smoothness of the relation implies the
continuity needed for the three-ray argument. -/
theorem minimalAt_of_components {A : System (Fin 8) Space} {p : Space} {N : ℕ}
    (hN : 2 ≤ N) {extra : Fin 2 → Space → ℝ} (hX : Components A.X p N extra) :
    A.MinimalAt p := by
  intro g hg hrel
  have hc (i : Fin 8) : ContinuousAt (fun v => g i (p + v)) 0 := by
    change Tendsto (fun v => g i (p + v)) (𝓝 0) (𝓝 (g i (p + 0)))
    rw [add_zero]
    exact (hg.self_of_nhds i).continuousAt.tendsto.comp (translate_limit p)
  have ht : (translated p g).ContinuousAtZero :=
    ⟨hc 2, hc 3, fun i => ⟨hc _, hc _, hc _⟩⟩
  obtain ⟨hT, hU, hi⟩ := relation_at_origin _ hN extra ht (extract_relation hX hrel)
  simp only [translated, add_zero] at hT hU hi
  intro j
  fin_cases j
  · exact (hi 0).1
  · exact (hi 1).1
  · exact hT
  · exact hU
  · exact (hi 0).2.1
  · exact (hi 0).2.2
  · exact (hi 1).2.1
  · exact (hi 1).2.2

/-- §7 in the concrete eleven-dimensional chart. The hypotheses are local
coordinate data for smooth bracket-closed models and their rank lower bounds.
Minimality at all the centers, and hence at the accumulation point, follows. -/
theorem chart_counterexample_of_components (A : ℕ → System (Fin 8) Space)
    {v : ℕ → Space} (hv : ∀ n, ‖v n‖ = 1)
    (hX : ∀ n, ∃ extra, Components (A n).X (center v n) (2 * (n + 1)) extra)
    (hlower : ∀ n r, Realizable (A n).X r (center v n) → 8 + 2 * (n + 1) ≤ r) :
    ∃ B : System (Fin 8) Space, B.FlatSupported ∧ B.Matches A v ∧ B.OffPatches v ∧
      B.MinimalAt 0 ∧ ∀ r, ¬ Realizable B.X r 0 := by
  refine chart_counterexample_of_local_models A hv ?_ hlower
  intro n
  obtain ⟨extra, hx⟩ := hX n
  exact minimalAt_of_components (by omega) hx

end SingFoli.ChartMinimal
