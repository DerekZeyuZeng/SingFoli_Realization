import SingFoli.DenseModel
import SingFoli.SphereClosure
import SingFoli.SphereBracket
import SingFoli.SphereRank

/-!
# Theorem A

The ambient manifold is the unit sphere of real Euclidean 12-space.
The generators are sections of its tangent bundle. The obstruction applies
to every finite rank in a local trivialization at the accumulation point.
-/

noncomputable section

open scoped Manifold ContDiff
open SingFoli.Accumulation VectorField

namespace SingFoli.SphereModel

/-- The singular foliation on S¹¹. Its smooth generators satisfy bracket
identities globally, are minimal at the distinguished point and admit no
local Lie algebroid frame of any finite rank with the same germ image. -/
theorem theorem_A :
    ∃ (X : Fin 8 → ∀ x : S, TangentSpace I x) (c : Fin 8 × Fin 8 × Fin 8 → S → ℝ) (o : S),
      (∀ i, ContMDiff I I.tangent ∞ (fun x : S => (X i x : TangentBundle I S))) ∧
      (∀ t, ContMDiff I 𝓘(ℝ, ℝ) ∞ (c t)) ∧
      (∀ i j x, mlieBracket I (X i) (X j) x = ∑ k, c (i,j,k) x • X k x) ∧
      (∀ p V W, V ∈ MGermSpan X p → W ∈ MGermSpan X p →
        mlieBracket I V W ∈ MGermSpan X p) ∧
      MMinimalAt X o ∧
      (∀ (k : ℕ) (Y : Fin k → ∀ x : S, TangentSpace I x),
        MGermSpan X o = MGermSpan Y o → 8 ≤ k) ∧
      ∀ r, ¬ MRealizable X r o := by
  obtain ⟨B,hs,hm,hn,_,_⟩ := SmoothModel.dense_counterexample
  have hX := fun i => liftField_smooth (B.X i) (B.smoothX i) (hs.1 i).2
  have hc := fun t => liftScalar_smooth (B.c t) (B.smoothC t) (hs.2 t).2
  exact ⟨fun i => liftField (B.X i), fun t => liftScalar (B.c t), chart.symm 0,
    hX, hc, lift_bracket B, span_bracket _ _ hX hc (lift_bracket B), lifted_rank hm hn⟩

end SingFoli.SphereModel
