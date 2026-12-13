import SingFoli.DerivedStalk
import SingFoli.TheoremA

/-!
# Simultaneous geometric and homological conclusions

The sphere system and the comparison on the stalk come from the same
choice of dense directions. The stalk is computed in the stereographic
coordinates centered at the distinguished point.
-/

noncomputable section

open scoped Manifold ContDiff
open SingFoli.Accumulation SingFoli.Syzygy.Origin SingFoli.SmoothGerm VectorField

namespace SingFoli.SphereModel

/-- A witness for Theorem A with the derived reduction property of §8. -/
theorem sphere_with_reductions :
    ∃ B : System (Fin 8) Space,
      let X := fun i => liftField (B.X i)
      let o := chart.symm 0
      (∀ i, ContMDiff I I.tangent ∞ (fun x : S => (X i x : TangentBundle I S))) ∧
      (∀ p V W, V ∈ MGermSpan X p → W ∈ MGermSpan X p →
        mlieBracket I V W ∈ MGermSpan X p) ∧
      MMinimalAt X o ∧ (∀ r, ¬ MRealizable X r o) ∧
      (¬ Stalk.PresentedImage (imageMap B)) ∧
      Stalk.ImageTower (imageMap B) (RingHom.ker ε) := by
  obtain ⟨B,hs,hm,hn,hf,ha⟩ := SmoothModel.dense_counterexample
  have hX := fun i => liftField_smooth (B.X i) (B.smoothX i) (hs.1 i).2
  have hc := fun t => liftScalar_smooth (B.c t) (B.smoothC t) (hs.2 t).2
  obtain ⟨hmin,_,hnr⟩ := lifted_rank hm hn
  exact ⟨B,hX,span_bracket _ _ hX hc (lift_bracket B),hmin,hnr,
    not_finitely_presented hf (imageMap_nonzero B ha),derived_reduction hf⟩

end SingFoli.SphereModel
