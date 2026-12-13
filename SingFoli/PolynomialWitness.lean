import SingFoli.SmoothBound

/-!
# A single global polynomial witness in Theorem B

Both the anchor and the structure coefficients are quantified over
rational polynomial data before evaluation at real points. The same
data work on the whole chart.
-/

noncomputable section

namespace SingFoli.SmoothModel

open Syzygy.Origin Accumulation Enlargement Enlargement.PolynomialModel

theorem global_polynomial_frame (p : Space) {N : ℕ} (hN : Even N) (h : 2 ≤ N) :
    ∃ (Y : Fin (8 + N) → Anchors.VF)
      (c : Fin (8 + N) × Fin (8 + N) × Fin (8 + N) → Anchors.R),
      ∀ x, FrameAt (fun i => field p (Y i)) (fun t y => ev p y (c t)) x ∧
        germSpan (generators p N) x = germSpan (fun i => field p (Y i)) x := by
  cases N with
  | zero => omega
  | succ n =>
    let e : Fin (8 + (n+1)) ≃ Frame n := finSumFinEquiv.symm
    let Y := fun i : Frame n => expanded n (unitVec i)
    let c := fun t : Frame n × Frame n × Frame n =>
      (data n).table.bracket (unitVec t.1) (unitVec t.2.1) t.2.2
    have hx (i : Fin 8) : field p (Y (.inl i)) = generators p (n+1) i :=
      congrArg (field p) (original_columns n i)
    have hz (j : Fin (n+1)) : field p (Y (.inr j)) = 0 := by
      funext x
      change field p (expanded n (unitVec (C j))) x = 0
      rw [anchor_C, field_zero]
    refine ⟨Y ∘ e, fun t => c (e t.1, e t.2.1, e t.2.2), fun x => ⟨?_, ?_⟩⟩
    · exact (smooth_frame p x (data n).table (compatible hN) (jacobi hN)).reindex e
    · let X := fun i => field p (Y i)
      exact (germSpan_extra _ X hx hz x).trans (germSpan_reindex e X x).symm

end SingFoli.SmoothModel
