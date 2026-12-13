import SingFoli.SmoothFrame
import SingFoli.SmoothSystem
import SingFoli.PolynomialEnlargement
import SingFoli.Reindex
import SingFoli.GeneratorRank

/-!
# The explicit smooth upper bound in Theorem B

The realization uses one global frame on the eleven-dimensional space. Both
the vector fields and the structure functions are evaluations of polynomials.
The equality of images is on smooth germs, at every point of the chart.
-/

noncomputable section
namespace SingFoli.SmoothModel

open Syzygy.Origin Accumulation Enlargement Enlargement.PolynomialModel

/-- The old columns in the enlargement are precisely the eight fields of (5.3). -/
theorem original_columns (n : ℕ) (i : Fin 8) :
    expanded n (unitVec (.inl i)) = gen (n+1) i := by
  fin_cases i
  · exact anchor_e₁
  · exact anchor_e₂
  · exact anchor_T
  · exact anchor_U
  · exact anchor_A₁
  · exact anchor_B₁
  · exact anchor_A₂
  · exact anchor_B₂

/-- Equation (6.4) in a smooth frame, with the image condition at all points. -/
theorem global_frame (p : Space) {n : ℕ} (hN : Even (n+1)) :
    ∃ (Y : Frame n → Space → Space) (c : Frame n × Frame n × Frame n → Space → ℝ),
      (∀ x, FrameAt Y c x) ∧ (∀ i, Y (.inl i) = generators p (n+1) i) ∧
      (∀ j, Y (.inr j) = 0) := by
  refine ⟨_, _, fun x => smooth_frame p x (data n).table (compatible hN) (jacobi hN), ?_, ?_⟩
  · intro i
    change field p (expanded n (unitVec (.inl i))) = field p (gen (n+1) i)
    rw [original_columns]
  · intro j
    funext x
    change field p (expanded n (unitVec (C j))) x = 0
    rw [anchor_C, field_zero]

/-- A smooth rank-8+N realization at every point. No assumption about jets,
the obstruction class, or the lower bound enters this result. -/
theorem smooth_upper (p : Space) {N : ℕ} (hN : Even N) (h : 2 ≤ N) (x : Space) :
    Realizable (generators p N) (8 + N) x := by
  cases N with
  | zero => omega
  | succ n =>
    obtain ⟨Y,c,hf,hx,hz⟩ := global_frame p hN
    exact realizable_extra (generators p (n+1)) Y c hf hx hz x

/-- The minimum exists. Minimality supplies the basic lower bound 8.
The stronger obstruction at the level of presentations is in Obstruction.lean. -/
theorem smooth_rank_bounds (p : Space) {N : ℕ} (hN : Even N) (h : 2 ≤ N) :
    ∃ m, IsLeast {r | Realizable (generators p N) r p} m ∧ 8 ≤ m ∧ m ≤ 8 + N := by
  classical
  have hex : ∃ r, Realizable (generators p N) r p := ⟨8 + N, smooth_upper p hN h p⟩
  have hm := Nat.find_spec hex
  exact ⟨Nat.find hex, ⟨hm, fun _ hr => Nat.find_min' hex hr⟩,
    (system_minimal p hN h).rank_le hm, Nat.find_min' hex (smooth_upper p hN h p)⟩

end SingFoli.SmoothModel
