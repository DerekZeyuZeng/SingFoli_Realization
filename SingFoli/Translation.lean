import SingFoli.Accumulation

/-!
# Translation of a local model

In the chart of §7, pullback by a translation preserves both the local frame
equations and the image on smooth germs. The latter uses the inverse
translation on representatives and on their scalar coefficients.
-/

noncomputable section
open Filter VectorField
open scoped Topology ContDiff

namespace SingFoli.Accumulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type*} [Fintype I] {X : I → E → E} {x : E}

omit [NormedSpace ℝ E] in
private theorem translate_cancel (p y : E) : p + (y - p) = y := by
  rw [add_comm, sub_add_cancel]

omit [NormedSpace ℝ E] in
private theorem untranslate_cancel (p y : E) : p + y - p = y := by
  rw [add_comm p, add_sub_cancel_right]

/-- Pulling back a germ-span membership test by a translation is reversible. -/
theorem mem_germSpan_translate (p y : E) (Z : E → E) :
    Z ∈ germSpan (fun i z => X i (p + z)) y ↔
      (fun z => Z (z - p)) ∈ germSpan X (p + y) := by
  constructor
  · rintro ⟨g, hg, hZ⟩
    have ht : Tendsto (fun z : E => z - p) (𝓝 (p + y)) (𝓝 y) := by
      simpa only [untranslate_cancel] using
        (show Continuous (fun z : E => z - p) from continuous_id.sub continuous_const).tendsto
          (p + y)
    refine ⟨fun i z => g i (z - p), ?_, ?_⟩
    · filter_upwards [ht.eventually hg] with z hz
      intro i
      exact ContDiffAt.comp (f := fun t : E => t - p) z (hz i)
        (contDiffAt_id.sub contDiffAt_const)
    · filter_upwards [ht.eventually hZ] with z hz
      simpa only [translate_cancel] using hz
  · rintro ⟨g, hg, hZ⟩
    have ht : Tendsto (fun z : E => p + z) (𝓝 y) (𝓝 (p + y)) :=
      (show Continuous (fun z : E => p + z) from continuous_const.add continuous_id).tendsto y
    refine ⟨fun i z => g i (p + z), ?_, ?_⟩
    · filter_upwards [ht.eventually hg] with z hz
      intro i
      exact ContDiffAt.comp (f := fun t : E => p + t) z (hz i)
        (contDiffAt_const.add contDiffAt_id)
    · filter_upwards [ht.eventually hZ] with z hz
      simpa only [untranslate_cancel] using hz

/-- Since the derivative of a translation is the identity, both anchor
compatibility and the differentiated Jacobi identity are unchanged. -/
theorem FrameAt.translate {c : I × I × I → E → ℝ} (p y : E)
    (h : FrameAt X c (p + y)) :
    FrameAt (fun i z => X i (p + z)) (fun t z => c t (p + z)) y := by
  obtain ⟨hX, hc, hskew, hbr, hjac⟩ := h
  have hd : ContDiffAt ℝ ∞ (fun t : E => p + t) y := contDiffAt_const.add contDiffAt_id
  refine ⟨fun i => (hX i).comp y hd, fun t => (hc t).comp y hd, hskew, ?_, ?_⟩
  · intro i j
    simpa only [lieBracket, fderiv_comp_add_left] using hbr i j
  · intro i j k l
    simpa only [nested, fderiv_comp_add_left] using hjac i j k l

/-- Transport a rank-r local realization at x to one at x − p. -/
theorem Realizable.translate {r : ℕ} (h : Realizable X r x) (p : E) :
    Realizable (fun i y => X i (p + y)) r (x - p) := by
  obtain ⟨Y, c, hY⟩ := h
  have ht : Tendsto (fun y : E => p + y) (𝓝 (x - p)) (𝓝 x) := by
    simpa only [translate_cancel] using
      (show Continuous (fun y : E => p + y) from continuous_const.add continuous_id).tendsto (x - p)
  refine ⟨fun i y => Y i (p + y), fun t y => c t (p + y), ?_⟩
  filter_upwards [ht.eventually hY] with y hy
  refine ⟨FrameAt.translate p y hy.1, ?_⟩
  ext Z
  rw [mem_germSpan_translate, mem_germSpan_translate, hy.2]

end SingFoli.Accumulation
