import SingFoli.SmoothBound
import SingFoli.SmoothResidue
import SingFoli.GermMinimal
import SingFoli.ConcreteChart

/-!
# The sharp smooth rank and the chart counterexample

All quantifiers here refer to smooth sections on neighborhoods. Only the
chosen realizing frame in the upper bound is required to be polynomial.
-/

noncomputable section
namespace SingFoli.SmoothModel

open Accumulation Syzygy.Origin

/-- A smooth realization at the origin has rank at least 8+N. The
hypothesis `Realizable` requires equality of smooth germ images. -/
theorem smooth_lower (N r : ℕ) (hN : Even N) (h : 2 ≤ N)
    (hr : Realizable (generators 0 N) r 0) : 8 + N ≤ r := by
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨hmin,h0,_⟩ := smooth_origin 0 hN h
  obtain ⟨B,hpB,hs,heq⟩ :=
    GermFrame.of_realizable (system 0 hN) (GermModel.skew hN) h0 hr
  exact (GermModel.frame hN).rank_bound B SmoothGerm.ε (GermModel.point hN h)
    hpB hs heq (GermFrame.system_minimal _ _ hmin) (GermModel.structure_zero hN)
    (Syzygy.weighted N) (GermModel.coefficients N) (GermModel.scalar hN)
    (GermModel.action hN h) (GermModel.normalized hN)

/-- Theorem B, also allowing a translation. Minimality is expressed
both by the relations criterion and by comparison with any generating family.
The realizing frame of rank 8+N works on the entire chart (`global_frame`). -/
theorem theorem_B (p : Space) {N : ℕ} (hN : Even N) (h : 2 ≤ N) :
    (system p hN).MinimalAt p ∧
    (∀ (r : ℕ) (Y : Fin r → Space → Space),
      germSpan (generators p N) p = germSpan Y p → 8 ≤ r) ∧
    IsLeast {r | Realizable (generators p N) r p} (8 + N) ∧
    (∀ y, Realizable (generators p N) (8 + N) y) := by
  have hm := system_minimal p hN h
  exact ⟨hm, fun _ _ he => hm.le_of_germSpan_eq he,
    ⟨smooth_upper p hN h p, fun r hr => smooth_lower N r hN h (at_origin hr)⟩,
    smooth_upper p hN h⟩

/-- The local counterexample of §7, with compact support and all jets
zero at the accumulation point. There are no rank assumptions. -/
theorem chart_counterexample :
    ∃ B : System (Fin 8) Space, B.FlatSupported ∧ B.MinimalAt 0 ∧
      ∀ r, ¬ Realizable B.X r 0 :=
  chart_of_lower_bound smooth_lower

end SingFoli.SmoothModel
