import SingFoli.SmoothSystem
import SingFoli.Translation

/-!
# The concrete accumulation construction in the unit chart

The fields and their flatness, minimality, and nontrivial flat annihilator
are unconditional. Exclusion of all local frames follows if one supplies
the rank lower bound for the unshifted smooth models at the origin.
-/

noncomputable section
namespace SingFoli.SmoothModel

open Filter Accumulation Syzygy.Origin
open scoped Topology

/-- Copies of the models of orders 2, 4, 6, ... at the prescribed centers. -/
def copies (v : ℕ → Space) (n : ℕ) : System (Fin 8) Space :=
  system (center v n) (even_two_mul (n + 1))

theorem copies_minimal (v : ℕ → Space) (n : ℕ) :
    (copies v n).MinimalAt (center v n) :=
  system_minimal _ (even_two_mul (n + 1)) (by omega)

/-- A global smooth involutive system in the chart constructed from the
actual translated polynomial family. -/
theorem concrete_gluing {v : ℕ → Space} (hv : ∀ n, ‖v n‖ = 1) :
    ∃ B : System (Fin 8) Space, B.FlatSupported ∧ B.Matches (copies v) v ∧
      B.OffPatches v ∧ B.MinimalAt 0 ∧
      ∃ f : Space → ℝ, SmoothFlat f ∧ (¬ ∀ᶠ y in 𝓝 (0 : Space), f y = 0) ∧
        ∀ x i, f x • B.X i x = 0 := by
  obtain ⟨B, hB, hm, hoff⟩ := System.glue (copies v) hv
  exact ⟨B, hB, hm, hoff, System.minimal_at_zero hv hm (copies_minimal v),
    nonzero_annihilator hv hoff⟩

theorem at_origin {p : Space} {N r : ℕ} (hr : Realizable (generators p N) r p) :
    Realizable (generators 0 N) r 0 := by
  have ht := hr.translate p
  have he : (fun i y => generators p N i (p + y)) = generators 0 N := by
    funext i y
    simp only [generators, field, ev, add_sub_cancel_left, sub_zero]
  rwa [he, sub_self] at ht

/-- Any finite rank near the accumulation point would be a common upper bound
for the local realizing ranks of a whole tail of the polynomial family. -/
theorem eventually_realizable {v : ℕ → Space} (hv : ∀ n, ‖v n‖ = 1)
    {B : System (Fin 8) Space} (hm : B.Matches (copies v) v)
    {r : ℕ} (hr : Realizable B.X r 0) :
    ∀ᶠ n in atTop, Realizable (generators 0 (2 * (n + 1))) r 0 := by
  filter_upwards [(center_tendsto hv).eventually hr.nearby] with n hn
  obtain ⟨a,ha,h⟩ := hm n
  exact at_origin (p := center v n) (Realizable.of_rescaling hn ha.ne' h)

/-- The geometric implication from the smooth lower bound of Theorem B to
the chart version of Theorem A, for the explicit family above. -/
theorem chart_of_lower_bound
    (lower : ∀ (N r : ℕ), Even N → 2 ≤ N → Realizable (generators 0 N) r 0 → 8 + N ≤ r) :
    ∃ B : System (Fin 8) Space, B.FlatSupported ∧ B.MinimalAt 0 ∧
      ∀ r, ¬ Realizable B.X r 0 := by
  let v : ℕ → Space := fun _ => (0,0,0,0,1,0,0)
  have hv : ∀ n, ‖v n‖ = 1 := by intro n; simp [v, Prod.norm_def]
  obtain ⟨B,hB,hm,_,hmin,_⟩ := concrete_gluing hv
  refine ⟨B, hB, hmin, ?_⟩
  intro r hr
  obtain ⟨n, hn, hnr⟩ := ((eventually_realizable hv hm hr).and (eventually_ge_atTop r)).exists
  have := lower _ r (even_two_mul (n+1)) (by omega) hn
  omega

end SingFoli.SmoothModel
