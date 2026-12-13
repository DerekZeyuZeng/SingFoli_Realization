import SingFoli.GermCoord
import SingFoli.GermFrame

/-!
# Relations of the germ anchor

The kernel of the free presentation by derivations is exactly the module
of smooth vector field relations near zero. Consequently the geometric
minimality test gives minimality of the algebraic presentation.
-/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace SingFoli.GermFrame

open SingFoli.Accumulation SingFoli.Syzygy.Origin SingFoli.SmoothGerm

variable {m : ℕ} (A : System (Fin m) Space) (sk : ∀ i j k x, A.c (i,j,k) x = - A.c (j,i,k) x)

theorem relation_iff (u : Fin m → R) :
    (system A sk).rho u = 0 ↔
      ∀ᶠ y in 𝓝 (0 : Space), ∑ i, rep (u i) y • A.X i y = 0 := by
  rw [rho_system]
  refine ⟨fun h => eventually_zero_of_D_eq_zero h, ?_⟩
  intro h
  apply Derivation.ext
  intro f
  apply SmoothGerm.ext
  have hs : ∀ i, SmoothNear (A.X i) :=
    fun i => Eventually.of_forall fun _ => (A.smoothX i).contDiffAt
  filter_upwards [rep_D _ (combination_smooth u A.X hs) f, h, rep_zero] with y hd he hz
  rw [hd, Derivation.zero_apply, hz]
  change fderiv ℝ (rep f) y (∑ i, rep (u i) y • A.X i y) = 0
  rw [he, map_zero]

theorem system_minimal (hm : A.MinimalAt 0) :
    ∀ u, (system A sk).rho u = 0 → ∀ i, ε (u i) = 0 := by
  intro u hu i
  rw [ε_apply]
  exact hm (fun j => rep (u j)) (eventually_all.mpr (fun j => rep_smooth (u j)))
    ((relation_iff A sk u).mp hu) i

end SingFoli.GermFrame
