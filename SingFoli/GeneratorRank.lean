import SingFoli.Accumulation
import Mathlib.Data.Matrix.Rank

/-!
# Minimal generators bound every realizing rank

Two generating families for the same module of smooth germs have comparison
matrices in both directions. If the first family is minimal, the product of
these matrices evaluates to the identity at the base point. This argument
applies even when all the generating vector fields vanish at that point.
-/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace SingFoli.Accumulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m r : ℕ} {x : E} {A : System (Fin m) E}

theorem generator_mem (X : Fin m → E → E) (x : E) (i : Fin m) :
    X i ∈ germSpan X x := by
  refine ⟨fun j _ => if i = j then 1 else 0, Eventually.of_forall (fun _ _ => contDiffAt_const),
    Eventually.of_forall fun y => ?_⟩
  simp [ite_smul]

/-- The comparison functions and their identities can be chosen on a
common neighborhood because both families are finite. -/
theorem germSpan_comparison {X : Fin m → E → E} {Y : Fin r → E → E}
    (h : germSpan X x ⊆ germSpan Y x) :
    ∃ f : Fin m → Fin r → E → ℝ,
      (∀ᶠ y in 𝓝 x, ∀ i j, ContDiffAt ℝ ∞ (f i j) y) ∧
      (∀ᶠ y in 𝓝 x, ∀ i, X i y = ∑ j, f i j y • Y j y) := by
  have row (i : Fin m) : ∃ g : Fin r → E → ℝ,
      (∀ᶠ y in 𝓝 x, ∀ j, ContDiffAt ℝ ∞ (g j) y) ∧
      ∀ᶠ y in 𝓝 x, X i y = ∑ j, g j y • Y j y :=
    h (generator_mem X x i)
  choose f hf he using row
  exact ⟨f, eventually_all.mpr hf, eventually_all.mpr he⟩

/-- The two comparison matrices give a retraction after reduction to the residue field. -/
theorem System.MinimalAt.retraction (hm : A.MinimalAt x) {Y : Fin r → E → E}
    (he : germSpan A.X x = germSpan Y x) :
    ∃ (F : Matrix (Fin m) (Fin r) ℝ) (G : Matrix (Fin r) (Fin m) ℝ), F * G = 1 := by
  obtain ⟨f, hf, hX⟩ := germSpan_comparison he.subset
  obtain ⟨g, hg, hY⟩ := germSpan_comparison he.symm.subset
  let p (i k : Fin m) (y : E) := ∑ j, f i j y * g j k y
  let δ (i k : Fin m) : ℝ := if i = k then 1 else 0
  refine ⟨Matrix.of (fun i j => f i j x), Matrix.of (fun j k => g j k x), ?_⟩
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  change p i k x = δ i k
  apply sub_eq_zero.mp
  refine hm (fun l y => p i l y - δ i l) ?_ ?_ k
  · filter_upwards [hf, hg] with y hy hz
    intro l
    apply ContDiffAt.sub _ contDiffAt_const
    exact ContDiffAt.sum (f := fun j z => f i j z * g j l z) fun j _ =>
      (hy i j).mul (hz j l)
  · filter_upwards [hX, hY] with y hy hz
    have hp : ∑ l, p i l y • A.X l y = A.X i y := by
      simp only [p, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm, hy i]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.smul_sum, hz j]
    simp only [sub_smul, Finset.sum_sub_distrib, hp]
    simp [δ, ite_smul]

/-- Comparison with any other generating family gives the generator bound. -/
theorem System.MinimalAt.le_of_germSpan_eq (hm : A.MinimalAt x) {Y : Fin r → E → E}
    (he : germSpan A.X x = germSpan Y x) : m ≤ r := by
  obtain ⟨F, G, hFG⟩ := hm.retraction he
  have h := (Matrix.rank_mul_le_left F G).trans F.rank_le_width
  simpa only [hFG, Matrix.rank_one, Fintype.card_fin] using h

/-- The unconditional inequality `μₓ ≤ r` for a realization in a chart. -/
theorem System.MinimalAt.rank_le (hm : A.MinimalAt x)
    (hr : Realizable A.X r x) : m ≤ r := by
  obtain ⟨Y, c, h⟩ := hr
  exact hm.le_of_germSpan_eq h.self_of_nhds.2

end SingFoli.Accumulation
