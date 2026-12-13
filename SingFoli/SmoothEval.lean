import SingFoli.Anchors
import SingFoli.Accumulation
import SingFoli.Syzygy
import Mathlib.Tactic.FinCases

/-!
# Evaluating a polynomial frame in a translated smooth chart

The coordinates carry their usual real product norm. A rational derivation is
realized as the vector of its values on the coordinate polynomials, evaluated
at the translated point. The identity `ev_deriv` intertwines the algebraic
action and the real Fréchet derivative.
-/

noncomputable section
open scoped ContDiff

namespace SingFoli.SmoothModel

open SingFoli.Anchors SingFoli.Syzygy.Origin MvPolynomial

def idx (i : Bool) : Fin 2 := if i then 1 else 0
def flag (i : Fin 2) : Bool := decide (i = 1)

@[simp] theorem idx_flag (i : Fin 2) : idx (flag i) = i := by fin_cases i <;> rfl
@[simp] theorem flag_idx (i : Bool) : flag (idx i) = i := by cases i <;> rfl

/-- Read one of the eleven coordinates in the order of `Origin.Space`. -/
def read (j : Coord) (v : Space) : ℝ :=
  match j with
  | .x i => v.1 (idx i)
  | .y i => v.2.1 (idx i)
  | .a i => v.2.2.1 (idx i)
  | .b i => v.2.2.2.1 (idx i)
  | .z => v.2.2.2.2.1
  | .s false => v.2.2.2.2.2.1
  | .s true => v.2.2.2.2.2.2

def ev (p x : Space) : R →ₐ[ℚ] ℝ := aeval (fun j => read j (x - p))

@[simp] theorem ev_X (p x : Space) (j : Coord) : ev p x (X j) = read j (x - p) :=
  aeval_X _ _

@[simp] theorem ev_C (p x : Space) (a : ℚ) : ev p x (C a) = algebraMap ℚ ℝ a :=
  aeval_C _ _

/-- The translated vector field attached to a polynomial derivation. -/
def field (p : Space) (D : VF) (x : Space) : Space :=
  (fun i => ev p x (D (X (.x (flag i)))),
   fun i => ev p x (D (X (.y (flag i)))),
   fun i => ev p x (D (X (.a (flag i)))),
   fun i => ev p x (D (X (.b (flag i)))),
   ev p x (D (X .z)), ev p x (D (X (.s false))), ev p x (D (X (.s true))))

@[simp] theorem read_field (p x : Space) (D : VF) (j : Coord) :
    read j (field p D x) = ev p x (D (X j)) := by
  cases j with
  | s i => cases i <;> rfl
  | _ => simp [read, field]

private def proj (j : Coord) : Space →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := read j
    map_add' := by
      intro x y
      cases j with
      | s i => cases i <;> rfl
      | _ => rfl
    map_smul' := by
      intro a x
      cases j with
      | s i => cases i <;> rfl
      | _ => rfl }

private theorem space_ext {x y : Space} (h : ∀ j, read j x = read j y) : x = y := by
  have blocks {u v : Fin 2 → ℝ} (he : ∀ i, u (idx i) = v (idx i)) : u = v := by
    funext i
    simpa only [idx_flag] using he (flag i)
  refine Prod.ext (blocks (fun i => h (.x i))) ?_
  refine Prod.ext (blocks (fun i => h (.y i))) ?_
  refine Prod.ext (blocks (fun i => h (.a i))) ?_
  refine Prod.ext (blocks (fun i => h (.b i))) ?_
  exact Prod.ext (h .z) (Prod.ext (h (.s false)) (h (.s true)))

theorem ev_smooth (p : Space) (f : R) : ContDiff ℝ ∞ (fun x => ev p x f) := by
  apply f.induction_on
  · intro a
    simp only [ev_C]
    exact contDiff_const
  · intro f g hf hg
    simp only [map_add]
    exact hf.add hg
  · intro f j hf
    simp only [map_mul, ev_X]
    exact hf.mul ((proj j).contDiff.comp (contDiff_id.sub contDiff_const))

theorem field_smooth (p : Space) (D : VF) : ContDiff ℝ ∞ (field p D) := by
  unfold field
  refine ContDiff.prodMk (contDiff_pi.mpr fun i => ev_smooth p _) ?_
  refine ContDiff.prodMk (contDiff_pi.mpr fun i => ev_smooth p _) ?_
  refine ContDiff.prodMk (contDiff_pi.mpr fun i => ev_smooth p _) ?_
  refine ContDiff.prodMk (contDiff_pi.mpr fun i => ev_smooth p _) ?_
  exact ContDiff.prodMk (ev_smooth p _) (ContDiff.prodMk (ev_smooth p _) (ev_smooth p _))

private theorem ev_diff (p x : Space) (f : R) :
    DifferentiableAt ℝ (fun y => ev p y f) x :=
  (ev_smooth p f).differentiable (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) x

/-- The real derivative along the evaluated vector field recovers the polynomial
derivation. Constants, sums and multiplication by a coordinate suffice. -/
theorem ev_deriv (p x : Space) (D : VF) (f : R) :
    fderiv ℝ (fun y => ev p y f) x (field p D x) = ev p x (D f) := by
  have hX (j : Coord) :
      fderiv ℝ (fun y => ev p y (X j)) x (field p D x) = ev p x (D (X j)) := by
    simp only [ev_X]
    change fderiv ℝ (fun y => proj j (y - p)) x (field p D x) = _
    rw [fderiv_comp_sub, ContinuousLinearMap.fderiv]
    exact read_field p x D j
  apply f.induction_on
  · intro a
    simp [derivation_C]
  · intro f g hf hg
    simp only [map_add]
    rw [fderiv_add (ev_diff p x f) (ev_diff p x g), ContinuousLinearMap.add_apply, hf, hg]
  · intro f j hf
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]
    rw [fderiv_mul (ev_diff p x f) (ev_diff p x (X j)), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, hX, hf,
      smul_eq_mul, smul_eq_mul]

private theorem projection_deriv (p x : Space) (D F : VF) (j : Coord) :
    proj j (fderiv ℝ (field p F) x (field p D x)) = ev p x (D (F (X j))) := by
  have hd : DifferentiableAt ℝ (field p F) x :=
    (field_smooth p F).differentiable (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) x
  have he : (fun y => ev p y (F (X j))) = (proj j) ∘ field p F :=
    funext fun y => (read_field p y F j).symm
  have h := ev_deriv p x D (F (X j))
  rw [he, fderiv_comp x (proj j).differentiableAt hd, ContinuousLinearMap.fderiv] at h
  exact h

/-- The commutator of derivations evaluates to the Lie bracket of the two smooth fields. -/
theorem field_lie (p x : Space) (D F : VF) :
    VectorField.lieBracket ℝ (field p D) (field p F) x = field p ⁅D,F⁆ x := by
  apply space_ext
  intro j
  rw [read_field, Derivation.commutator_apply, map_sub]
  change proj j (fderiv ℝ (field p F) x (field p D x) -
    fderiv ℝ (field p D) x (field p F x)) = _
  rw [map_sub, projection_deriv, projection_deriv]

@[simp] theorem field_zero (p x : Space) : field p 0 x = 0 := by
  apply space_ext
  intro j
  rw [read_field, Derivation.zero_apply, map_zero]
  exact (map_zero (proj j)).symm

theorem field_add (p x : Space) (D F : VF) :
    field p (D + F) x = field p D x + field p F x := by
  apply space_ext
  intro j
  rw [read_field, Derivation.add_apply, map_add, ← read_field, ← read_field]
  exact (map_add (proj j) _ _).symm

theorem field_smul (p x : Space) (f : R) (D : VF) :
    field p (f • D) x = ev p x f • field p D x := by
  apply space_ext
  intro j
  rw [read_field, Derivation.smul_apply, smul_eq_mul, map_mul, ← read_field]
  exact (map_smul (proj j) (ev p x f) (field p D x)).symm

/-- Finite polynomial linear combinations evaluate to the corresponding combinations
with smooth coefficients. -/
theorem field_sum {I : Type} [Fintype I] (p x : Space) (c : I → R) (D : I → VF) :
    field p (∑ i, c i • D i) x = ∑ i, ev p x (c i) • field p (D i) x := by
  let L : VF →+ Space := {
    toFun := fun G => field p G x
    map_zero' := field_zero p x
    map_add' := field_add p x }
  change L (∑ i, c i • D i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => field_smul p x (c i) (D i)

end SingFoli.SmoothModel
