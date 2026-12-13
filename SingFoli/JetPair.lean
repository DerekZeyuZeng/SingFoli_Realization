import SingFoli.JetBlock

/-!
# Two pairs and the vertical derivations

Reduction by the relation in one pair is stable under derivatives in the
other pair. This allows one to use the same one-block calculation twice.
-/

noncomputable section
namespace SingFoli.Jet.Axes
open Anchors (Coord)

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {T : Axes R} {u : Bool} {N : ℕ} {f : R}

/-- Common syzygy equations for the U coefficient. -/
def Both (T : Axes R) (N : ℕ) (f : R) := ∀ u, T.Rel u N f

def horizontal (T : Axes R) (u : Bool) : Derivation ℝ R R :=
  T.p u • T.D (.a u) + T.q u • T.D (.b u)

theorem horizontal_apply (T : Axes R) (u : Bool) (f : R) :
    T.horizontal u f = T.E u f := rfl

theorem Rel.mul (hf : T.Rel u N f) (g : R) : T.Rel u N (g*f) := by
  obtain ⟨l,r,h⟩ := hf
  exact ⟨g*l,g*r,by rw [mul_left_comm,h,mul_add,mul_left_comm g,mul_left_comm g (T.q u ^ N)]⟩

theorem Rel.jet_of_const (hf : T.Rel u N f) (D : Derivation ℝ R R)
    (hp : D (T.p u) = 0) (hq : D (T.q u) = 0) (hd : D (T.d u) = 0) (m : ℕ) :
    T.Rel u N (jet D m f) := by
  obtain ⟨l,r,h⟩ := hf
  refine ⟨jet D m l, jet D m r, ?_⟩
  have he := congrArg (jet D m) h
  rw [jet_const_mul D m hd, map_add, jet_const_mul D m (by simp [Derivation.leibniz_pow, hp]),
    jet_const_mul D m (by simp [Derivation.leibniz_pow, hq])] at he
  exact he

theorem Rel.deriv (hf : T.Rel u N f) (D : Derivation ℝ R R)
    (hp : D (T.p u) = 0) (hq : D (T.q u) = 0) (hd : D (T.d u) = 0) :
    T.Rel u N (D f) := by
  simpa only [jet_succ, jet_zero, Nat.zero_add, Nat.cast_one, inv_one, one_smul] using
    hf.jet_of_const D hp hq hd 1

theorem Both.horizontal_deriv (hf : T.Both N f) (v : Bool) : T.Both N (T.E v f) := by
  intro u
  apply (hf u).deriv (T.horizontal v)
  · simp [horizontal, p, Derivation.leibniz_pow, dc]
  · simp [horizontal, q, Derivation.leibniz_pow, dc]
  · by_cases e : v = u
    · subst v
      simp [horizontal, d, p, q, Derivation.leibniz_pow, dc, Derivation.leibniz, mul_comm]
    · simp [horizontal, d, p, q, Derivation.leibniz_pow, dc, Derivation.leibniz, e]

theorem Both.vertical_z (hf : T.Both N f) : T.Both N (T.D .z f) := by
  intro u
  apply (hf u).deriv <;> simp [d, p, q, Derivation.leibniz_pow, dc, Derivation.leibniz]

theorem Both.vertical_s (hf : T.Both N f) (v : Bool) : T.Both N (T.D (.s v) f) := by
  intro u
  apply (hf u).deriv <;> simp [d, p, q, Derivation.leibniz_pow, dc, Derivation.leibniz]

/-- Taking coefficients in the second block preserves the first relation. -/
theorem Rel.other_select (hf : T.Rel false N f) (i : ℕ) :
    T.Rel false N (T.select true N i f) := by
  simp only [select, row, LinearMap.comp_apply, jet_zero]
  refine Rel.jet_of_const (Rel.jet_of_const (Rel.jet_of_const hf _ ?_ ?_ ?_ _) _ ?_ ?_ ?_ _)
    _ ?_ ?_ ?_ _
  all_goals simp [p, q, d, Derivation.leibniz_pow, dc, Derivation.leibniz]

theorem select_const (T : Axes R) (u : Bool) (N i : ℕ) (r f : R)
    (hx : T.D (.x u) r = 0) (hy : T.D (.y u) r = 0) (ha : T.D (.a u) r = 0) :
    T.select u N i (r*f) = r * T.select u N i f := by
  simp only [select, row, LinearMap.comp_apply, jet_zero]
  rw [jet_const_mul _ _ ha, jet_const_mul _ _ hy, jet_const_mul _ _ hx]

theorem select_deriv (T : Axes R) (u : Bool) (N i : ℕ) (s : Coord) (f : R) :
    T.select u N i (T.D s f) = T.D s (T.select u N i f) := by
  simp only [select, row, LinearMap.comp_apply, jet_zero]
  rw [jet_D_comm (T.comm _ s), jet_D_comm (T.comm _ s), jet_D_comm (T.comm _ s)]

theorem select_other_E (T : Axes R) (N i : ℕ) (f : R) :
    T.select true N i (T.E false f) = T.E false (T.select true N i f) := by
  unfold E
  rw [map_add, select_const T true N i (T.p false), select_const T true N i (T.q false),
      select_deriv, select_deriv]
  all_goals simp [p, q, Derivation.leibniz_pow, dc]

theorem centered_other {τ : R →ₗ[ℝ] ℝ} (h : T.Centered true τ) (N i : ℕ) :
    T.Centered true (τ.comp (T.select false N i)) := by
  constructor <;> intro g <;> rw [LinearMap.comp_apply, select_const]
  all_goals first | exact h.x _ | exact h.y _ | exact h.a _ | exact h.b _ | simp [dc]

end SingFoli.Jet.Axes
