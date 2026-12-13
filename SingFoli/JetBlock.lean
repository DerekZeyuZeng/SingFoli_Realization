import SingFoli.Jet
import SingFoli.Anchors

/-!
# One block of the syzygy equations

We extract coefficients by constant directional derivations at a point.
Only derivatives through finite order are used. The test functional may
already contain derivatives in the other block of variables.
-/

noncomputable section
namespace SingFoli.Jet
open Anchors

structure Axes (R : Type*) [CommRing R] [Algebra ℝ R] where
  c : Coord → R
  D : Coord → Derivation ℝ R R
  dc : ∀ i j, D i (c j) = if i = j then 1 else 0
  comm : ∀ i j f, D i (D j f) = D j (D i f)

namespace Axes
variable {R : Type*} [CommRing R] [Algebra ℝ R] (T : Axes R) (u : Bool)

def p := T.c (.x u) ^ 2
def q := T.c (.y u) ^ 2
def d := T.p u * T.c (.b u) - T.q u * T.c (.a u)
def E (f : R) := T.p u * T.D (.a u) f + T.q u * T.D (.b u) f
def V (N : ℕ) := Polynomial.V (T.p u) (T.q u) (T.c (.a u)) (T.c (.b u)) N

def Rel (N : ℕ) (f : R) : Prop :=
  ∃ g h, T.d u * f = T.p u ^ N * g + T.q u ^ N * h

theorem rel_V (N : ℕ) : T.Rel u N (T.V u N) :=
  ⟨T.c (.b u) ^ N, -(T.c (.a u) ^ N), by
    rw [d, V, Polynomial.d_mul_V, mul_neg, sub_eq_add_neg]⟩

def row (i j m l : ℕ) : R →ₗ[ℝ] R :=
  (jet (T.D (.x u)) i).comp ((jet (T.D (.y u)) j).comp
    ((jet (T.D (.a u)) m).comp (jet (T.D (.b u)) l)))

def select (N i : ℕ) : R →ₗ[ℝ] R :=
  T.row u (2*i) (2*(N-1)) (N-1-i) 0

def Kills (τ : R →ₗ[ℝ] ℝ) (s : Coord) : Prop := ∀ f, τ (T.c s * f) = 0

structure Centered (τ : R →ₗ[ℝ] ℝ) : Prop where
  x : T.Kills τ (.x u)
  y : T.Kills τ (.y u)
  a : T.Kills τ (.a u)
  b : T.Kills τ (.b u)

variable {T u} {τ : R →ₗ[ℝ] ℝ} (h : T.Centered u τ)
include h
theorem drop_x (i j m l : ℕ) (f : R) :
    τ (T.row u i j m l (T.c (.x u) * f)) =
      if i = 0 then 0 else τ (T.row u (i-1) j m l f) := by
  simp only [row, LinearMap.comp_apply]
  rw [jet_const_mul _ _ (by simp [dc]), jet_const_mul _ _ (by simp [dc]),
      jet_const_mul _ _ (by simp [dc]), jet_coord_mul _ (by simp [dc]), map_add, h.x, zero_add]
  split <;> simp

theorem drop_y (i j m l : ℕ) (f : R) :
    τ (T.row u i j m l (T.c (.y u) * f)) =
      if j = 0 then 0 else τ (T.row u i (j-1) m l f) := by
  simp only [row, LinearMap.comp_apply]
  rw [jet_const_mul _ _ (by simp [dc]), jet_const_mul _ _ (by simp [dc]),
      jet_coord_mul _ (by simp [dc]), map_add, jet_const_mul _ _ (by simp [dc]),
      map_add, h.y, zero_add]
  split <;> simp

theorem drop_a (i j m l : ℕ) (f : R) :
    τ (T.row u i j m l (T.c (.a u) * f)) =
      if m = 0 then 0 else τ (T.row u i j (m-1) l f) := by
  simp only [row, LinearMap.comp_apply]
  rw [jet_const_mul _ _ (by simp [dc]), jet_coord_mul _ (by simp [dc]),
      map_add, jet_const_mul _ _ (by simp [dc]), map_add,
      jet_const_mul _ _ (by simp [dc]), map_add, h.a, zero_add]
  split <;> simp

theorem drop_b (i j m l : ℕ) (f : R) :
    τ (T.row u i j m l (T.c (.b u) * f)) =
      if l = 0 then 0 else τ (T.row u i j m (l-1) f) := by
  simp only [row, LinearMap.comp_apply]
  rw [jet_coord_mul _ (by simp [dc]), map_add, jet_const_mul _ _ (by simp [dc]),
      map_add, jet_const_mul _ _ (by simp [dc]), map_add,
      jet_const_mul _ _ (by simp [dc]), map_add, h.b, zero_add]
  split <;> simp

theorem drop_p (i j m l : ℕ) (f : R) :
    τ (T.row u i j m l (T.p u * f)) =
      if i < 2 then 0 else τ (T.row u (i-2) j m l f) := by
  rw [p, sq, mul_assoc, drop_x h, drop_x h, Nat.sub_sub]
  split_ifs <;> first | rfl | omega

theorem drop_q (i j m l : ℕ) (f : R) :
    τ (T.row u i j m l (T.q u * f)) =
      if j < 2 then 0 else τ (T.row u i (j-2) m l f) := by
  rw [q, sq, mul_assoc, drop_y h, drop_y h, Nat.sub_sub]
  split_ifs <;> first | rfl | omega

theorem trunc_p (N i j m l : ℕ) (f : R) (hi : i < 2*N) :
    τ (T.row u i j m l (T.p u ^ N * f)) = 0 := by
  induction N generalizing i with
  | zero => omega
  | succ N ih =>
    rw [pow_succ', mul_assoc, drop_p h]
    split
    · rfl
    · exact ih _ (by omega)

theorem trunc_q (N i j m l : ℕ) (f : R) (hj : j < 2*N) :
    τ (T.row u i j m l (T.q u ^ N * f)) = 0 := by
  induction N generalizing j with
  | zero => omega
  | succ N ih =>
    rw [pow_succ', mul_assoc, drop_q h]
    split
    · rfl
    · exact ih _ (by omega)

variable {N : ℕ} {f : R}

theorem recurrence (hf : T.Rel u N f) (i j m l : ℕ) (hi : i < 2*N) (hj : j < 2*N) :
    (if i < 2 then 0 else if l = 0 then 0 else τ (T.row u (i-2) j m (l-1) f)) =
    (if j < 2 then 0 else if m = 0 then 0 else τ (T.row u i (j-2) (m-1) l f)) := by
  obtain ⟨g,w,he⟩ := hf
  have he' := congrArg (fun t => τ (T.row u i j m l t)) he
  dsimp only at he'
  rw [d, sub_mul, mul_assoc, mul_assoc, map_sub, map_sub, map_add, map_add,
    trunc_p h _ _ _ _ _ _ hi, trunc_q h _ _ _ _ _ _ hj, add_zero, sub_eq_zero,
    drop_p h, drop_q h, drop_b h, drop_a h] at he'
  exact he'

/-- Below the edge i + 2m = 2(N−1), increase the b exponent and
decrease the a exponent. The last equation has no a term. -/
theorem low_x (hf : T.Rel u N f) (i j m l : ℕ) (hi : i + 2*m < 2*(N-1)) (hj : j < 2*N) :
    τ (T.row u i j m l f) = 0 := by
  induction m generalizing i j l with
  | zero =>
    simpa using recurrence h hf (i+2) j 0 (l+1) (by omega) hj
  | succ m ih =>
    have he := recurrence h hf (i+2) j (m+1) (l+1) (by omega) hj
    simpa [ih (i+2) (j-2) (l+1) (by omega) (by omega)] using he

theorem low_y (hf : T.Rel u N f) (i j m : ℕ) (hi : i < 2*N) (hj : j < 2*(N-1)) :
    τ (T.row u i j m 0 f) = 0 := by
  simpa using (recurrence h hf i (j+2) (m+1) 0 hi (by omega)).symm

end Axes
end SingFoli.Jet
