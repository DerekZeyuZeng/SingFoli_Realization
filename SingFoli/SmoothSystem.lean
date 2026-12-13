import SingFoli.SmoothEval
import SingFoli.ChartMinimal
import SingFoli.Anchors
import Mathlib.Algebra.BigOperators.Fin

/-!
# The eight smooth generators

The polynomial commutator identities in (5.4) supply explicit smooth structure
functions. Reading their coordinate components also verifies the hypotheses
of the minimality calculation in the translated chart.
-/

noncomputable section

namespace SingFoli.SmoothModel

open MvPolynomial SingFoli.Anchors SingFoli.Syzygy.Origin SingFoli.ChartMinimal

/-- Ordered polynomial frame in (5.3). -/
def gen (N : ℕ) (i : Fin 8) : VF :=
  match i.val with
  | 0 => E false
  | 1 => E true
  | 2 => T N
  | 3 => U
  | 4 => A false N
  | 5 => B false N
  | 6 => A true N
  | _ => B true N

/-- Extend vertical coefficients by zero in the three horizontal slots. -/
def extend (t : Section) (k : Fin 8) : R :=
  match k.val with
  | 3 => t .u
  | 4 => t (.a false)
  | 5 => t (.b false)
  | 6 => t (.a true)
  | 7 => t (.b true)
  | _ => 0

theorem extend_anchor (N : ℕ) (t : Section) :
    ∑ k, extend t k • gen N k = anchor N t := by
  rw [Fin.sum_univ_eight]
  change (0 : R) • E false + (0 : R) • E true + (0 : R) • T N + t .u • U +
    t (.a false) • A false N + t (.b false) • B false N +
    t (.a true) • A true N + t (.b true) • B true N = _
  rw [zero_smul, zero_smul, zero_smul, zero_add, zero_add, zero_add]
  rfl

/-- The two nonzero bracket entries in (5.4) and their negatives. -/
def structureVector (N : ℕ) (i j : Fin 8) : Section :=
  match i.val, j.val with
  | 0, 2 => bracket₁ N
  | 1, 2 => bracket₂ N
  | 2, 0 => -bracket₁ N
  | 2, 1 => -bracket₂ N
  | _, _ => 0

theorem gen_bracket {N : ℕ} (hN : Even N) (i j : Fin 8) :
    ⁅gen N i, gen N j⁆ = anchor N (structureVector N i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [gen, structureVector, E_comm_E, E_comm_U, E_comm_A, E_comm_B,
      T_comm_U, T_comm_A, T_comm_B, U_comm_A, U_comm_B, A_comm_A, A_comm_B, B_comm_B,
      anchor_bracket₁ hN, anchor_bracket₂ hN] <;>
    rw [← lie_skew] <;>
    simp [E_comm_U, E_comm_A, E_comm_B, T_comm_U, T_comm_A, T_comm_B, U_comm_A,
      U_comm_B, A_comm_B, anchor_bracket₁ hN, anchor_bracket₂ hN]

/-- The translated model at an arbitrary center of the eleven-dimensional chart. -/
def generators (p : Space) (N : ℕ) (i : Fin 8) : Space → Space := field p (gen N i)

private theorem z_field (p x : Space) (D : VF) :
    zCoord (field p D x) = ev p x (D (X .z)) := by
  rw [← read_field]
  rfl

private theorem a_field (p x : Space) (D : VF) (i : Fin 2) :
    aCoord i (field p D x) = ev p x (D (X (.a (flag i)))) := by
  rw [← read_field]
  fin_cases i <;> rfl

private theorem s_field (p x : Space) (D : VF) (i : Fin 2) :
    sCoord i (field p D x) = ev p x (D (X (.s (flag i)))) := by
  rw [← read_field]
  fin_cases i <;> rfl

/-- The component formula holds throughout the chart. -/
theorem components (p : Space) (N : ℕ) :
    ∃ extra, ChartMinimal.Components (generators p N) p N extra := by
  refine ⟨fun i v => ev p (p + v) (T N (X (.s (flag i)))), Filter.Eventually.of_forall ?_⟩
  intro v j
  simp only [generators, z_field, a_field, s_field]
  constructor
  · fin_cases j <;> simp [gen, E, T, U, A, B, Pi.single_apply, read]
  · intro i
    fin_cases i <;> fin_cases j <;>
      simp [gen, E, T, U, A, B, d, Anchors.p, q, Pi.single_apply,
        slotE, slotA, slotB, read, flag, idx]

/-- Smooth bracket-closed system with polynomial structure functions. -/
def system (p : Space) {N : ℕ} (hN : Even N) : Accumulation.System (Fin 8) Space where
  X := generators p N
  c t x := ev p x (extend (structureVector N t.1 t.2.1) t.2.2)
  smoothX i := field_smooth p (gen N i)
  smoothC t := ev_smooth p (extend (structureVector N t.1 t.2.1) t.2.2)
  bracket i j x := by
    change VectorField.lieBracket ℝ (field p (gen N i)) (field p (gen N j)) x =
      ∑ k, ev p x (extend (structureVector N i j) k) • field p (gen N k) x
    rw [field_lie, gen_bracket hN, ← extend_anchor, field_sum]

/-- Minimality of the actual translated system. -/
theorem system_minimal (p : Space) {N : ℕ} (hN : Even N) (h : 2 ≤ N) :
    (system p hN).MinimalAt p := by
  obtain ⟨extra, hx⟩ := components p N
  exact ChartMinimal.minimalAt_of_components h hx

end SingFoli.SmoothModel
