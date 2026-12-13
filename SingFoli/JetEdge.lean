import SingFoli.JetBlock

/-!
# Extraction at the upper edge

For a solution of the truncation equation the coefficient at
`x^(2i) y^(2N−2) a^(N−1−i) b^0` is a minimal nonvanishing candidate in
the componentwise order. This gives the scalar rule, including for smooth
multipliers. The same recurrence computes the differentiated coefficient.
-/

noncomputable section
namespace SingFoli.Jet.Axes
open Anchors
variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {T : Axes R} {u : Bool} {τ : R →ₗ[ℝ] ℝ} {N : ℕ} {f : R}

/-- Multiplication inside a test functional. -/
def test (τ : R →ₗ[ℝ] ℝ) (r : R) : R →ₗ[ℝ] ℝ where
  toFun x := τ (r * x)
  map_add' x y := by rw [mul_add, map_add]
  map_smul' c y := by rw [mul_smul_comm, map_smul]; rfl

theorem Kills.test_mul {s : Coord} (h : T.Kills τ s) (r : R) :
    T.Kills (test τ r) s := by
  intro f
  change τ (r * (T.c s * f)) = 0
  rw [mul_left_comm, h]

theorem Centered.test_mul (h : T.Centered u τ) (r : R) :
    T.Centered u (test τ r) :=
  ⟨h.x.test_mul r,h.y.test_mul r,h.a.test_mul r,h.b.test_mul r⟩

variable (h : T.Centered u τ)
include h

private theorem below (hf : T.Rel u N f) {i : ℕ} (hi : i < N)
    (a b c : ℕ) (ha : a ≤ N-1-i) (hb : b ≤ 2*(N-1)) (hc : c ≤ 2*i)
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (r : R) :
    τ (r * jet (T.D (.x u)) (2*i-c) (jet (T.D (.y u)) (2*(N-1)-b)
      (jet (T.D (.a u)) (N-1-i-a) f))) = 0 := by
  rw [← jet_zero (T.D (.b u)) f]
  by_cases hy : b = 0
  · exact low_x (h.test_mul r) hf _ _ _ _ (by omega) (by omega)
  · exact low_y (h.test_mul r) hf _ _ _ (by omega) (by omega)

/-- The three nested Leibniz convolutions reduce to their constant term. -/
theorem select_mul (hf : T.Rel u N f) (g : R) {i : ℕ} (hi : i < N) :
    τ (T.select u N i (g*f)) = τ (g * T.select u N i f) := by
  simp only [select, row, LinearMap.comp_apply, jet_zero]
  simp only [jet_mul, map_sum]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro c hc he
        exact below h hf hi 0 0 c (by omega) (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hc))
          (.inr (.inr he)) _
      · simp
    · intro b hb he
      apply Finset.sum_eq_zero
      intro c hc
      exact below h hf hi 0 b c (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hb)) (Nat.le_of_lt_succ (Finset.mem_range.mp hc))
        (.inr (.inl he)) _
    · simp
  · intro a ha he
    apply Finset.sum_eq_zero
    intro b hb
    apply Finset.sum_eq_zero
    intro c hc
    exact below h hf hi a b c (Nat.le_of_lt_succ (Finset.mem_range.mp ha)) (Nat.le_of_lt_succ (Finset.mem_range.mp hb)) (Nat.le_of_lt_succ (Finset.mem_range.mp hc))
      (.inl he) _
  · simp

/-- The contribution from the b derivative is a second copy of the
preceding coefficient, by multiplication of the original relation by
the test functional of a-degree m+1 and b-degree one. -/
theorem edge_E (hf : T.Rel u N f) (i j m : ℕ) (hi : i < 2*N) (hj : j < 2*N) :
    τ (T.row u i j m 0 (T.E u f)) =
      if i < 2 then 0 else ((m+2 : ℕ) : ℝ) * τ (T.row u (i-2) j (m+1) 0 f) := by
  have eqn := recurrence h hf i j (m+1) 1 hi hj
  simp only [Nat.succ_ne_zero, if_false, Nat.reduceSub, Nat.add_sub_cancel] at eqn
  have da (s t : ℕ) : T.row u s t m 0 (T.D (.a u) f) =
      ((m+1 : ℕ) : ℝ) • T.row u s t (m+1) 0 f := by
    simp only [row, LinearMap.comp_apply, jet_zero, jet_apply_D, map_smul]
  have db (s t : ℕ) : T.row u s t m 0 (T.D (.b u) f) = T.row u s t m 1 f := by
    simp [row, jet_succ]
  rw [E, map_add, map_add, drop_p h, drop_q h, da, db, map_smul, smul_eq_mul, ← eqn]
  split
  · simp
  · push_cast
    ring

theorem select_E (hf : T.Rel u N f) {i : ℕ} (hi : i < N) :
    τ (T.select u N i (T.E u f)) =
      if i = 0 then 0 else ((N - (i-1) : ℕ) : ℝ) * τ (T.select u N (i-1) f) := by
  unfold select
  rw [edge_E h hf _ _ _ (by omega) (by omega)]
  split_ifs
  · rfl
  · omega
  · omega
  · rw [show N-1-i+2 = N-(i-1) by omega, show 2*i-2 = 2*(i-1) by omega,
      show N-1-i+1 = N-1-(i-1) by omega]

end SingFoli.Jet.Axes
