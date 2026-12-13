import SingFoli.Coefficients
import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Tactic.Abel

/-!
# The obstruction in the monomial case of Theorem 4.1

We use coefficient elimination instead of choosing a splitting of the filtered
exterior algebra. If a primitive exists, a triangular change by a coboundary
normalizes its X-component. Descending induction on the total polynomial degree
then annihilates every coefficient of weight greater than two. The constant
term of the equation on (X,Y,Z) is impossible.
-/

noncomputable section
namespace SingFoli.Koszul

open LieModule

variable {K H : Type*} [Field K] [LieRing H] [LieAlgebra K H]

private theorem step {m : ℕ} {v : H} (hv : v ∈ lowerCentralSeries K H H m) (x : H) :
    ⁅x,v⁆ ∈ lowerCentralSeries K H H (m+1) := by
  rw [lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hv

/-- Index m represents the term γ_(m+1) of the lower central series. -/
theorem bracket_weight {m n : ℕ} {v w : H} (hv : v ∈ lowerCentralSeries K H H m)
    (hw : w ∈ lowerCentralSeries K H H n) :
    ⁅v,w⁆ ∈ lowerCentralSeries K H H (m+n+1) := by
  induction m generalizing v w n with
  | zero => simpa using step hw v
  | succ m ih =>
    rw [lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span] at hv
    refine Submodule.span_induction (p := fun x _ =>
      ⁅x,w⁆ ∈ lowerCentralSeries K H H (m+1+n+1)) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x,y,rfl⟩
      rw [lie_lie (x : H) (y : H) w]
      apply (lowerCentralSeries K H H (m+1+n+1)).sub_mem
      · simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          step (ih y.property hw) (x : H)
      · simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ih y.property (step hw (x : H))
    · simp
    · intro a b _ _ ha hb
      rw [add_lie]
      exact (lowerCentralSeries K H H (m+1+n+1)).add_mem ha hb
    · intro r v _ h
      rw [smul_lie]
      exact (lowerCentralSeries K H H (m+1+n+1)).smul_mem r h

/-- The two distinguished directions, and the annihilation of brackets. -/
structure Directions (a b : H →ₗ[K] K) (X Y : H) : Prop where
  ax : a X = 1
  ay : a Y = 0
  bx : b X = 0
  by' : b Y = 1
  aLie : ∀ v w : H, a ⁅v,w⁆ = 0
  bLie : ∀ v w : H, b ⁅v,w⁆ = 0

variable {a b t : H →ₗ[K] K} {X Y : H} {N : ℕ}

private def Null (a b : H →ₗ[K] K) (v : H) := a v = 0 ∧ b v = 0

private theorem Directions.nullLie (D : Directions a b X Y) (v w : H) :
    Null a b ⁅v,w⁆ := ⟨D.aLie v w, D.bLie v w⟩

private abbrev Coeff (K H : Type*) [Field K] [AddCommGroup H] [Module K H] :=
  ℕ → ℕ → H →ₗ[K] H →ₗ[K] K

private abbrev One (K H : Type*) [Field K] [AddCommGroup H] [Module K H] :=
  ℕ → ℕ → H →ₗ[K] K

variable (u : Coeff K H)

/-- Compute the correction one-form from high to low first index. -/
private def aux (X : H) (j : ℕ) : ℕ → ℕ → H →ₗ[K] K
  | 0, _ => 0
  | k+1, i => u (i+1) j X + (aux X j k (i+1)).comp (LieModule.toEnd K H H X)

private def gauge (N : ℕ) (X : H) (i j : ℕ) : H →ₗ[K] K :=
  aux u X j (N-i) i

variable (f : One K H)

private def P (X : H) (i j : ℕ) (v : H) :=
  u i j X v + f i j ⁅X,v⁆ - (if i = 0 then 0 else f (i-1) j v)

private def Q (Y : H) (i j : ℕ) (v : H) :=
  u i j Y v + f i j ⁅Y,v⁆ - (if j = 0 then 0 else f i (j-1) v)

private def R (i j : ℕ) (v w : H) :=
  u i j v w + f i j ⁅v,w⁆

private theorem normalized (X : H) {i : ℕ} (hi : i < N) (j : ℕ) (v : H) :
    P u (gauge u N X) X (i+1) j v = 0 := by
  simp only [P, gauge, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  rw [show N-i = N-(i+1)+1 by omega, aux]
  exact sub_self _

private structure Solves (N : ℕ) (a b t : H →ₗ[K] K) (u : Coeff K H) : Prop where
  skew : ∀ i j x y, u i j x y = -u i j y x
  eqn : ∀ i j, i < N → j < N → ∀ x y z,
    differential a b u i j x y z = if i = 0 ∧ j = 0 then volume a b t x y z else 0

variable {u} (D : Directions a b X Y) (S : Solves N a b t u)

include D S in
private theorem rX {i j : ℕ} (hi : i+1 < N) (hj : j < N) {v w : H}
    (hv : Null a b v) (hw : Null a b w) :
    R u f i j v w = R u f (i+1) j ⁅X,v⁆ w + R u f (i+1) j v ⁅X,w⁆ -
      P u f X (i+1) j ⁅v,w⁆ := by
  have h := S.eqn _ _ hi hj X v w
  simp only [differential, action, D.ax, D.bx, hv.1, hv.2, hw.1, hw.2,
    zero_mul, one_mul, Nat.succ_ne_zero, if_false, false_and, Nat.add_sub_cancel,
    add_zero, ← lie_skew w X, map_neg, LinearMap.neg_apply,
    S.skew (i+1) j ⁅v,w⁆ X, S.skew (i+1) j ⁅X,w⁆ v] at h
  simp only [R, P, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, leibniz_lie X v w,
    map_add]
  apply sub_eq_zero.mp
  convert h using 1
  abel

include D S in
private theorem rY {i j : ℕ} (hi : i < N) (hj : j+1 < N) {v w : H}
    (hv : Null a b v) (hw : Null a b w) :
    R u f i j v w = R u f i (j+1) ⁅Y,v⁆ w + R u f i (j+1) v ⁅Y,w⁆ -
      Q u f Y i (j+1) ⁅v,w⁆ := by
  have h := S.eqn _ _ hi hj Y v w
  simp only [differential, action, D.ay, D.by', hv.1, hv.2, hw.1, hw.2,
    zero_mul, one_mul, Nat.succ_ne_zero, if_false, and_false, Nat.add_sub_cancel,
    add_zero, zero_add, ← lie_skew w Y, map_neg, LinearMap.neg_apply,
    S.skew i (j+1) ⁅v,w⁆ Y, S.skew i (j+1) ⁅Y,w⁆ v] at h
  simp only [R, Q, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, leibniz_lie Y v w,
    map_add]
  apply sub_eq_zero.mp
  convert h using 1
  abel

include D S in
private theorem xy {i j : ℕ} (hi : i < N) (hj : j < N) {v : H} (hv : Null a b v) :
    (if i = 0 then 0 else Q u f Y (i-1) j v) -
    (if j = 0 then 0 else P u f X i (j-1) v) -
    R u f i j ⁅X,Y⁆ v + P u f X i j ⁅Y,v⁆ - Q u f Y i j ⁅X,v⁆ =
    if i = 0 ∧ j = 0 then t v else 0 := by
  have h := S.eqn _ _ hi hj X Y v
  simp only [differential, action, volume, D.ax, D.ay, D.bx, D.by', hv.1, hv.2,
    zero_mul, one_mul, add_zero, zero_add, sub_zero, ← lie_skew v X, map_neg,
    LinearMap.neg_apply, S.skew i (j-1) v X, S.skew i j ⁅Y,v⁆ X, S.skew i j ⁅X,v⁆ Y] at h
  simp only [R, P, Q, lie_lie X Y v, map_sub]
  split_ifs at * <;> first | (convert h using 1 <;> abel) | grind

private theorem zeroDeep (h : lowerCentralSeries K H H N = ⊥) {m : ℕ} {v : H}
    (hv : v ∈ lowerCentralSeries K H H m) (hm : N ≤ m) : v = 0 := by
  have h' := antitone_lowerCentralSeries K H H hm hv
  rw [h] at h'
  exact (LieSubmodule.mem_bot _).mp h'

/-- The three components of the weight estimate. -/
private structure Low (a b : H →ₗ[K] K) (X Y : H) (u : Coeff K H) (f : One K H)
    (i j : ℕ) : Prop where
  rr : ∀ {m n : ℕ} {v w : H}, Null a b v → Null a b w →
    v ∈ lowerCentralSeries K H H m → w ∈ lowerCentralSeries K H H n →
    i+j < m+n → R u f i j v w = 0
  qq : ∀ {m : ℕ} {v : H}, Null a b v → v ∈ lowerCentralSeries K H H m →
    i+j < m → Q u f Y i j v = 0
  pp : ∀ {m : ℕ} {v : H}, Null a b v → v ∈ lowerCentralSeries K H H m →
    i+j < m → P u f X i j v = 0

include D S in
private theorem descend (h : lowerCentralSeries K H H N = ⊥)
    (nf : ∀ i, i < N → ∀ j v, P u f X (i+1) j v = 0)
    (i j : ℕ) (hi : i < N) (hj : j < N) :
    Low a b X Y u f i j := by
  have ck : ⁅X,Y⁆ ∈ lowerCentralSeries K H H (0+1) :=
    step (by rw [lowerCentralSeries_zero]; exact LieSubmodule.mem_top Y) X
  suffices main : ∀ d i j : ℕ, i < N → j < N → 2*N ≤ d+i+j → Low a b X Y u f i j from
    main (2*N) i j hi hj (by omega)
  intro d
  induction d with
  | zero => intro i j hi hj hd; omega
  | succ d ih =>
    intro i j hi hj hd
    constructor
    · intro m n v w hv hw vm wn mn
      by_cases h₁ : i+1 < N
      · have L := ih (i+1) j h₁ hj (by omega)
        rw [rX f D S h₁ hj hv hw,
          L.rr (D.nullLie X v) hw (step vm X) wn (by omega),
          L.rr hv (D.nullLie X w) vm (step wn X) (by omega), nf i hi]
        simp
      by_cases h₂ : j+1 < N
      · have L := ih i (j+1) hi h₂ (by omega)
        rw [rY f D S hi h₂ hv hw,
          L.rr (D.nullLie Y v) hw (step vm Y) wn (by omega),
          L.rr hv (D.nullLie Y w) vm (step wn Y) (by omega),
          L.qq (D.nullLie v w) (bracket_weight vm wn) (by omega)]
        simp
      rcases (show N ≤ m ∨ N ≤ n by omega) with hm | hn
      · simp [R, zeroDeep h vm hm]
      · simp [R, zeroDeep h wn hn]
    · intro m v hv vm hm
      by_cases h₁ : i+1 < N
      · have L := ih (i+1) j h₁ hj (by omega)
        have e := xy f D S h₁ hj hv
        rw [L.rr (D.nullLie X Y) hv ck vm (by omega), L.qq (D.nullLie X v)
          (step vm X) (by omega), nf i hi, nf i hi] at e
        simpa using e
      simp [Q, zeroDeep h vm (by omega)]
    · intro m v hv vm hm
      cases i with
      | succ i => exact nf i (by omega) j v
      | zero =>
        by_cases h₂ : j+1 < N
        · have L := ih 0 (j+1) hi h₂ (by omega)
          have e := xy f D S hi h₂ hv
          rw [L.rr (D.nullLie X Y) hv ck vm (by omega), L.qq (D.nullLie X v)
            (step vm X) (by omega), L.pp (D.nullLie Y v) (step vm Y) (by omega)] at e
          simpa using e
        simp [P, zeroDeep h vm (by omega)]

/-- In the monomial case even the vanishing of γ_(N+1) alone contradicts exactness.
No finite-dimensionality is needed at this step. -/
theorem nonzero_series (hN : 0 < N) (dirs : Directions a b X Y)
    (Z : H) (az : a Z = 0) (bz : b Z = 0) (tz : t Z = 1) (ex : Exact N a b t) :
    lowerCentralSeries K H H N ≠ ⊥ := by
  rintro h
  obtain ⟨u,sk,eqn⟩ := ex
  have S : Solves N a b t u := ⟨sk,eqn⟩
  have zv : Z ∈ lowerCentralSeries K H H 0 := LieSubmodule.mem_top Z
  have yv : Y ∈ lowerCentralSeries K H H 0 := LieSubmodule.mem_top Y
  have nz : Null a b Z := ⟨az,bz⟩
  have L := descend (gauge u N X) dirs S h (fun _ hi => normalized u X hi) 0 0 hN hN
  have e := xy (gauge u N X) dirs S hN hN nz
  rw [L.rr (dirs.nullLie X Y) nz (step yv X) zv (by decide),
    L.pp (dirs.nullLie Y Z) (step zv Y) (by decide),
    L.qq (dirs.nullLie X Z) (step zv X) (by decide), tz] at e
  simp at e

end SingFoli.Koszul
