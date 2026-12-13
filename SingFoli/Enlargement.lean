import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# The coefficient extension in §6

We work over a commutative differential algebra. On the split frame of (6.4)
there is a useful choice of connection: put all nonzero structure functions
in the rows for e₁ and e₂. Antisymmetrization gives the desired bracket.
The two rows commute exactly when the mixed derivatives of each column agree.
This gives a proof on arbitrary sections, including the coefficient derivatives.

The input concerning the anchor is its action on coefficients and its
commutator formula. This file does not construct the sheaf of smooth functions.
-/

noncomputable section
namespace SingFoli.Enlargement

variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable {I : Type*}

/-- A coordinate vector in a free module. -/
def unitVec [DecidableEq I] (i : I) : I → R := Pi.single i 1

/-- Apply a derivation to each coefficient of a section. -/
def coeff (D : Derivation ℚ R R) (v : I → R) : I → R := fun i => D (v i)

@[simp] theorem coeff_unit [DecidableEq I] (D : Derivation ℚ R R) (i : I) :
    coeff D (unitVec i) = 0 := by
  funext j
  by_cases h : j = i
  · subst j
    simp [coeff, unitVec]
  · simp [coeff, unitVec, h]

@[simp] theorem coeff_sub (D : Derivation ℚ R R) (u v : I → R) :
    coeff D (u - v) = coeff D u - coeff D v := by
  funext j
  simp [coeff]

theorem coeff_smul (D : Derivation ℚ R R) (r : R) (u : I → R) :
    coeff D (r • u) = D r • u + r • coeff D u := by
  funext j
  simp only [coeff, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Derivation.leibniz]
  ring

variable [Fintype I]

/-- Extend a list of columns to an operator. -/
def columns (A : I → I → R) (v : I → R) : I → R := ∑ i, v i • A i

omit [Algebra ℚ R] in
@[simp] theorem columns_unit [DecidableEq I] (A : I → I → R) (i : I) :
    columns A (unitVec i) = A i := by
  unfold columns
  rw [Finset.sum_eq_single i]
  · simp [unitVec]
  · intro j _ hj
    simp [unitVec, hj]
  · simp

/-- Two distinguished frame indices and the two rows of the connection. -/
structure Table (I R : Type*) [CommRing R] [Algebra ℚ R] where
  ρ : (I → R) →ₗ[R] Derivation ℚ R R
  a : I
  b : I
  A : I → I → R
  B : I → I → R

namespace Table
variable (t : Table I R)

/-- The connection in the chosen frame, with the derivative part explicit. -/
def nabla (x y : I → R) : I → R :=
  coeff (t.ρ x) y + x t.a • columns t.A y + x t.b • columns t.B y

def bracket (x y : I → R) : I → R := t.nabla x y - t.nabla y x

@[simp] theorem nabla_unit [DecidableEq I] (x : I → R) (i : I) :
    t.nabla x (unitVec i) = x t.a • t.A i + x t.b • t.B i := by
  simp [nabla]

@[simp] theorem nabla_zero (x : I → R) : t.nabla x 0 = 0 := by
  funext j
  simp [nabla, coeff, columns]

theorem nabla_add (x y z : I → R) :
    t.nabla x (y + z) = t.nabla x y + t.nabla x z := by
  have h : coeff (t.ρ x) (y + z) = coeff (t.ρ x) y + coeff (t.ρ x) z := by
    funext i
    simp [coeff]
  simp only [nabla, columns, h, Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  abel

theorem add_nabla (x y z : I → R) :
    t.nabla (x + y) z = t.nabla x z + t.nabla y z := by
  funext i
  simp only [nabla, coeff, Pi.add_apply, Pi.smul_apply, map_add, Derivation.add_apply,
    add_smul]
  abel

theorem smul_nabla (x y : I → R) (r : R) :
    t.nabla (r • x) y = r • t.nabla x y := by
  funext i
  simp only [nabla, coeff, Pi.add_apply, Pi.smul_apply, map_smul, Derivation.smul_apply,
    smul_eq_mul]
  ring

theorem nabla_smul (x y : I → R) (r : R) :
    t.nabla x (r • y) = t.ρ x r • y + r • t.nabla x y := by
  have h (A : I → I → R) : columns A (r • y) = r • columns A y := by
    simp only [columns, Pi.smul_apply, Finset.smul_sum, smul_assoc]
  rw [nabla, coeff_smul, h, h, nabla]
  module

theorem skew (x y : I → R) : t.bracket x y = - t.bracket y x := by
  simp [bracket]

theorem bracket_add (x y z : I → R) :
    t.bracket x (y + z) = t.bracket x y + t.bracket x z := by
  simp only [bracket, nabla_add, add_nabla]
  abel

theorem leibniz (x y : I → R) (r : R) :
    t.bracket x (r • y) = r • t.bracket x y + t.ρ x r • y := by
  rw [bracket, nabla_smul, smul_nabla, bracket]
  module

/-- Compatibility of the anchor and bracket. -/
def Compatible : Prop := ∀ (x y : I → R) (f : R),
  t.ρ (t.bracket x y) f = t.ρ x (t.ρ y f) - t.ρ y (t.ρ x f)

/-- A passive coordinate records no connection correction. -/
def Passive (i : I) : Prop := (∀ j, t.A j i = 0) ∧ (∀ j, t.B j i = 0)

theorem passive_bracket (i : I) (hi : t.Passive i) (x y : I → R) :
    t.bracket x y i = t.ρ x (y i) - t.ρ y (x i) := by
  simp [bracket, nabla, columns, coeff, Finset.sum_apply, hi.1, hi.2]

/-- Equality of the two mixed derivatives, expressed on columns. -/
def Mixed (i : I) : Prop := ∃ U V W : I → R, ∀ x : I → R,
    t.nabla x (t.A i) = x t.a • U + x t.b • V ∧
    t.nabla x (t.B i) = x t.a • V + x t.b • W

variable [DecidableEq I]

theorem flat_unit (ha : t.Passive t.a) (hb : t.Passive t.b) (i : I)
    (hi : t.Mixed i) (x y : I → R) :
    t.nabla x (t.nabla y (unitVec i)) - t.nabla y (t.nabla x (unitVec i)) =
      t.nabla (t.bracket x y) (unitVec i) := by
  obtain ⟨U, V, W, h⟩ := hi
  simp only [nabla_unit, nabla_add, nabla_smul, (h x).1, (h x).2, (h y).1, (h y).2,
    t.passive_bracket _ ha, t.passive_bracket _ hb]
  module

/-- The curvature calculation on the frame suffices on all sections.
Compatibility cancels the second derivatives of the coefficient functions. -/
theorem flat (hc : t.Compatible) (ha : t.Passive t.a) (hb : t.Passive t.b)
    (hm : ∀ i, t.Mixed i) (x y z : I → R) :
    t.nabla x (t.nabla y z) - t.nabla y (t.nabla x z) = t.nabla (t.bracket x y) z := by
  induction z using Pi.single_induction with
  | zero => simp
  | add u v hu hv =>
    simp only [nabla_add]
    rw [← hu, ← hv]
    abel
  | single i r =>
    have hr : Pi.single i r = r • (unitVec i : I → R) := by
      funext j
      by_cases h : j = i
      · subst j
        simp [unitVec]
      · simp [unitVec, h]
    rw [hr]
    simp only [nabla_smul, nabla_add, hc x y r, ← t.flat_unit ha hb i (hm i) x y]
    module

/-- Jacobi for the antisymmetrized connection on arbitrary sections. -/
theorem jacobi (hc : t.Compatible) (ha : t.Passive t.a) (hb : t.Passive t.b)
    (hm : ∀ i, t.Mixed i) (x y z : I → R) :
    t.bracket x (t.bracket y z) + t.bracket y (t.bracket z x) +
      t.bracket z (t.bracket x y) = 0 := by
  have hs (u v w : I → R) : t.nabla u (t.bracket v w) =
      t.nabla u (t.nabla v w) - t.nabla u (t.nabla w v) := by
    apply eq_sub_iff_add_eq.mpr
    rw [← t.nabla_add, bracket, sub_add_cancel]
  have hh (u v w : I → R) : t.bracket u (t.bracket v w) =
      (t.nabla u (t.nabla v w) - t.nabla u (t.nabla w v)) -
      (t.nabla v (t.nabla w u) - t.nabla w (t.nabla v u)) := by
    rw [bracket, hs, ← t.flat hc ha hb hm v w u]
  rw [hh, hh, hh]
  abel

end Table

namespace Table
variable (t : Table I R)

private def PairOK (x y : I → R) : Prop := ∀ f : R,
  t.ρ (t.bracket x y) f = t.ρ x (t.ρ y f) - t.ρ y (t.ρ x f)

private theorem pair_swap (x y : I → R) (h : t.PairOK x y) : t.PairOK y x := by
  intro f
  rw [t.skew y x, map_neg, Derivation.neg_apply, h, neg_sub]

private theorem pair_extend [DecidableEq I] (x : I → R)
    (h : ∀ i, t.PairOK x (unitVec i)) (y : I → R) : t.PairOK x y := by
  induction y using Pi.single_induction with
  | zero =>
    intro f
    have hz : t.bracket x 0 = 0 := by simpa using t.leibniz x 0 0
    simp [hz]
  | add u v hu hv =>
    intro f
    simp only [bracket_add, map_add, Derivation.add_apply, hu f, hv f]
    abel
  | single i r =>
    have hr : Pi.single i r = r • (unitVec i : I → R) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [unitVec]
      · simp [unitVec, hj]
    intro f
    rw [hr]
    simp only [leibniz, map_add, map_smul, Derivation.add_apply, Derivation.smul_apply,
      smul_eq_mul, Derivation.leibniz, h i f]
    ring

/-- The anchor condition can be checked on the frame alone. -/
theorem compatible_of_frame [DecidableEq I] (h : ∀ i j (f : R),
    t.ρ (t.bracket (unitVec i) (unitVec j)) f =
      t.ρ (unitVec i) (t.ρ (unitVec j) f) - t.ρ (unitVec j) (t.ρ (unitVec i) f)) :
    t.Compatible := by
  intro x y
  exact t.pair_extend x (fun i => t.pair_swap _ _ (t.pair_extend _ (h i) x)) y

end Table

/-- We index the positive length N by n+1. The first eight indices are, in order,
e₁, e₂, T, U, A₁, B₁, A₂, B₂. -/
abbrev Frame (n : ℕ) := Fin 8 ⊕ Fin (n + 1)

theorem frame_card (n : ℕ) : Fintype.card (Frame n) = 8 + (n + 1) := by
  simp [Frame]

variable {n : ℕ}

def e₁ : Frame n := .inl 0
def e₂ : Frame n := .inl 1
def T : Frame n := .inl 2
def C (j : Fin (n + 1)) : Frame n := .inr j

/-- F, G are the two values in (5.4); Z stands for P₁ Q₂.
D₁, D₂ differentiate their coefficients. -/
structure Data (n : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R] where
  ρ : (Frame n → R) →ₗ[R] Derivation ℚ R R
  D₁ : Derivation ℚ R R
  D₂ : Derivation ℚ R R
  F : Frame n → R
  G : Frame n → R
  Z : Frame n → R

namespace Data
variable (d : Data n R)

/-- The old Jacobiator (5.5) and its successive derivatives along e₂. -/
def S : Frame n → R := coeff d.D₁ d.G - coeff d.D₂ d.F
def jet (k : ℕ) : Frame n → R := (coeff d.D₂)^[k] d.S

@[simp] theorem jet_zero : d.jet 0 = d.S := rfl

theorem jet_succ (k : ℕ) : d.jet (k+1) = coeff d.D₂ (d.jet k) := by
  rw [jet, Function.iterate_succ_apply', jet]

/-- The last step of the shift returns to the original kernel. -/
def nextCol (j : Fin (n + 1)) : Frame n → R :=
  if h : j.val + 1 < n + 1 then unitVec (C ⟨j.val+1, h⟩) else d.Z

/-- Equations (6.2) and (6.4) in the split frame. -/
def table : Table (Frame n) R where
  ρ := d.ρ
  a := e₁
  b := e₂
  A := fun i => match i with
    | .inl k => if k = 2 then d.F else 0
    | .inr j => - d.jet j.val
  B := fun i => match i with
    | .inl k => if k = 2 then d.G + unitVec (C 0) else 0
    | .inr j => d.nextCol j

/-- Support in the span of U, A₁, B₁, A₂, B₂. -/
def Vertical (v : Frame n → R) : Prop :=
  v e₁ = 0 ∧ v e₂ = 0 ∧ v T = 0 ∧ ∀ j, v (C j) = 0

/-- The other six anchors annihilate the coefficients. -/
def Invariant (v : Frame n → R) : Prop := ∀ x : Frame n → R,
  coeff (d.ρ x) v = x e₁ • coeff d.D₁ v + x e₂ • coeff d.D₂ v

/-- Hypotheses on the initial structure functions. The final equation is (6.1). -/
structure Inputs : Prop where
  vertF : Vertical d.F
  vertG : Vertical d.G
  vertZ : Vertical d.Z
  invF : d.Invariant d.F
  invG : d.Invariant d.G
  invZ : d.Invariant d.Z
  invJet : ∀ j : Fin (n + 1), d.Invariant (d.jet j.val)
  terminal : d.jet (n + 1) = -coeff d.D₁ d.Z

theorem vert_coeff {v : Frame n → R} (D : Derivation ℚ R R)
    (h : Vertical v) : Vertical (coeff D v) := by
  simp [Vertical, coeff, h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem vert_jet (h : d.Inputs) (k : ℕ) : Vertical (d.jet k) := by
  induction k with
  | zero =>
    have u := vert_coeff d.D₁ h.vertG
    have v := vert_coeff d.D₂ h.vertF
    simp [S, Vertical, u.1, u.2.1, u.2.2.1, u.2.2.2, v.1, v.2.1, v.2.2.1, v.2.2.2]
  | succ k ih =>
    rw [jet_succ]
    exact vert_coeff d.D₂ ih

private theorem passive_aux (h : d.Inputs) (i : Frame n) (hi : ∀ j, i ≠ C j)
    (hv : ∀ v : Frame n → R, Vertical v → v i = 0) : d.table.Passive i := by
  have he (j : Fin (n + 1)) : (unitVec (C j) : Frame n → R) i = 0 := by
    simp [unitVec, hi j]
  constructor
  · rintro (k|j)
    · simp only [table]
      split
      · exact hv _ h.vertF
      · rfl
    · simp [table, hv _ (d.vert_jet h j.val)]
  · rintro (k|j)
    · simp only [table]
      split
      · simp [hv _ h.vertG, he]
      · rfl
    · simp only [table, nextCol]
      split
      · exact he _
      · exact hv _ h.vertZ

theorem passive_one (h : d.Inputs) : d.table.Passive d.table.a :=
  d.passive_aux h e₁ (fun j => by simp [e₁, C]) (fun _ hv => hv.1)

theorem passive_two (h : d.Inputs) : d.table.Passive d.table.b :=
  d.passive_aux h e₂ (fun j => by simp [e₂, C]) (fun _ hv => hv.2.1)

theorem nabla_vert (v : Frame n → R) (hv : Vertical v) (h : d.Invariant v)
    (x : Frame n → R) :
    d.table.nabla x v = x e₁ • coeff d.D₁ v + x e₂ • coeff d.D₂ v := by
  have hzero (A : Frame n → Frame n → R) (ha : ∀ k : Fin 8, k ≠ 2 → A (.inl k) = 0) :
      columns A v = 0 := by
    refine Finset.sum_eq_zero ?_
    rintro (k|j) _
    · by_cases hk : k = 2
      · subst k
        rw [show v (.inl 2) = 0 from hv.2.2.1, zero_smul]
      · rw [ha k hk, smul_zero]
    · rw [show v (.inr j) = 0 from hv.2.2.2 j, zero_smul]
  rw [Table.nabla, hzero d.table.A (by intro k hk; simp [table, hk]),
    hzero d.table.B (by intro k hk; simp [table, hk]), smul_zero, smul_zero, add_zero, add_zero]
  exact h x

theorem nabla_C (j : Fin (n + 1)) (x : Frame n → R) :
    d.table.nabla x (unitVec (C j)) = x e₁ • (-d.jet j.val) + x e₂ • d.nextCol j := by
  rw [Table.nabla_unit]
  rfl

/-- For T the additional C₀ in the second row absorbs S, i.e. (6.3).
For Cⱼ the cancellation uses either the shift or the terminal identity. -/
theorem mixed (h : d.Inputs) (i : Frame n) : d.table.Mixed i := by
  rcases i with k|j
  · by_cases hk : k = 2
    · subst k
      refine ⟨coeff d.D₁ d.F, coeff d.D₂ d.F, coeff d.D₂ d.G + d.nextCol 0, ?_⟩
      intro x
      constructor
      · exact d.nabla_vert d.F h.vertF h.invF x
      · change d.table.nabla x (d.G + unitVec (C 0)) =
          x e₁ • coeff d.D₂ d.F + x e₂ • (coeff d.D₂ d.G + d.nextCol 0)
        rw [Table.nabla_add, d.nabla_vert d.G h.vertG h.invG, d.nabla_C]
        simp only [Fin.val_zero, jet_zero, S]
        module
    · refine ⟨0, 0, 0, ?_⟩
      intro x
      simp [table, hk]
  · have step : ∃ W : Frame n → R, ∀ x : Frame n → R,
        d.table.nabla x (d.nextCol j) = x e₁ • (-d.jet (j.val + 1)) + x e₂ • W := by
      unfold nextCol
      split
      · rename_i hj
        exact ⟨d.nextCol ⟨j.val+1, hj⟩, fun x => d.nabla_C _ x⟩
      · rename_i hj
        have he : j.val + 1 = n+1 := Nat.le_antisymm j.isLt (Nat.le_of_not_lt hj)
        refine ⟨coeff d.D₂ d.Z, ?_⟩
        intro x
        rw [he, h.terminal, neg_neg]
        exact d.nabla_vert d.Z h.vertZ h.invZ x
    obtain ⟨W, hW⟩ := step
    refine ⟨-coeff d.D₁ (d.jet j.val), -d.jet (j.val + 1), W, ?_⟩
    intro x
    refine ⟨?_, hW x⟩
    change d.table.nabla x (-d.jet j.val) =
      x e₁ • (-coeff d.D₁ (d.jet j.val)) + x e₂ • (-d.jet (j.val + 1))
    have hneg := d.table.nabla_add x (-d.jet j.val) (d.jet j.val)
    rw [neg_add_cancel, Table.nabla_zero, d.nabla_vert _ (d.vert_jet h _) (h.invJet j)] at hneg
    rw [jet_succ, eq_neg_of_add_eq_zero_left hneg.symm]
    module

theorem flat (h : d.Inputs) (hc : d.table.Compatible) (x y z : Frame n → R) :
    d.table.nabla x (d.table.nabla y z) - d.table.nabla y (d.table.nabla x z) =
      d.table.nabla (d.table.bracket x y) z :=
  d.table.flat hc (d.passive_one h) (d.passive_two h) (d.mixed h) x y z

theorem jacobi (h : d.Inputs) (hc : d.table.Compatible) (x y z : Frame n → R) :
    d.table.bracket x (d.table.bracket y z) + d.table.bracket y (d.table.bracket z x) +
      d.table.bracket z (d.table.bracket x y) = 0 :=
  d.table.jacobi hc (d.passive_one h) (d.passive_two h) (d.mixed h) x y z

end Data

namespace Data
variable (d : Data n R)

/-- On the old frame the only commutators are those of (5.4).
The new columns, the jets of S and the terminal value have zero anchor. -/
structure AnchorInputs : Prop where
  zeroC : ∀ j, d.ρ (unitVec (C j)) = 0
  zeroJet : ∀ j : Fin (n + 1), d.ρ (d.jet j.val) = 0
  zeroZ : d.ρ d.Z = 0
  comm : ∀ i j (f : R),
    d.ρ (unitVec i) (d.ρ (unitVec j) f) - d.ρ (unitVec j) (d.ρ (unitVec i) f) =
      (unitVec i e₁ * unitVec j T - unitVec j e₁ * unitVec i T) * d.ρ d.F f +
      (unitVec i e₂ * unitVec j T - unitVec j e₂ * unitVec i T) * d.ρ d.G f

theorem compatible (h : d.AnchorInputs) : d.table.Compatible := by
  have hA (j : Frame n) : d.ρ (d.table.A j) = unitVec (R:=R) j T • d.ρ d.F := by
    rcases j with k|j
    · by_cases hk : k = 2
      · subst k
        simp [table, unitVec, T]
      · simp [table, unitVec, T, hk, Ne.symm hk]
    · simp [table, h.zeroJet j, unitVec, T]
  have hB (j : Frame n) : d.ρ (d.table.B j) = unitVec (R:=R) j T • d.ρ d.G := by
    rcases j with k|j
    · by_cases hk : k = 2
      · subst k
        simp [table, unitVec, T]
        exact h.zeroC 0
      · simp [table, unitVec, T, hk, Ne.symm hk]
    · change d.ρ (d.nextCol j) = _
      unfold nextCol
      split
      · rw [h.zeroC]
        simp [unitVec, T]
      · rw [h.zeroZ]
        simp [unitVec, T]
  apply d.table.compatible_of_frame
  intro i j f
  rw [Table.bracket, Table.nabla_unit, Table.nabla_unit]
  change d.ρ (unitVec (R:=R) i e₁ • d.table.A j + unitVec (R:=R) i e₂ • d.table.B j -
    (unitVec (R:=R) j e₁ • d.table.A i + unitVec (R:=R) j e₂ • d.table.B i)) f =
      d.ρ (unitVec i) (d.ρ (unitVec j) f) - d.ρ (unitVec j) (d.ρ (unitVec i) f)
  rw [h.comm]
  simp only [map_add, map_sub, map_smul, hA, hB, Derivation.add_apply, Derivation.sub_apply,
    Derivation.smul_apply, smul_eq_mul]
  ring

/-- The anchors of the enlarged and original free modules have the same range. -/
theorem same_image (h : d.AnchorInputs) :
    Set.range d.ρ = Set.range (fun v : Fin 8 → R => d.ρ (Sum.elim v (fun _ => 0))) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, rfl⟩
    refine ⟨fun k => v (.inl k), ?_⟩
    have hz : ∀ w : Frame n → R, d.ρ (Sum.elim (fun k => w (.inl k)) (fun _ => 0)) = d.ρ w := by
      intro w
      induction w using Pi.single_induction with
      | zero =>
        have hz : (Sum.elim (fun _ : Fin 8 => (0 : R)) (fun _ : Fin (n+1) => 0)) = 0 := by
          funext i
          cases i <;> rfl
        exact congrArg d.ρ hz
      | add a b ha hb =>
        have add : Sum.elim (fun k => (a+b) (.inl k)) (fun _ : Fin (n+1) => 0) =
            Sum.elim (fun k => a (.inl k)) (fun _ => 0) +
            Sum.elim (fun k => b (.inl k)) (fun _ => 0) := by
          funext i
          cases i <;> simp
        rw [add, map_add, ha, hb, map_add]
      | single i r =>
        rcases i with k|j
        · apply congrArg d.ρ
          funext i
          cases i <;> simp
        · have hsingle : Pi.single (.inr j : Frame n) r = r • (unitVec (C j) : Frame n → R) := by
            funext i
            by_cases hi : i = C j
            · subst i
              simp [C, unitVec]
            · simp [unitVec, C, show i ≠ .inr j from hi]
          have hzero : Sum.elim (fun k => (Pi.single (.inr j : Frame n) r : Frame n → R) (.inl k))
              (fun _ : Fin (n+1) => (0 : R)) = 0 := by
            funext i
            cases i <;> simp
          rw [hzero, hsingle, map_zero, map_smul, h.zeroC, smul_zero]
    exact hz v
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, rfl⟩

end Data
omit [Fintype I] in
theorem iter_sub (D : Derivation ℚ R R) (v w : I → R) (k : ℕ) :
    (coeff D)^[k] (v - w) = (coeff D)^[k] v - (coeff D)^[k] w := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, coeff_sub]

omit [Fintype I] in
theorem iter_static_vec (D : Derivation ℚ R R) (v : I → R) (hv : coeff D v = 0)
    (a : R) (k : ℕ) : (coeff D)^[k] (a • v) = D^[k] a • v := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, coeff_smul, hv, smul_zero, add_zero]

omit [Fintype I] in
theorem iter_static_factor (D : Derivation ℚ R R) (v : I → R) (a : R) (ha : D a = 0)
    (k : ℕ) : (coeff D)^[k] (a • v) = a • (coeff D)^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, coeff_smul, ha, zero_smul, zero_add]

end SingFoli.Enlargement
