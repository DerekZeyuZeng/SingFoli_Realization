import SingFoli.Enlargement
import SingFoli.Anchors

/-!
# The polynomial bracket of rank 8 + N

This specializes the general criterion in `Enlargement` to the eleven-variable
polynomial ring and the eight anchors of `Anchors`. The hypotheses of the
criterion, including (6.1) and all frame commutators, are verified here.
The remaining step to a smooth Lie algebroid is outside this module.
-/

noncomputable section
namespace SingFoli.Enlargement.PolynomialModel

open SingFoli.Anchors
open MvPolynomial (pderiv)

/-- The five vertical coefficients inserted into the full frame. -/
def put {n : ℕ} (w : Section) : Frame n → R
  | .inl k => match k.val with
    | 3 => w .u
    | 4 => w (.a false)
    | 5 => w (.b false)
    | 6 => w (.a true)
    | 7 => w (.b true)
    | _ => 0
  | .inr _ => 0

def project {n : ℕ} (u : Frame n → R) : Section
  | .u => u (.inl 3)
  | .a false => u (.inl 4)
  | .b false => u (.inl 5)
  | .a true => u (.inl 6)
  | .b true => u (.inl 7)

variable {n : ℕ}

theorem put_vert (v : Section) : Data.Vertical (put (n:=n) v) :=
  ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem project_put (v : Section) : project (put (n:=n) v) = v := by
  funext i
  cases i with
  | u => rfl
  | a i => cases i <;> rfl
  | b i => cases i <;> rfl

theorem put_sub (v w : Section) : put (n:=n) (v - w) = put v - put w := by
  funext i
  rcases i with k | j
  · simp only [put, Pi.sub_apply]
    split <;> simp
  · simp [put]

theorem put_neg (v : Section) : put (n:=n) (-v) = -put v := by
  funext i
  rcases i with k | j
  · simp only [put, Pi.neg_apply]
    split <;> simp
  · simp [put]

theorem coeff_put (X : VF) (v : Section) :
    coeff X (put (n:=n) v) = put (coeff X v) := by
  funext i
  rcases i with k | j
  · simp only [put, coeff]
    split <;> simp
  · simp [put, coeff]

/-- Polynomial anchor (5.3), extended by zero on the new frame elements. -/
def expanded (n : ℕ) : (Frame n → R) →ₗ[R] VF where
  toFun x := x e₁ • E false + x e₂ • E true + x Enlargement.T • Anchors.T (n+1) +
    anchor (n+1) (project x)
  map_add' x y := by
    have hp : project (x+y) = project x + project y := by
      funext i
      cases i with
      | u => rfl
      | a i => cases i <;> rfl
      | b i => cases i <;> rfl
    simp only [hp, Pi.add_apply, add_smul, map_add]
    abel
  map_smul' c x := by
    have hp : project (c • x) = c • project x := by
      funext i
      cases i with
      | u => rfl
      | a i => cases i <;> rfl
      | b i => cases i <;> rfl
    simp [hp, mul_smul, smul_add]

theorem expanded_put (v : Section) : expanded n (put v) = anchor (n+1) v := by
  have h := put_vert (n:=n) v
  change put (n:=n) v e₁ • E false + put (n:=n) v e₂ • E true + put (n:=n) v Enlargement.T • Anchors.T (n+1) +
    anchor (n+1) (project (put (n:=n) v)) = _
  rw [h.1, h.2.1, h.2.2.1, project_put]
  simp

/-- The polynomial Q₂ in (6.1). -/
def Q (N : ℕ) : Section :=
  (N.factorial : R) • (q true ^ N • basis (.a true) - p true ^ N • basis (.b true))

def data (n : ℕ) : Data n R where
  ρ := expanded n
  D₁ := E false
  D₂ := E true
  F := put (bracket₁ (n+1))
  G := put (bracket₂ (n+1))
  Z := put (w false (n+1) • Q (n+1))

theorem jacobiator_put (hN : Even (n+1)) : (data n).S = put (S (n+1)) := by
  change coeff (E false) (put (bracket₂ (n+1))) - coeff (E true) (put (bracket₁ (n+1))) = _
  rw [coeff_put, coeff_put, ← put_sub]
  exact congrArg put (jacobiator hN)

theorem jet_put (hN : Even (n+1)) (k : ℕ) :
    (data n).jet k = put ((coeff (E true))^[k] (S (n+1))) := by
  induction k with
  | zero => exact jacobiator_put hN
  | succ k ih =>
    rw [Data.jet_succ, ih, coeff_put, Function.iterate_succ_apply']
    rfl

theorem coeff_basis (X : VF) (i : Vertical) : coeff X (basis i) = 0 :=
  coeff_unit X i

theorem iter_rel (N : ℕ) : (coeff (E true))^[N] (rel true N) = Q N := by
  rw [rel, iter_sub, iter_static_vec _ _ (coeff_basis _ _),
    iter_static_vec _ _ (coeff_basis _ _), Polynomial.iterate_pow _ (E_b true) (E_q true true),
    Polynomial.iterate_pow _ (E_a true) (E_p true true), Q, smul_sub, smul_smul, smul_smul]

theorem coeff_rel (i j : Bool) (h : i ≠ j) (N : ℕ) :
    coeff (E i) (rel j N) = 0 := by
  simp [rel, coeff_smul, coeff_basis, E_a_ne h, E_b_ne h]

theorem coeff_Q (N : ℕ) : coeff (E false) (Q N) = 0 := by
  simp [Q, coeff_smul, coeff_basis, E_q, E_p]

theorem iter_S (N : ℕ) :
    (coeff (E true))^[N] (S N) = -(v false N • Q N) := by
  have hV : (E true)^[N] (v true N) = 0 :=
    Polynomial.iterate_V _ (E_p true true) (E_q true true) (E_a true) (E_b true) N
  have hv := E_v_ne N (by decide : true ≠ false)
  rw [S, ← smul_smul, iter_sub, iter_sub, iter_static_factor _ _ _ hv,
    iter_static_vec _ _ (coeff_basis _ _), iter_static_factor _ _ _ hv, iter_rel,
    iter_static_vec _ _ (coeff_rel _ _ (by decide : true ≠ false) _), hV]
  simp

/-- The terminal identity (6.1) follows from the derivatives of V₂ and R₂. -/
theorem terminal (hN : Even (n+1)) :
    (data n).jet (n+1) = -coeff (data n).D₁ (data n).Z := by
  rw [jet_put hN, iter_S]
  change _ = -coeff (E false) (put (w false (n+1) • Q (n+1)))
  rw [coeff_put, coeff_smul, coeff_Q, E_w _ hN, smul_zero, add_zero, put_neg]

/-- A derivative in a spectator coordinate (z, s₁ or s₂). -/
structure Auxiliary (X : VF) : Prop where
  px : ∀ i, X (p i) = 0
  qy : ∀ i, X (q i) = 0
  aa : ∀ i, X (MvPolynomial.X (.a i)) = 0
  bb : ∀ i, X (MvPolynomial.X (.b i)) = 0
  comm : ⁅E true, X⁆ = 0

theorem aux_z : Auxiliary ((pderiv Coord.z : VF)) := by
  constructor <;> simp [p, q, Pi.single_apply, E_comm_z]

theorem aux_s (i : Bool) : Auxiliary ((pderiv (Coord.s i) : VF)) := by
  constructor <;> simp [p, q, Pi.single_apply, E_comm_s]

variable {X : VF}

theorem Auxiliary.pot (h : Auxiliary X) (i : Bool) (N : ℕ) : X (w i N) = 0 :=
  Polynomial.E_P_of_const X (h.px i) (h.qy i) (h.aa i) (h.bb i) N

theorem Auxiliary.val (h : Auxiliary X) (i : Bool) (N : ℕ) : X (v i N) = 0 :=
  Polynomial.E_V_of_const X (h.px i) (h.qy i) (h.aa i) (h.bb i) N

theorem Auxiliary.rel (h : Auxiliary X) (i : Bool) (N : ℕ) : coeff X (Anchors.rel i N) = 0 := by
  simp [Anchors.rel, coeff_smul, coeff_basis, h.aa, h.bb]

theorem Auxiliary.jet (h : Auxiliary X) (N k : ℕ) :
    coeff X ((coeff (E true))^[k] (S N)) = 0 := by
  induction k with
  | zero =>
    simp [S, coeff_smul, coeff_basis, h.val, h.rel]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    funext a
    have hi := congrFun ih a
    have hh := Derivation.congr_fun h.comm (((coeff (E true))^[k] (S N)) a)
    rw [Derivation.commutator_apply, Derivation.zero_apply] at hh
    change X (E true (((coeff (E true))^[k] (S N)) a)) = 0
    rw [← sub_eq_zero.mp hh]
    change X (((coeff (E true))^[k] (S N)) a) = 0 at hi
    rw [hi, map_zero]

theorem invariant (u : Section) (hu : ∀ X : VF, Auxiliary X → coeff X u = 0) :
    (data n).Invariant (put u) := by
  intro x
  funext i
  have hz : (pderiv Coord.z : VF) (put u i) = 0 := by
    have h := coeff_put (n:=n) ((pderiv Coord.z : VF)) u
    rw [hu _ aux_z] at h
    change coeff ((pderiv Coord.z : VF)) (put u) i = 0
    rw [h]
    rcases i with k|j
    · simp only [put]
      split <;> rfl
    · rfl
  have hs (b : Bool) : (pderiv (Coord.s b) : VF) (put u i) = 0 := by
    have h := coeff_put (n:=n) ((pderiv (Coord.s b) : VF)) u
    rw [hu _ (aux_s b)] at h
    change coeff ((pderiv (Coord.s b) : VF)) (put u) i = 0
    rw [h]
    rcases i with k|j
    · simp only [put]
      split <;> rfl
    · rfl
  simp [data, coeff, expanded, anchor, Anchors.T, Anchors.U, A, B, hz, hs]

theorem inputs (hN : Even (n+1)) : (data n).Inputs where
  vertF := put_vert _
  vertG := put_vert _
  vertZ := put_vert _
  invF := by
    apply invariant (bracket₁ (n+1))
    intro X h
    simp [bracket₁, coeff_smul, h.pot, h.rel]
  invG := by
    apply invariant (bracket₂ (n+1))
    intro X h
    simp [bracket₂, coeff_smul, coeff_basis, h.pot, h.val, h.rel]
  invZ := by
    apply invariant (w false (n+1) • Q (n+1))
    intro X h
    simp [Q, coeff_smul, coeff_basis, h.pot, h.qy, h.px]
  invJet := by
    intro j
    rw [jet_put hN]
    exact invariant _ (fun _ h => h.jet _ _)
  terminal := terminal hN

theorem anchor_Q (N : ℕ) : anchor N (Q N) = 0 := by
  simp only [Q, map_sub, map_smul, anchor_basis_A, anchor_basis_B, A, B, smul_smul]
  rw [mul_comm, sub_self, smul_zero]

theorem anchor_deriv (N : ℕ) (u : Section) :
    anchor N (coeff (E true) u) = ⁅E true, anchor N u⁆ := by
  simp [anchor, coeff, lie_add_vf, lie_scale, E_comm_U, E_comm_A, E_comm_B]

theorem anchor_jet (hN : Even (n+1)) (k : ℕ) :
    expanded n ((data n).jet k) = 0 := by
  rw [jet_put hN, expanded_put]
  induction k with
  | zero => exact anchor_S _
  | succ k ih =>
    rw [Function.iterate_succ_apply', anchor_deriv, ih]
    apply Derivation.ext
    intro f
    simp [Derivation.commutator_apply]

theorem anchor_C (j : Fin (n + 1)) : expanded n (unitVec (C j)) = 0 := by
  simp [expanded, anchor, project, unitVec, C, e₁, e₂, Enlargement.T, Pi.single_apply]

theorem anchor_e₁ : expanded n (unitVec e₁) = E false := by
  simp [expanded, anchor, project, unitVec, e₁, e₂, Enlargement.T, Pi.single_apply]

theorem anchor_e₂ : expanded n (unitVec e₂) = E true := by
  simp [expanded, anchor, project, unitVec, e₁, e₂, Enlargement.T, Pi.single_apply]

theorem anchor_T : expanded n (unitVec Enlargement.T) = Anchors.T (n+1) := by
  simp [expanded, anchor, project, unitVec, e₁, e₂, Enlargement.T, Pi.single_apply]

theorem anchor_U : expanded n (unitVec (.inl 3)) = U := by
  simp [expanded, anchor, project, unitVec, e₁, e₂, Enlargement.T, Pi.single_apply]

theorem anchor_A₁ : expanded n (unitVec (.inl 4)) = A false (n+1) := by
  simp [expanded, anchor, project, unitVec, e₁, e₂, Enlargement.T, Pi.single_apply]

theorem anchor_B₁ : expanded n (unitVec (.inl 5)) = B false (n+1) := by
  simp [expanded, anchor, project, unitVec, e₁, e₂, Enlargement.T, Pi.single_apply]

theorem anchor_A₂ : expanded n (unitVec (.inl 6)) = A true (n+1) := by
  simp [expanded, anchor, project, unitVec, e₁, e₂, Enlargement.T, Pi.single_apply]

theorem anchor_B₂ : expanded n (unitVec (.inl 7)) = B true (n+1) := by
  simp [expanded, anchor, project, unitVec, e₁, e₂, Enlargement.T, Pi.single_apply]

def FrameEq (n : ℕ) (i j : Frame n) : Prop :=
    ⁅expanded n (unitVec i), expanded n (unitVec j)⁆ =
      ((unitVec (R:=R) i e₁ * unitVec j Enlargement.T -
        unitVec j e₁ * unitVec i Enlargement.T) • anchor (n+1) (bracket₁ (n+1))) +
      ((unitVec (R:=R) i e₂ * unitVec j Enlargement.T -
        unitVec j e₂ * unitVec i Enlargement.T) • anchor (n+1) (bracket₂ (n+1)))

theorem FrameEq.symm {i j : Frame n} (h : FrameEq n i j) : FrameEq n j i := by
  unfold FrameEq at *
  rw [← lie_skew, h]
  apply Derivation.ext
  intro f
  simp only [Derivation.neg_apply, Derivation.smul_apply, Derivation.add_apply, smul_eq_mul]
  ring

theorem frame_eq_C (j : Fin (n+1)) (i : Frame n) : FrameEq n (C j) i := by
  unfold FrameEq
  rw [anchor_C]
  apply Derivation.ext
  intro f
  simp [unitVec, C, e₁, e₂, Enlargement.T, Derivation.commutator_apply]

set_option maxHeartbeats 1500000 in
theorem frame_eq_ordered (hN : Even (n+1)) (i j : Fin 8) (h : i ≤ j) :
    FrameEq n (.inl i) (.inl j) := by
  have he1 : expanded n (unitVec (.inl 0)) = E false := anchor_e₁
  have he2 : expanded n (unitVec (.inl 1)) = E true := anchor_e₂
  have ht : expanded n (unitVec (.inl 2)) = Anchors.T (n+1) := anchor_T
  have eight : ∀ k : Fin 8, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
    decide
  have hBA : ⁅B false (n+1), A true (n+1)⁆ = 0 := by rw [← lie_skew, A_comm_B, neg_zero]
  unfold FrameEq
  rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases eight j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    try exact False.elim (by revert h; decide)
  all_goals
    simp only [he1, he2, ht, anchor_U, anchor_A₁, anchor_A₂,
      anchor_B₁, anchor_B₂, lie_self, E_comm_E, E_comm_U, E_comm_A, E_comm_B, T_comm_U,
      T_comm_A, T_comm_B, U_comm_A, U_comm_B, A_comm_A, A_comm_B, B_comm_B, anchor_bracket₁ hN,
      anchor_bracket₂ hN]
    simp [unitVec, e₁, e₂, Enlargement.T, Pi.single_apply, hBA]

theorem frame_eq (hN : Even (n+1)) (i j : Frame n) : FrameEq n i j := by
  rcases i with i|i
  · rcases j with j|j
    · rcases le_total i j with h|h
      · exact frame_eq_ordered hN i j h
      · exact (frame_eq_ordered hN j i h).symm
    · exact (frame_eq_C j _).symm
  · exact frame_eq_C i _

theorem anchorInputs (hN : Even (n+1)) : (data n).AnchorInputs where
  zeroC := anchor_C
  zeroJet := fun _ => anchor_jet hN _
  zeroZ := by
    change expanded n (put (w false (n+1) • Q (n+1))) = 0
    rw [expanded_put, map_smul, anchor_Q, smul_zero]
  comm := by
    intro i j f
    have he := frame_eq hN i j
    unfold FrameEq at he
    have h := Derivation.congr_fun he f
    simp only [Derivation.commutator_apply, Derivation.add_apply, Derivation.smul_apply,
      smul_eq_mul] at h
    simpa only [data, expanded_put] using h

/-- The split polynomial bracket of (6.4) is compatible with its anchor. -/
theorem compatible (hN : Even (n+1)) : (data n).table.Compatible :=
  (data n).compatible (anchorInputs hN)

/-- Jacobi for arbitrary polynomial sections of the enlarged frame. -/
theorem jacobi (hN : Even (n+1)) (x y z : Frame n → R) :
    (data n).table.bracket x ((data n).table.bracket y z) +
    (data n).table.bracket y ((data n).table.bracket z x) +
    (data n).table.bracket z ((data n).table.bracket x y) = 0 :=
  (data n).jacobi (inputs hN) (compatible hN) x y z

/-- The enlargement leaves the generated module of vector fields unchanged. -/
theorem same_image (hN : Even (n+1)) : Set.range (expanded n) =
    Set.range (fun v : Fin 8 → R => expanded n (Sum.elim v (fun _ => 0))) :=
  (data n).same_image (anchorInputs hN)

/-- The section-level Lie–Rinehart identities and image condition. -/
structure Realizes (n : ℕ) (b : (Frame n → R) → (Frame n → R) → Frame n → R)
    (ρ : (Frame n → R) →ₗ[R] VF) (target : Set VF) : Prop where
  add : ∀ x y z, b x (y+z) = b x y + b x z
  alt : ∀ x, b x x = 0
  skew : ∀ x y, b x y = -b y x
  jac : ∀ x y z, b x (b y z) + b y (b z x) + b z (b x y) = 0
  action : ∀ x y, ρ (b x y) = ⁅ρ x, ρ y⁆
  leibniz : ∀ x y (a : R), b x (a • y) = a • b x y + ρ x a • y
  image : Set.range ρ = target

/-- Theorem B, polynomial upper bound. The frame has cardinality 8 + (n + 1).
Here n + 1 is the positive even integer N from the paper. -/
theorem polynomial_realization (hN : Even (n+1)) :
    Realizes n (data n).table.bracket (expanded n)
      (Set.range (fun v : Fin 8 → R => expanded n (Sum.elim v (fun _ => 0)))) where
  add := (data n).table.bracket_add
  alt := fun _ => sub_self _
  skew := (data n).table.skew
  jac := jacobi hN
  action := fun x y => Derivation.ext (compatible hN x y)
  leibniz := (data n).table.leibniz
  image := same_image hN

end SingFoli.Enlargement.PolynomialModel
