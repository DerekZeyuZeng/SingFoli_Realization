import SingFoli.Coefficients
import SingFoli.Nilpotent
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The sharp extension of an abelian Lie algebra

The bracket in (4.2) is given intrinsically by a linear form and a shift.
The shift takes the β coordinate into the first kernel coordinate.
-/

noncomputable section
namespace SingFoli.Sharpness

open Module Function

variable {K A : Type*} [Field K] [LieRing A] [LieAlgebra K A]
  (b t : A →ₗ[K] K) (N : ℕ)

/-- The vector space of the extension, indexed by the forms α₂ and β. -/
def Extension (_b _t : A →ₗ[K] K) (N : ℕ) := A × (Fin N → K)

instance : AddCommGroup (Extension b t N) :=
  inferInstanceAs (AddCommGroup (A × (Fin N → K)))

instance : Module K (Extension b t N) :=
  inferInstanceAs (Module K (A × (Fin N → K)))

instance [FiniteDimensional K A] : FiniteDimensional K (Extension b t N) :=
  inferInstanceAs (FiniteDimensional K (A × (Fin N → K)))

/-- Linear projection onto the quotient. -/
def base : Extension b t N →ₗ[K] A := LinearMap.fst K A (Fin N → K)

/-- The form θ_(j+1), extended by zero out of range. -/
def coord (j : ℕ) : Extension b t N →ₗ[K] K :=
  if h : j < N then
    (LinearMap.proj (R := K) (φ := fun _ : Fin N => K) ⟨j, h⟩).comp
      (LinearMap.snd K A (Fin N → K))
  else 0

/-- The form θ_j, with θ₀ equal to the pullback of β. -/
def prev : ℕ → Extension b t N →ₗ[K] K
  | 0 => t.comp (base b t N)
  | j + 1 => coord b t N j

/-- Shift by one kernel coordinate, dropping the last coordinate. -/
def shift : Module.End K (Extension b t N) :=
  LinearMap.prod (0 : Extension b t N →ₗ[K] A)
    (LinearMap.pi fun i : Fin N => prev b t N i.val)

@[simp] theorem base_shift (x : Extension b t N) :
    base b t N (shift b t N x) = 0 := rfl

theorem coord_shift (j : ℕ) (hj : j < N) (x : Extension b t N) :
    coord b t N j (shift b t N x) = prev b t N j x := by
  rw [coord, dif_pos hj]
  rfl

/-- Bracket on arbitrary vectors in the extension. -/
def br (x y : Extension b t N) : Extension b t N :=
  b (base b t N x) • shift b t N y - b (base b t N y) • shift b t N x

@[simp] theorem base_br (x y : Extension b t N) : base b t N (br b t N x y) = 0 := by
  simp [br]

instance : LieRing (Extension b t N) where
  bracket := br b t N
  add_lie x y z := by
    change br b t N (x+y) z = br b t N x z + br b t N y z
    simp only [br, map_add, add_smul, smul_add]
    abel
  lie_add x y z := by
    change br b t N x (y+z) = br b t N x y + br b t N x z
    simp only [br, map_add, add_smul, smul_add]
    abel
  lie_self x := sub_self _
  leibniz_lie x y z := by
    change br b t N x (br b t N y z) =
        br b t N (br b t N x y) z + br b t N y (br b t N x z)
    simp only [br, map_sub, map_smul, base_shift, smul_zero, sub_zero, map_zero, zero_smul]
    module

instance : LieAlgebra K (Extension b t N) where
  lie_smul r x y := by
    change br b t N x (r • y) = r • br b t N x y
    simp only [br, map_smul, smul_eq_mul]
    module

@[simp] theorem base_lie (x y : Extension b t N) :
    base b t N ⁅x,y⁆ = 0 := base_br b t N x y

theorem coord_lie (j : ℕ) (hj : j < N) (x y : Extension b t N) :
    coord b t N j ⁅x,y⁆ =
      b (base b t N x) * prev b t N j y - b (base b t N y) * prev b t N j x := by
  change coord b t N j (br b t N x y) = _
  simp only [br, map_sub, map_smul, coord_shift b t N j hj, smul_eq_mul]

variable [IsLieAbelian A]

/-- Extension map of (4.2). -/
def projection : Extension b t N →ₗ⁅K⁆ A :=
  { base b t N with
    map_lie' := fun {x y} => (base_lie b t N x y).trans (trivial_lie_zero _ _ _ _).symm }

theorem onto : Surjective (projection b t N) :=
  fun x => ⟨(x, (0 : Fin N → K)), rfl⟩

theorem kernel_dimension [FiniteDimensional K A] :
    finrank K (projection b t N).ker = N := by
  have h := Nilpotent.rank_nullity (projection b t N) (onto b t N)
  change finrank K A + finrank K (projection b t N).ker = finrank K (A × (Fin N → K)) at h
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at h
  exact Nat.add_left_cancel h

open SingFoli.Koszul

variable (a : A →ₗ[K] K)

/-- Coefficient of t₁^i t₂^j in the primitive in (4.2). -/
def primitive (i j : ℕ) : Extension b t N →ₗ[K] Extension b t N →ₗ[K] K :=
  let α := a.comp (base b t N)
  let θ := coord b t N j
  if i = 0 then α.smulRight θ - θ.smulRight α else 0

omit [IsLieAbelian A] in
theorem primitive_apply (i j : ℕ) (x y : Extension b t N) :
    primitive b t N a i j x y = if i = 0 then
      a (base b t N x) * coord b t N j y - coord b t N j x * a (base b t N y) else 0 := by
  by_cases hi : i = 0 <;> simp [primitive, hi]

/-- The telescope is coefficientwise. At j = 0 the bracket produces β.
At j > 0 the bracket cancels multiplication by t₂. -/
theorem exact_projection :
    Exact N (a.comp (projection b t N).toLinearMap)
      (b.comp (projection b t N).toLinearMap) (t.comp (projection b t N).toLinearMap) := by
  change Exact N (a.comp (base b t N)) (b.comp (base b t N)) (t.comp (base b t N))
  refine ⟨primitive b t N a, ?_, ?_⟩
  · intro i j x y
    by_cases hi : i = 0 <;> simp only [primitive_apply, hi, if_true, if_false] <;> ring
  · intro i j _ hj x y z
    cases i with
    | zero =>
      cases j with
      | zero =>
        simp [differential, action, volume, primitive_apply, coord_lie b t N 0 hj, prev]
        ring
      | succ j =>
        simp [differential, action, primitive_apply, coord_lie b t N (j+1) hj, prev]
        ring
    | succ i =>
      by_cases hi : i = 0 <;>
        simp [differential, action, primitive_apply, hi]
      ring

end SingFoli.Sharpness
