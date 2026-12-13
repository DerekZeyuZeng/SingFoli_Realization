import SingFoli.Weight
import SingFoli.Sharpness

/-!
# Minimum kernel dimension and the equality case

Theorem 4.1 for W_N = K[t₁,t₂]/(t₁^N,t₂^N). The choice of three test
vectors in the quotient encodes the independence needed in the proof.
-/

namespace SingFoli.Koszul

open Module Function LieModule

universe u v w

variable {K : Type u} {A : Type v} {H : Type w} [Field K] [LieRing A] [LieAlgebra K A]
  [LieRing H] [LieAlgebra K H] {N : ℕ}

/-- Naturality of the primitive equation under restriction to any Lie algebra. -/
theorem Exact.pullback {a b t : A →ₗ[K] K} (ex : Exact N a b t) (p : H →ₗ⁅K⁆ A) :
    Exact N (a.comp p.toLinearMap) (b.comp p.toLinearMap) (t.comp p.toLinearMap) := by
  obtain ⟨u,sk,de⟩ := ex
  refine ⟨fun i j => ((u i j).compl₂ p.toLinearMap).comp p.toLinearMap, ?_, ?_⟩
  · intro i j x y
    exact sk i j (p x) (p y)
  intro i j hi hj x y z
  simpa only [differential, action, volume, LinearMap.comp_apply,
    LinearMap.compl₂_apply, LieHom.coe_toLinearMap, LieHom.map_lie] using
    de i j hi hj (p x) (p y) (p z)

/-- Three vectors on which the specified forms have the pivot values used in §4. -/
def Independent (a b t : A →ₗ[K] K) : Prop :=
  ∃ x y z, a x = 1 ∧ b x = 0 ∧ a y = 0 ∧ b y = 1 ∧ a z = 0 ∧ b z = 0 ∧ t z = 1

variable [IsLieAbelian A] {a b t : A →ₗ[K] K}

theorem survives (hn : 0 < N) (ind : Independent a b t)
    (π : H →ₗ⁅K⁆ A) (sur : Surjective π)
    (ex : Exact N (a.comp π.toLinearMap) (b.comp π.toLinearMap) (t.comp π.toLinearMap)) :
    lowerCentralSeries K H H N ≠ ⊥ := by
  obtain ⟨x,y,z,ax,bx,ay,by',az,bz,tz⟩ := ind
  obtain ⟨X,rfl⟩ := sur x
  obtain ⟨Y,rfl⟩ := sur y
  obtain ⟨Z,rfl⟩ := sur z
  refine nonzero_series hn (X := X) (Y := Y) ?_ Z az bz tz ex
  refine ⟨ax,ay,bx,by',?_,?_⟩ <;> intro v w <;>
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieHom.map_lie,
      trivial_lie_zero, map_zero]

/-- The lower bound and rigidity for the truncated monomial coefficient module.
There is no nilpotence premise on the source. -/
theorem rank_rigidity [FiniteDimensional K H] (hn : 0 < N) (ind : Independent a b t)
    (π : H →ₗ⁅K⁆ A) (sur : Surjective π)
    (ex : Exact N (a.comp π.toLinearMap) (b.comp π.toLinearMap) (t.comp π.toLinearMap)) :
    N ≤ finrank K π.ker ∧ (finrank K π.ker = N → Nilpotent.IsSharp π N) := by
  apply Nilpotent.rank_and_rigidity π sur N
  intro L hL _
  exact survives hn ind (π.comp L.incl) hL (ex.pullback L.incl)

/-- Numerical consequence for an eight-dimensional abelian quotient, as in §5. -/
theorem eight_plus [FiniteDimensional K H] (hn : 0 < N) (ind : Independent a b t)
    (π : H →ₗ⁅K⁆ A) (sur : Surjective π) (dim : finrank K A = 8)
    (ex : Exact N (a.comp π.toLinearMap) (b.comp π.toLinearMap) (t.comp π.toLinearMap)) :
    8 + N ≤ finrank K H := by
  rw [← Nilpotent.rank_nullity π sur, dim]
  exact Nat.add_le_add_left (rank_rigidity hn ind π sur ex).1 8

/-- The kernel dimensions that occur among finite-dimensional killing extensions. -/
def dimensions (N : ℕ) (a b t : A →ₗ[K] K) : Set ℕ :=
  {d | ∃ (L : Type (max u v)) (_ : LieRing L) (_ : LieAlgebra K L)
    (_ : FiniteDimensional K L) (π : L →ₗ⁅K⁆ A), Surjective π ∧
    Exact N (a.comp π.toLinearMap) (b.comp π.toLinearMap) (t.comp π.toLinearMap) ∧
    finrank K π.ker = d}

/-- The minimum is attained. This is the equality ν(ω_WN) = N of Theorem 4.1. -/
theorem minimum_kernel_dimension [FiniteDimensional K A] (hn : 0 < N)
    (ind : Independent a b t) : IsLeast (dimensions N a b t) N := by
  constructor
  · exact ⟨Sharpness.Extension b t N, inferInstance, inferInstance, inferInstance,
      Sharpness.projection b t N, Sharpness.onto b t N, Sharpness.exact_projection b t N a,
      Sharpness.kernel_dimension b t N⟩
  · rintro d ⟨L,lr,la,fd,π,sur,ex,rfl⟩
    exact (rank_rigidity hn ind π sur ex).1

end SingFoli.Koszul
