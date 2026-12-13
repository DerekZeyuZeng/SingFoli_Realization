import SingFoli.Syzygy

/-!
# Weighted residue coordinates

In the product basis of Lemma 5.2, each derivation acts by the corresponding
truncated shift followed by a diagonal weight. At a destination index `i > 0`,
the scalar is `N - (i-1)`, the weight of the source index in (5.7).
-/

noncomputable section

namespace SingFoli.Syzygy

open ResidueAction

variable {N : ℕ}

/-- Multiplication by a scalar function on the coefficient grid. -/
private def diagonal (a : Grid N → ℝ) : (Grid N → ℝ) →ₗ[ℝ] (Grid N → ℝ) where
  toFun v i := a i * v i
  map_add' v w := by funext i; simp [mul_add]
  map_smul' r v := by funext i; simp [mul_left_comm]

private theorem diagonal_basis (a : Grid N → ℝ) (p : Grid N) :
    diagonal a (monomials ℝ N p) = a p • monomials ℝ N p := by
  funext q
  by_cases hp : p = q
  · subst q
    rfl
  · simp [diagonal, monomials, Basis.coe_ofEquivFun, Pi.single_apply, hp, Ne.symm hp]

/-- The action from (5.7) on the actual space of residue coefficient arrays. -/
def weighted (N : ℕ) : ResidueAction ℝ (Grid N → ℝ) N where
  basis := monomials ℝ N
  E₁ := (diagonal fun i : Grid N => ((N - (i.1.val - 1) : ℕ) : ℝ)).comp (t₁ ℝ N)
  E₂ := (diagonal fun i : Grid N => ((N - (i.2.val - 1) : ℕ) : ℝ)).comp (t₂ ℝ N)
  first x y := by
    rw [LinearMap.comp_apply, t₁, Basis.constr_basis]
    by_cases h : x.val + 1 < N
    · rw [dif_pos h, dif_pos h, diagonal_basis]
      simp
    · rw [dif_neg h, dif_neg h, map_zero]
  second x y := by
    rw [LinearMap.comp_apply, t₂, Basis.constr_basis]
    by_cases h : y.val + 1 < N
    · rw [dif_pos h, dif_pos h, diagonal_basis]
      simp
    · rw [dif_neg h, dif_neg h, map_zero]

theorem weighted_first (N : ℕ) (v : Grid N → ℝ) (i j : Fin N) :
    (weighted N).E₁ v (i,j) =
      if i.val = 0 then 0 else
        ((N - (i.val - 1) : ℕ) : ℝ) * v (⟨i.val - 1, by omega⟩, j) := by
  change ((N - (i.val - 1) : ℕ) : ℝ) * t₁ ℝ N v (i,j) = _
  rw [← coeff_fin (t₁ ℝ N v) i j, coeff_t₁ _ _ _ i.isLt]
  have hi : i.val - 1 < N := by omega
  split <;> simp [coeff, hi, j.isLt]

theorem weighted_second (N : ℕ) (v : Grid N → ℝ) (i j : Fin N) :
    (weighted N).E₂ v (i,j) =
      if j.val = 0 then 0 else
        ((N - (j.val - 1) : ℕ) : ℝ) * v (i, ⟨j.val - 1, by omega⟩) := by
  change ((N - (j.val - 1) : ℕ) : ℝ) * t₂ ℝ N v (i,j) = _
  rw [← coeff_fin (t₂ ℝ N v) i j, coeff_t₂ _ _ _ j.isLt]
  have hj : j.val - 1 < N := by omega
  split <;> simp [coeff, hj, i.isLt]

theorem weighted_origin (N : ℕ) [NeZero N] (i j : Fin N) :
    (weighted N).basis (0,0) (i,j) =
      if i.val = 0 ∧ j.val = 0 then 1 else 0 := by
  change monomials ℝ N (0,0) (i,j) = _
  rw [← coeff_fin (monomials ℝ N (0,0)) i j, coeff_monomials]
  rfl

end SingFoli.Syzygy
