import SingFoli.JetResidue
import SingFoli.GermModel
import SingFoli.GermRelation
import SingFoli.FrameBound
import SingFoli.SmoothOrigin

/-!
# Proposition 5.3 for the actual smooth stalk

The fourth coefficient of a syzygy satisfies two truncation relations.
Differentiation at the origin gives a map on the syzygy fiber. This
implementation uses a finite rectangle of normalized derivatives in place
of identifying the entire smooth truncated ring by flat base change.
-/

noncomputable section
namespace SingFoli.GermModel

open SmoothGerm Syzygy Syzygy.ResidueAction Jet Jacobi Obstruction

def axes : Axes R where
  c := coord
  D := partialD
  dc := partial_coord
  comm := partial_commute

theorem centered : ∀ i, ε (axes.c i) = 0 := ε_coord

def coefficients (N : ℕ) : R →ₗ[ℝ] (Grid N → ℝ) := axes.extract ε N

variable {N : ℕ} (hN : Even N)

theorem point (h : 2 ≤ N) : (frame hN).Point ε :=
  GermFrame.system_point (SmoothModel.system 0 hN) (skew hN)
    (SmoothModel.generators_center 0 (show 0 < N by omega))

theorem structure_zero (i j k : Fin 8) : ε ((frame hN).c i j k) = 0 := by
  exact SmoothModel.structure_center 0 hN i j k

theorem both_of_kernel (k : Fin 8 → R) (hk : (frame hN).rho k = 0) :
    axes.Both N (k 3) := fun i => kernel_factor hN (skew hN) (u := k) hk i

theorem scalar (s : R) (k : Fin 8 → R) (hk : (frame hN).rho k = 0) :
    coefficients N (s * k 3) = ε s • coefficients N (k 3) :=
  Axes.extract_mul centered (both_of_kernel hN k hk) s

private theorem vertical_s {f : R} (hf : axes.Both N f) (i : Bool) (r : R) (hr : ε r = 0) :
    coefficients N (r * partialD (.s i) f) = 0 := by
  change axes.extract ε N (r * axes.D (.s i) f) = 0
  rw [Axes.extract_mul centered (hf.vertical_s i), hr, zero_smul]

private theorem vertical_z {f : R} (hf : axes.Both N f) (r : R) (hr : ε r = 0) :
    coefficients N (r * partialD .z f) = 0 := by
  change axes.extract ε N (r * axes.D .z f) = 0
  rw [Axes.extract_mul centered hf.vertical_z, hr, zero_smul]

set_option maxHeartbeats 800000 in
/-- Equivariance on every smooth section, including the six vertical or
transverse generators that act trivially on the residue. -/
theorem action (h : 2 ≤ N) (x k : Fin 8 → R) (hk : (frame hN).rho k = 0) :
    coefficients N ((frame hN).br x k 3) =
      ε (x 0) • (weighted N).E₁ (coefficients N (k 3)) +
      ε (x 1) • (weighted N).E₂ (coefficients N (k 3)) := by
  obtain ⟨_,h1,h2,_⟩ := kernel_equations hN (skew hN) (u := k) hk
  have hf := both_of_kernel hN k hk
  have e₁ : (frame hN).D 0 (k 3) = axes.E false (k 3) := by rw [D0]; rfl
  have e₂ : (frame hN).D 1 (k 3) = axes.E true (k 3) := by rw [D1]; rfl
  rw [br_U hN x k h1 h2 hk, FrameModel.Frame.rho_apply, map_sum, Fin.sum_univ_eight, e₁, e₂]
  have hn : N ≠ 0 := by omega
  have hz (r : R) : coefficients N ((r * coord .z ^ 2) * partialD .z (k 3)) = 0 :=
    vertical_z hf _ (by simp)
  have hs (i : Bool) (s : R) (h0 : ε s = 0) (r : R) :
      coefficients N ((r * s) * partialD (.s i) (k 3)) = 0 :=
    vertical_s hf i _ (by rw [map_mul, h0, mul_zero])
  rw [D2, D3, D4, D5, D6, D7]
  simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, mul_add, map_add]
  have hds (i : Bool) : ε (d i) = 0 := by simp [d, p, q]
  have hps (i : Bool) : ε (p i ^ N) = 0 := by simp [p, zero_pow hn]
  have hqs (i : Bool) : ε (q i ^ N) = 0 := by simp [q, zero_pow hn]
  have hdt : ε (d false * P false N * P true N) = 0 := by simp [hds]
  rw [← mul_assoc (x 2) (coord .z ^ 2), hz,
    ← mul_assoc (x 2) (d false * P false N * P true N), hs false _ hdt,
    ← mul_assoc (x 3) (d false), hs false _ (hds false),
    ← mul_assoc (x 3) (d true), hs true _ (hds true),
    ← mul_assoc (x 4) (p false ^ N), hs false _ (hps false),
    ← mul_assoc (x 5) (q false ^ N), hs false _ (hqs false),
    ← mul_assoc (x 6) (p true ^ N), hs true _ (hps true),
    ← mul_assoc (x 7) (q true ^ N), hs true _ (hqs true)]
  unfold coefficients
  rw [Axes.extract_mul centered (hf.horizontal_deriv false),
    Axes.extract_mul centered (hf.horizontal_deriv true),
    Axes.extract_E₁ centered hf, Axes.extract_E₂ centered hf]
  simp only [add_zero]

theorem normalized [NeZero N] (x y z : Fin 8 → R) :
    coefficients N (J (frame hN).br x y z 3) =
      det₃ ε x y z • (weighted N).basis (0,0) := by
  rw [jac_U]
  change axes.extract ε N (det x y z * (axes.V false N * axes.V true N)) = _
  rw [Axes.extract_mul centered (axes.both_V N), Axes.extract_V centered]
  simp only [det, det₃, map_add, map_mul, map_sub]

/-- The coefficient quotient on K/𝔪K. The target uses ordinary monomial
coordinates, so the two infinitesimal actions are the unweighted shifts. -/
theorem proposition_5_3 (h : 2 ≤ N) [NeZero N] :
    ∃ σ : Fiber (RingHom.ker ε) (LinearMap.ker (frame hN).rho) →ₗ[ℝ] (Grid N → ℝ),
      Function.Surjective σ ∧
      (∀ m : LinearMap.ker (frame hN).rho, σ (red (RingHom.ker ε) m) =
        (weighted N).coordinates (coefficients N (m.val 3))) ∧
      (∀ x m, σ (((frame hN).cover ε (point hN h)).action (red (RingHom.ker ε) x) m) =
        ε (x 0) • t₁ ℝ N (σ m) + ε (x 1) • t₂ ℝ N (σ m)) ∧
      ∀ x y z, σ (((frame hN).cover ε (point hN h)).ternary (red (RingHom.ker ε) x)
        (red (RingHom.ker ε) y) (red (RingHom.ker ε) z)) =
          det₃ ε x y z • monomials ℝ N (0,0) :=
  (frame hN).coefficient_quotient ε (point hN h) (weighted N) (coefficients N)
    (scalar hN) (action hN h) (normalized hN)

end SingFoli.GermModel
