import SingFoli.GermCoord
import SingFoli.GermFrame
import SingFoli.SmoothSystem

/-!
# The kernel equations in the smooth local ring

Equation (5.6) concerns actual germs, not just their values at the origin.
The three horizontal slots vanish by coordinate cancellation. The two
remaining component equations give the divisibility tests on the U slot.
-/

noncomputable section
open Filter
open scoped Topology

namespace SingFoli.SmoothGerm

open SingFoli.Syzygy.Origin SingFoli.SmoothModel SingFoli.ChartMinimal
open SingFoli.Anchors (Coord)

private def Represents (a : R) (f : Space → ℝ) : Prop :=
  rep a =ᶠ[𝓝 (0 : Space)] f

private theorem Represents.coord (i : Coord) : Represents (SmoothGerm.coord i) (SmoothModel.read i) :=
  rep_coord i

private theorem Represents.self (a : R) : Represents a (rep a) := EventuallyEq.rfl

private theorem Represents.mul {a b : R} {f g : Space → ℝ}
    (ha : Represents a f) (hb : Represents b g) :
    Represents (a * b) (fun y => f y * g y) :=
  (rep_mul a b).trans (EventuallyEq.mul ha hb)

private theorem Represents.add {a b : R} {f g : Space → ℝ}
    (ha : Represents a f) (hb : Represents b g) :
    Represents (a + b) (fun y => f y + g y) :=
  (rep_add a b).trans (EventuallyEq.add ha hb)

private theorem Represents.sub {a b : R} {f g : Space → ℝ}
    (ha : Represents a f) (hb : Represents b g) :
    Represents (a - b) (fun y => f y - g y) :=
  (rep_sub a b).trans (EventuallyEq.sub ha hb)

private theorem Represents.pow {a : R} {f : Space → ℝ}
    (ha : Represents a f) (n : ℕ) : Represents (a ^ n) (fun y => f y ^ n) := by
  refine (rep_pow a n).trans ?_
  unfold Represents at ha
  filter_upwards [ha] with y hy using congrArg (fun t : ℝ => t ^ n) hy

private theorem Represents.zero {a : R} {f : Space → ℝ}
    (ha : Represents a f) (hz : ∀ᶠ y in 𝓝 (0 : Space), f y = 0) : a = 0 := by
  apply ext
  exact EventuallyEq.trans ha (EventuallyEq.trans hz rep_zero.symm)

variable {N : ℕ} {u : Fin 8 → R}

/-- Germ version of the component test. The additional coefficient of T can
be an arbitrary function because the entire T coefficient vanishes. -/
theorem equations_of_components {extra : Fin 2 → Space → ℝ}
    (hr : ∀ᶠ v in 𝓝 (0 : Space),
      (translated 0 (fun j => rep (u j))).Vanishes N extra v) :
    u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ ∀ i : Bool,
      (coord (.x i) ^ 2 * coord (.b i) - coord (.y i) ^ 2 * coord (.a i)) * u 3 +
      (coord (.x i) ^ 2) ^ N * u (slotA (idx i)) +
      (coord (.y i) ^ 2) ^ N * u (slotB (idx i)) = 0 := by
  have hT : u 2 = 0 := by
    apply coord_pow_cancel .z 2
    apply Represents.zero (((Represents.coord .z).pow 2).mul (Represents.self (u 2)))
    filter_upwards [hr] with v hv
    simpa only [translated, zero_add, SmoothModel.read] using hv.1
  have hE (i : Bool) : u (slotE (idx i)) = 0 := by
    apply coord_pow_cancel (.x i) 2
    apply Represents.zero (((Represents.coord (.x i)).pow 2).mul (Represents.self _))
    filter_upwards [hr] with v hv
    simpa only [translated, zero_add, SmoothModel.read] using (hv.2 (idx i)).1
  refine ⟨hE false, hE true, hT, ?_⟩
  intro i
  have hp := (Represents.coord (.x i)).pow 2
  have hq := (Represents.coord (.y i)).pow 2
  have hd := (hp.mul (Represents.coord (.b i))).sub (hq.mul (Represents.coord (.a i)))
  have hu := hd.mul (Represents.self (u 3))
  have ha := (hp.pow N).mul (Represents.self (u (slotA (idx i))))
  have hb := (hq.pow N).mul (Represents.self (u (slotB (idx i))))
  apply Represents.zero ((hu.add ha).add hb)
  have hz : rep (u 2) =ᶠ[𝓝 0] fun _ => 0 := by rw [hT]; exact rep_zero
  filter_upwards [hr, hz] with v hv hvT
  simpa only [translated, zero_add, SmoothModel.read, hvT, mul_zero, add_zero] using (hv.2 (idx i)).2

variable (hN : Even N)
  (sk : ∀ i j k v, (system 0 hN).c (i,j,k) v = -(system 0 hN).c (j,i,k) v)

/-- Equation (5.6) for every element of the kernel of the smooth germ anchor. -/
theorem kernel_equations (hu : (GermFrame.system (system 0 hN) sk).rho u = 0) :
    u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ ∀ i : Bool,
      (coord (.x i) ^ 2 * coord (.b i) - coord (.y i) ^ 2 * coord (.a i)) * u 3 +
      (coord (.x i) ^ 2) ^ N * u (slotA (idx i)) +
      (coord (.y i) ^ 2) ^ N * u (slotB (idx i)) = 0 := by
  rw [GermFrame.rho_system] at hu
  have hzero := eventually_zero_of_D_eq_zero hu
  obtain ⟨extra, hcomp⟩ := components 0 N
  exact equations_of_components
    (extract_relation (g := fun j => rep (u j)) hcomp hzero)

/-- The U coefficient maps into the common annihilator modulo the truncation
relations. The witnesses are the negatives of the A and B coefficients. -/
theorem kernel_factor (hu : (GermFrame.system (system 0 hN) sk).rho u = 0) (i : Bool) :
    ∃ g h : R, (coord (.x i) ^ 2 * coord (.b i) - coord (.y i) ^ 2 * coord (.a i)) * u 3 =
      (coord (.x i) ^ 2) ^ N * g + (coord (.y i) ^ 2) ^ N * h := by
  refine ⟨-u (slotA (idx i)), -u (slotB (idx i)), ?_⟩
  have he := (kernel_equations hN sk hu).2.2.2 i
  rw [mul_neg, mul_neg, ← neg_add, ← add_eq_zero_iff_eq_neg, ← add_assoc]
  exact he

end SingFoli.SmoothGerm
