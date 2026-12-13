import SingFoli.SmoothEval
import SingFoli.SmoothGerm

/-!
# Coordinates on the ring of smooth germs

A germ of a vector field is detected by its action on the eleven coordinate
germs. Although the smooth local ring has zero divisors, a coordinate germ
is regular. We prove this on punctured lines parallel to its axis.
-/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace SingFoli.SmoothGerm

open SingFoli.Syzygy.Origin SingFoli.SmoothModel
open SingFoli.Anchors (Coord VF)
open MvPolynomial (pderiv)

private def linearRead (j : Coord) : Space →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := read j
    map_add' := by
      intro x y
      cases j with
      | s i => cases i <;> rfl
      | _ => rfl
    map_smul' := by
      intro a x
      cases j with
      | s i => cases i <;> rfl
      | _ => rfl }

theorem fderiv_read (i : Coord) (x v : Space) :
    fderiv ℝ (read i) x v = read i v := by
  change fderiv ℝ (linearRead i) x v = linearRead i v
  rw [ContinuousLinearMap.fderiv]

/-- Evaluating a polynomial coordinate derivative gives a constant unit vector. -/
theorem read_partial (i j : Coord) (x : Space) :
    read j (field 0 (pderiv i : VF) x) = if i = j then 1 else 0 := by
  rw [read_field, MvPolynomial.pderiv_X, Pi.single_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

private theorem eq_zero_of_read {v : Space} (h : ∀ i, read i v = 0) : v = 0 := by
  have blocks {u : Fin 2 → ℝ} (he : ∀ i, u (idx i) = 0) : u = 0 := by
    funext i
    simpa only [idx_flag] using he (flag i)
  refine Prod.ext (blocks (fun i => h (.x i))) ?_
  refine Prod.ext (blocks (fun i => h (.y i))) ?_
  refine Prod.ext (blocks (fun i => h (.a i))) ?_
  refine Prod.ext (blocks (fun i => h (.b i))) ?_
  exact Prod.ext (h .z) (Prod.ext (h (.s false)) (h (.s true)))

private theorem eventually_zero_of_read {X : Space → Space}
    (h : ∀ i, ∀ᶠ y in 𝓝 (0 : Space), read i (X y) = 0) :
    ∀ᶠ y in 𝓝 (0 : Space), X y = 0 := by
  have block (c : Bool → Coord) : ∀ᶠ y in 𝓝 (0 : Space), ∀ i, read (c i) (X y) = 0 :=
    eventually_all.mpr (fun i => h (c i))
  filter_upwards [block .x, block .y, block .a, block .b, h .z, block .s] with y hx hy ha hb hz hs
  apply eq_zero_of_read
  rintro (_ | _ | _ | _ | _ | _)
  · exact hx _
  · exact hy _
  · exact ha _
  · exact hb _
  · exact hz
  · exact hs _

/-- Cancellation by a coordinate needs only continuity on a neighborhood. -/
theorem cancel_read_eventually (i : Coord) {f : Space → ℝ}
    (hc : ∀ᶠ y in 𝓝 (0 : Space), ContinuousAt f y)
    (h : ∀ᶠ y in 𝓝 (0 : Space), read i y * f y = 0) :
    ∀ᶠ y in 𝓝 (0 : Space), f y = 0 := by
  filter_upwards [hc, h.eventually_nhds] with y hcont hy
  by_cases hi : read i y = 0
  · let e := field 0 (pderiv i : VF) 0
    have he : linearRead i e = 1 := by
      change read i (field 0 (pderiv i : VF) 0) = 1
      simp only [read_partial, if_true]
    have hiy : linearRead i y = 0 := hi
    have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hl : Tendsto (fun t : ℝ => y + t • e) (𝓝[≠] (0 : ℝ)) (𝓝 y) := by
      simpa using (tendsto_const_nhds (x := y)).add (ht.smul (tendsto_const_nhds (x := e)))
    apply tendsto_nhds_unique (hcont.tendsto.comp hl)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, hl.eventually hy] with t ht0 hzero
    have ht' : t ≠ 0 := ht0
    have hn : read i (y + t • e) ≠ 0 := by
      change linearRead i (y + t • e) ≠ 0
      simpa only [map_add, map_smul, he, hiy, smul_eq_mul, mul_one, zero_add] using ht'
    exact ((mul_eq_zero.mp hzero).resolve_left hn).symm
  · exact (mul_eq_zero.mp hy.self_of_nhds).resolve_left hi

theorem read_smooth (i : Coord) : SmoothNear (read i) :=
  Eventually.of_forall (fun _ => (linearRead i).contDiff.contDiffAt)

/-- The coordinate germs of the polynomial chart. -/
def coord (i : Coord) : R := mk (read i) (read_smooth i)

theorem rep_coord (i : Coord) : rep (coord i) =ᶠ[𝓝 0] read i :=
  rep_mk _ _

@[simp] theorem ε_coord (i : Coord) : ε (coord i) = 0 := by
  rw [coord, ε_mk]
  exact map_zero (linearRead i)

/-- No coordinate hyperplane supports a nonzero smooth germ. -/
theorem coord_cancel (i : Coord) {f : R} (h : coord i * f = 0) : f = 0 := by
  apply ext
  refine EventuallyEq.trans ?_ rep_zero.symm
  apply cancel_read_eventually i ((rep_smooth f).mono fun _ hy => hy.continuousAt)
  have he := rep_mul (coord i) f
  rw [h] at he
  filter_upwards [he, rep_coord i, rep_zero] with y hy hi hz
  rw [← hi, ← hy, hz]

theorem coord_pow_cancel (i : Coord) (n : ℕ) {f : R}
    (h : coord i ^ n * f = 0) : f = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', mul_assoc] at h
    exact ih (coord_cancel i h)

/-- Acting on a coordinate germ reads the corresponding vector component. -/
theorem D_coord (X : Space → Space) (hX : SmoothNear X) (i : Coord) :
    rep (D X hX (coord i)) =ᶠ[𝓝 0] fun y => read i (X y) := by
  rw [coord, D_mk]
  refine (rep_mk _ _).trans (Eventually.of_forall ?_)
  exact fun y => fderiv_read i y (X y)

/-- The map from vector field germs to derivations is faithful. -/
theorem eventually_zero_of_D_eq_zero {X : Space → Space} {hX : SmoothNear X}
    (h : D X hX = 0) : ∀ᶠ y in 𝓝 (0 : Space), X y = 0 := by
  apply eventually_zero_of_read
  intro i
  have he := D_coord X hX i
  rw [h, Derivation.zero_apply] at he
  exact he.symm.trans rep_zero

/-- The coordinate derivative on smooth germs. -/
def partialD (i : Coord) : Derivation ℝ R R :=
  D (field 0 (pderiv i : VF))
    (Eventually.of_forall fun _ => (field_smooth 0 (pderiv i : VF)).contDiffAt)

@[simp] theorem partial_coord (i j : Coord) :
    partialD i (coord j) = if i = j then 1 else 0 := by
  unfold partialD
  apply ext
  refine (D_coord _ _ j).trans ?_
  filter_upwards [rep_one, rep_zero] with y ho hz
  rw [read_partial]
  split
  · exact ho.symm
  · exact hz.symm

/-- The bracket of the two constant polynomial vector fields vanishes. -/
theorem partial_commute (i j : Coord) (f : R) :
    partialD i (partialD j f) = partialD j (partialD i f) := by
  apply sub_eq_zero.mp
  change ⁅partialD i, partialD j⁆ f = 0
  unfold partialD
  rw [D_lie]
  apply ext
  refine (rep_D _ _ f).trans ?_
  filter_upwards [rep_zero] with y hy
  rw [field_lie, Anchors.partial_comm, field_zero, map_zero, hy]

end SingFoli.SmoothGerm
