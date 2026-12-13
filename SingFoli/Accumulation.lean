import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# The accumulation argument in §§7–8

Work in a real normed chart. Index `n : ℕ` corresponds to index `n + 1` in the paper.
The local models may be arbitrary smooth families with smooth structure functions.
The statements about rank explicitly require the lower bounds for the local models.
-/

noncomputable section
open Filter Metric Set Function VectorField
open scoped Topology ContDiff

namespace SingFoli.Accumulation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Distance of the center from the accumulation point. -/
def scale (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

theorem scale_le_half (n : ℕ) : scale n ≤ 1 / 2 := by
  simpa only [pow_one] using
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (show 1 ≤ n + 1 by omega))

theorem scale_separation {m n : ℕ} (h : m < n) : scale n ≤ scale m / 2 := by
  calc
    scale n ≤ scale (m + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = scale m / 2 := by rw [scale, scale, pow_succ, mul_one_div]

def center (v : ℕ → E) (n : ℕ) : E := scale n • v n

def patch (v : ℕ → E) (n : ℕ) : Set E := ball (center v n) (scale n / 8)

variable {v : ℕ → E}

theorem norm_center (hv : ∀ n, ‖v n‖ = 1) (n : ℕ) : ‖center v n‖ = scale n := by
  rw [center, norm_smul, hv, mul_one, Real.norm_of_nonneg (scale_pos n).le]

theorem center_tendsto (hv : ∀ n, ‖v n‖ = 1) :
    Tendsto (center v) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_center hv]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp (tendsto_add_atTop_nat 1)

theorem shell (hv : ∀ n, ‖v n‖ = 1) {n : ℕ} {x : E} (hx : x ∈ closure (patch v n)) :
    7 / 8 * scale n ≤ ‖x‖ ∧ ‖x‖ ≤ 9 / 8 * scale n := by
  have h := mem_closedBall.mp (closure_ball_subset_closedBall hx)
  rw [dist_eq_norm] at h
  have hh := abs_le.mp ((abs_norm_sub_norm_le x (center v n)).trans h)
  rw [norm_center hv] at hh
  constructor <;> linarith

theorem patches_disjoint (hv : ∀ n, ‖v n‖ = 1) :
    Pairwise fun m n => Disjoint (closure (patch v m)) (closure (patch v n)) := by
  have sep : ∀ {m n}, m < n → Disjoint (closure (patch v m)) (closure (patch v n)) := by
    intro m n h
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    linarith [(shell hv hx).1, (shell hv hy).2, scale_separation h, scale_pos m]
  intro m n h
  rcases lt_or_gt_of_ne h with h | h
  · exact sep h
  · exact (sep h).symm

theorem zero_outside (hv : ∀ n, ‖v n‖ = 1) (n : ℕ) : (0 : E) ∉ closure (patch v n) := by
  intro h
  have hh := (shell hv h).1
  rw [norm_zero] at hh
  linarith [scale_pos n]

theorem patch_in_unit_ball (hv : ∀ n, ‖v n‖ = 1) (n : ℕ) :
    closure (patch v n) ⊆ ball (0 : E) 1 := by
  intro x h
  rw [mem_ball, dist_zero_right]
  linarith [(shell hv h).2, scale_le_half n]

theorem patch_mem_nhds (v : ℕ → E) (n : ℕ) : patch v n ∈ 𝓝 (center v n) :=
  ball_mem_nhds _ (div_pos (scale_pos n) (by norm_num))

/-- No single finite rank can satisfy the bounds (7.2) on a neighborhood of zero. -/
theorem rank_obstruction (hv : ∀ n, ‖v n‖ = 1) {U : Set E} (hU : U ∈ 𝓝 (0 : E)) (r : ℕ) :
    ¬ ∀ n, center v n ∈ U → 8 + 2 * (n + 1) ≤ r := by
  intro h
  obtain ⟨n, hn, hr⟩ := ((center_tendsto hv).eventually_mem hU |>.and
    (eventually_ge_atTop r)).exists
  have := h n hn
  omega

/-- §8. Every separable nonempty space, in particular the unit sphere, has a sequence
whose every tail is dense. -/
theorem exists_dense_tails (A : Type*) [TopologicalSpace A]
    [TopologicalSpace.SeparableSpace A] [Nonempty A] :
    ∃ u : ℕ → A, ∀ N, Dense (u '' Ici N) := by
  refine ⟨fun n => TopologicalSpace.denseSeq A n.unpair.1, fun N => ?_⟩
  apply (TopologicalSpace.denseRange_denseSeq A).mono
  rintro _ ⟨n, rfl⟩
  exact ⟨Nat.pair n N, Nat.right_le_pair n N, by simp⟩

/-- §8. If a leading homogeneous coefficient tends to zero along such a sequence,
its restriction to the sphere vanishes. No Taylor expansion is assumed here. -/
theorem dense_tails_vanishing {A : Type*} [TopologicalSpace A]
    {u : ℕ → A} (hu : ∀ N, Dense (u '' Ici N))
    {H : A → ℝ} (hH : Continuous H) (h : Tendsto (H ∘ u) atTop (𝓝 0)) (x : A) :
    H x = 0 := by
  by_contra hx
  have hp : 0 < |H x| := abs_pos.mpr hx
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (h.eventually (ball_mem_nhds _ (half_pos hp)))
  have hsub : u '' Ici N ⊆ H ⁻¹' closedBall 0 (|H x| / 2) := by
    rintro _ ⟨n, hn, rfl⟩
    exact ball_subset_closedBall (hN n hn)
  have hmem := closure_minimal hsub (isClosed_closedBall.preimage hH) (hu N x)
  change H x ∈ closedBall (0 : ℝ) (|H x| / 2) at hmem
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  linarith

/-! ## Simultaneous rescaling and termwise differentiation -/

/-- All derivatives, including the value in degree zero, vanish at the origin. -/
def SmoothFlat (f : E → F) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k : ℕ, iteratedFDeriv ℝ k f 0 = 0

private theorem derivative_bound {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : ℕ) :
    ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ M := by
  have h : BddAbove (range fun x => ‖iteratedFDeriv ℝ k f x‖) := by
    apply (hf.continuous_iteratedFDeriv (mod_cast le_top)).norm.bddAbove_range_of_hasCompactSupport
    exact (hc.iteratedFDeriv k).comp_left norm_zero
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun x => hM (mem_range_self x)⟩

/-- A common scaling bound for all functions in a finite family and all derivatives of
order at most `n`. It still works after decreasing the scaling factor. -/
theorem shrink {I : Type*} [Finite I] (g : I → E → F)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hc : ∀ i, HasCompactSupport (g i)) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, 0 < a → a ≤ r → ∀ i, ∀ k ≤ n, ∀ x,
      ‖iteratedFDeriv ℝ k (a • g i) x‖ ≤ (1 / 2 : ℝ) ^ n := by
  choose R hR using fun (p : I × Fin (n + 1)) =>
    derivative_bound (hg p.1) (hc p.1) p.2
  obtain ⟨C, hC⟩ := (finite_range R).bddAbove
  let M := max C 1
  have hp : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨(1 / 2 : ℝ) ^ n / M, by positivity, ?_⟩
  intro a ha har i k hk x
  let p : I × Fin (n + 1) := ⟨i, k, by omega⟩
  have hb : ‖iteratedFDeriv ℝ k (g i) x‖ ≤ M :=
    (hR p x).trans ((hC (mem_range_self p)).trans (le_max_left _ _))
  rw [iteratedFDeriv_const_smul_apply, norm_smul a (iteratedFDeriv ℝ k (g i) x),
    Real.norm_of_nonneg ha.le]
  · exact (mul_le_mul_of_nonneg_left hb ha.le).trans ((le_div_iff₀ hp).mp har)
  · exact (hg i).contDiffAt.of_le (mod_cast le_top)

/-- Gluing infinitely many flat-at-zero pieces. Only the tail `n ≥ k` needs an
estimate for the `k`-th derivative. Compact support controls the finitely many exceptions. -/
theorem smoothFlat_series [CompleteSpace F] {g : ℕ → E → F}
    (hg : ∀ n, ContDiff ℝ ∞ (g n)) (hc : ∀ n, HasCompactSupport (g n))
    (hz : ∀ n, (0 : E) ∉ tsupport (g n))
    (hb : ∀ n, ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k (g n) x‖ ≤ (1 / 2 : ℝ) ^ n) :
    SmoothFlat (fun x => ∑' n, g n x) := by
  choose R hR using fun n k => derivative_bound (hg n) (hc n) k
  let u (k n : ℕ) : ℝ := if k ≤ n then (1 / 2 : ℝ) ^ n else R n k
  have hu : ∀ k : ℕ, (k : ℕ∞) ≤ ⊤ → Summable (u k) := by
    intro k _
    apply summable_geometric_two.congr_atTop
    filter_upwards [eventually_ge_atTop k] with n hn
    simp [u, hn]
  have hbu : ∀ (k : ℕ) n x, (k : ℕ∞) ≤ ⊤ → ‖iteratedFDeriv ℝ k (g n) x‖ ≤ u k n := by
    intro k n x _
    unfold u
    split
    · exact hb n k ‹_› x
    · exact hR n k x
  refine ⟨contDiff_tsum hg hu hbu, fun k => ?_⟩
  rw [iteratedFDeriv_tsum_apply hg hu hbu le_top]
  have hz' (n : ℕ) : iteratedFDeriv ℝ k (g n) 0 = 0 := by
    by_contra h
    exact hz n (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := g n) k h)
  simp [hz']

/-! ## Brackets under cutoff and gluing -/

/-- The product rule behind (7.1), valid also at points where the cutoff vanishes. -/
theorem cutoff_bracket {f : E → ℝ} {X Y : E → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    lieBracket ℝ (fun y => f y • X y) (fun y => f y • Y y) x =
      f x • (f x • lieBracket ℝ X Y x) +
      fderiv ℝ f x (X x) • (f x • Y x) - fderiv ℝ f x (Y x) • (f x • X x) := by
  unfold lieBracket
  rw [fderiv_smul hf hY, fderiv_smul hf hX]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, map_smul]
  module

/-- Smooth generators with a choice of smooth structure functions in the given chart.
There is no assumption of pointwise linear independence. -/
structure System (I E : Type*) [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  X : I → E → E
  c : I × I × I → E → ℝ
  smoothX : ∀ i, ContDiff ℝ ∞ (X i)
  smoothC : ∀ t, ContDiff ℝ ∞ (c t)
  bracket : ∀ i j x, lieBracket ℝ (X i) (X j) x = ∑ k, c (i, j, k) x • X k x

variable {I : Type*} [Fintype I]

private theorem smooth_diff {g : E → F} (h : ContDiff ℝ ∞ g) : Differentiable ℝ g :=
  h.differentiable (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))

namespace System

/-- Constant rescaling acts on both the generators and the structure functions. -/
def rescale (A : System I E) (a : ℝ) : System I E where
  X i := a • A.X i
  c t := a • A.c t
  smoothX i := (A.smoothX i).const_smul a
  smoothC t := (A.smoothC t).const_smul a
  bracket i j x := by
    rw [lieBracket_smul_left (smooth_diff (A.smoothX i) x),
      lieBracket_smul_right (smooth_diff (A.smoothX j) x), A.bracket, Finset.smul_sum,
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Pi.smul_apply, smul_eq_mul]
    module

variable [DecidableEq I]

/-- Explicit structure functions of (7.1). -/
def cutCoeff (A : System I E) (f : E → ℝ) (t : I × I × I) (x : E) : ℝ :=
  f x * A.c t x +
    (if t.2.2 = t.2.1 then fderiv ℝ f x (A.X t.1 x) else 0) -
    (if t.2.2 = t.1 then fderiv ℝ f x (A.X t.2.1 x) else 0)

/-- Multiplying by a smooth cutoff preserves the bracket relations with modified coefficients. -/
def cut (A : System I E) (f : E → ℝ) (hf : ContDiff ℝ ∞ f) : System I E where
  X i x := f x • A.X i x
  c := A.cutCoeff f
  smoothX i := hf.smul (A.smoothX i)
  smoothC t := by
    have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right le_rfl
    unfold cutCoeff
    refine ((hf.mul (A.smoothC t)).add ?_).sub ?_
    · by_cases h : t.2.2 = t.2.1
      · simp only [if_pos h]
        exact hd.clm_apply (A.smoothX _)
      · simp only [if_neg h]
        exact contDiff_const
    · by_cases h : t.2.2 = t.1
      · simp only [if_pos h]
        exact hd.clm_apply (A.smoothX _)
      · simp only [if_neg h]
        exact contDiff_const
  bracket i j x := by
    rw [cutoff_bracket (smooth_diff hf x) (smooth_diff (A.smoothX i) x)
      (smooth_diff (A.smoothX j) x), A.bracket, Finset.smul_sum, Finset.smul_sum]
    simp only [cutCoeff, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    congr 2
    apply Finset.sum_congr rfl
    intro k _
    module

/-- Both kinds of coefficients are supported in the closed support of the cutoff. -/
theorem cut_outside (A : System I E) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : E} (hx : x ∉ tsupport f) :
    (∀ i, (A.cut f hf).X i x = 0) ∧ (∀ t, (A.cut f hf).c t x = 0) := by
  have hz : f x = 0 := not_not.mp (fun h => hx (subset_tsupport f h))
  have hd := fderiv_of_not_mem_tsupport ℝ hx
  simp [cut, cutCoeff, hz, hd]

end System

omit [NormedSpace ℝ F] in
/-- No contribution from other patches on an entire open patch, hence equality of germs. -/
theorem patch_eq {g : ℕ → E → F} (hv : ∀ n, ‖v n‖ = 1)
    (hg : ∀ n x, x ∉ patch v n → g n x = 0)
    {n : ℕ} {x : E} (hx : x ∈ patch v n) :
    (fun y => ∑' m, g m y) =ᶠ[𝓝 x] g n := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  apply tsum_eq_single n
  intro m hm
  apply hg
  intro hym
  exact Set.disjoint_left.mp (patches_disjoint hv hm) (subset_closure hym) (subset_closure hy)

namespace System

/-- Support condition on a sequence of cut-off systems. -/
def Supported (A : ℕ → System I E) (v : ℕ → E) : Prop :=
  ∀ n x, x ∉ patch v n → (∀ i, (A n).X i x = 0) ∧ (∀ t, (A n).c t x = 0)

/-- Disjoint-support gluing of bracket relations. At points outside every patch both
inputs vanish, which is enough to force their bracket to vanish there. -/
theorem glue_bracket {A : ℕ → System I E} (hv : ∀ n, ‖v n‖ = 1)
    (ha : Supported A v) (i j : I) (x : E) :
    lieBracket ℝ (fun y => ∑' n, (A n).X i y) (fun y => ∑' n, (A n).X j y) x =
      ∑ k, (∑' n, (A n).c (i, j, k) x) • (∑' n, (A n).X k x) := by
  by_cases h : ∃ n, x ∈ patch v n
  · obtain ⟨n, hn⟩ := h
    have hX (k : I) : (fun y => ∑' m, (A m).X k y) =ᶠ[𝓝 x] (A n).X k :=
      patch_eq hv (fun m y hy => (ha m y hy).1 k) hn
    have hc (t : I × I × I) : (fun y => ∑' m, (A m).c t y) =ᶠ[𝓝 x] (A n).c t :=
      patch_eq hv (fun m y hy => (ha m y hy).2 t) hn
    rw [(hX i).lieBracket_vectorField_eq (hX j), (A n).bracket]
    apply Finset.sum_congr rfl
    intro k _
    rw [(hc (i,j,k)).eq_of_nhds, (hX k).eq_of_nhds]
  · push_neg at h
    have h0 (k : I) : (∑' n, (A n).X k x) = 0 := by
      simp [fun n => (ha n x (h n)).1 k]
    rw [lieBracket_eq_zero_of_eq_zero (h0 i) (h0 j)]
    simp [h0]

end System

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem supp_subset {g : E → F} {S : Set E} (h : ∀ x, x ∉ S → g x = 0) :
    tsupport g ⊆ closure S := by
  apply closure_mono
  intro x hx
  by_contra hnx
  exact hx (h x hnx)

omit [NormedSpace ℝ F] in
private theorem compact_patch [ProperSpace E] {g : E → F} {n : ℕ}
    (h : ∀ x, x ∉ patch v n → g x = 0) : HasCompactSupport g :=
  (isCompact_closedBall (center v n) (scale n / 8)).of_isClosed_subset
    isClosed_closure ((supp_subset h).trans closure_ball_subset_closedBall)

private theorem scaled_series [ProperSpace E] [CompleteSpace F]
    (hv : ∀ n, ‖v n‖ = 1) {g : ℕ → E → F}
    (hg : ∀ n, ContDiff ℝ ∞ (g n)) (hs : ∀ n x, x ∉ patch v n → g n x = 0)
    (hb : ∀ n, ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k (g n) x‖ ≤ (1 / 2 : ℝ) ^ n) :
    SmoothFlat (fun x => ∑' n, g n x) ∧
      tsupport (fun x => ∑' n, g n x) ⊆ closedBall (0 : E) (9 / 16) := by
  refine ⟨smoothFlat_series hg (fun n => compact_patch (hs n))
    (fun n h => zero_outside hv n (supp_subset (hs n) h)) hb, ?_⟩
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  have hz (n : ℕ) : g n x = 0 := by
    apply hs n
    intro h
    apply hn
    rw [mem_closedBall, dist_zero_right]
    linarith [(shell hv (subset_closure h)).2, scale_le_half n]
  exact hx (by simp [hz])

namespace System

/-- Quantitative form of agreement as germs. The same scalar works for all indices. -/
def Matches (B : System I E) (A : ℕ → System I E) (v : ℕ → E) : Prop :=
  ∀ n, ∃ a : ℝ, 0 < a ∧ ∀ᶠ x in 𝓝 (center v n), ∀ i, B.X i x = a • (A n).X i x

/-- Both the fields and the structure functions have zero jets at the origin and are
supported strictly inside the unit ball. -/
def FlatSupported (B : System I E) : Prop :=
  (∀ i, SmoothFlat (B.X i) ∧ tsupport (B.X i) ⊆ closedBall (0 : E) (9 / 16)) ∧
  (∀ t, SmoothFlat (B.c t) ∧ tsupport (B.c t) ⊆ closedBall (0 : E) (9 / 16))

/-- The glued fields vanish away from the union of the patches. -/
def OffPatches (B : System I E) (v : ℕ → E) : Prop :=
  ∀ x, (∀ n, x ∉ patch v n) → ∀ i, B.X i x = 0

/-- The analytic gluing step of §7 in a chart. The input models are already translated
to their respective centers. This constructs smooth, flat generators together with
smooth, flat structure functions satisfying the bracket identity everywhere. -/
theorem glue [ProperSpace E] [HasContDiffBump E] (A : ℕ → System I E)
    (hv : ∀ n, ‖v n‖ = 1) :
    ∃ B : System I E, B.FlatSupported ∧ B.Matches A v ∧ B.OffPatches v := by
  classical
  let χ (n : ℕ) : ContDiffBump (center v n) :=
    ⟨scale n / 32, scale n / 16, by linarith [scale_pos n], by linarith [scale_pos n]⟩
  let D (n : ℕ) := (A n).cut (χ n) (χ n).contDiff
  have hD : Supported D v := by
    intro n x hx
    apply (A n).cut_outside
    rw [(χ n).tsupport_eq, mem_closedBall]
    change ¬ dist x (center v n) ≤ scale n / 16
    change ¬ dist x (center v n) < scale n / 8 at hx
    linarith [scale_pos n]
  choose r hr hrX using fun n => shrink (D n).X (D n).smoothX
    (fun i => compact_patch (v := v) (n := n) (fun x hx => (hD n x hx).1 i)) n
  choose s hs hsC using fun n => shrink (D n).c (D n).smoothC
    (fun t => compact_patch (v := v) (n := n) (fun x hx => (hD n x hx).2 t)) n
  let a (n : ℕ) := min (r n) (s n)
  have ha (n : ℕ) : 0 < a n := lt_min (hr n) (hs n)
  let L (n : ℕ) := (D n).rescale (a n)
  have hL : Supported L v := by
    intro n x hx
    simp [L, rescale, (hD n x hx).1, (hD n x hx).2]
  have hX (i : I) := scaled_series hv (fun n => (L n).smoothX i)
    (fun n x hx => (hL n x hx).1 i) (fun n => hrX n (a n) (ha n) (min_le_left _ _) i)
  have hC (t : I × I × I) := scaled_series hv (fun n => (L n).smoothC t)
    (fun n x hx => (hL n x hx).2 t) (fun n => hsC n (a n) (ha n) (min_le_right _ _) t)
  let B : System I E := {
    X := fun i x => ∑' n, (L n).X i x
    c := fun t x => ∑' n, (L n).c t x
    smoothX := fun i => (hX i).1.1
    smoothC := fun t => (hC t).1.1
    bracket := glue_bracket hv hL }
  have hoff : B.OffPatches v := by
    intro x hx i
    change (∑' n, (L n).X i x) = 0
    simp [fun n => (hL n x (hx n)).1 i]
  refine ⟨B, ⟨hX, hC⟩, (fun n => ⟨a n, ha n, ?_⟩), hoff⟩
  filter_upwards [patch_mem_nhds v n, (χ n).eventuallyEq_one] with x hx he
  intro i
  have hp : B.X i =ᶠ[𝓝 x] (L n).X i :=
    patch_eq hv (fun m y hy => (hL m y hy).1 i) hx
  rw [hp.eq_of_nhds]
  change χ n x = 1 at he
  simp [L, rescale, D, cut, he]

/-- The relation criterion for minimality at a point, stated for smooth germs represented
by functions on the chart. -/
def MinimalAt (A : System I E) (x : E) : Prop :=
  ∀ g : I → E → ℝ, (∀ᶠ y in 𝓝 x, ∀ i, ContDiffAt ℝ ∞ (g i) y) →
    (∀ᶠ y in 𝓝 x, ∑ i, g i y • A.X i y = 0) → ∀ i, g i x = 0

/-- Relations for the glued system vanish at all sufficiently late centers. -/
theorem relations_eventually_zero {A : ℕ → System I E} {B : System I E}
    (hv : ∀ n, ‖v n‖ = 1) (hm : B.Matches A v)
    (hmin : ∀ n, (A n).MinimalAt (center v n))
    {g : I → E → ℝ} (hg : ∀ᶠ y in 𝓝 (0 : E), ∀ i, ContDiffAt ℝ ∞ (g i) y)
    (hrel : ∀ᶠ y in 𝓝 (0 : E), ∑ i, g i y • B.X i y = 0) :
    ∀ᶠ n in atTop, ∀ i, g i (center v n) = 0 := by
  filter_upwards [(center_tendsto hv).eventually (eventually_eventually_nhds.mpr hg),
    (center_tendsto hv).eventually (eventually_eventually_nhds.mpr hrel)] with n hn hrel'
  apply hmin n g hn
  obtain ⟨a, ha, hagree⟩ := hm n
  filter_upwards [hagree, hrel'] with y hy h
  have hzero : a • (∑ i, g i y • (A n).X i y) = 0 := by
    rw [Finset.smul_sum]
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hy, smul_comm]
  exact (smul_eq_zero.mp hzero).resolve_left ha.ne'

/-- The minimality criterion passes to the accumulation point by continuity. -/
theorem minimal_at_zero {A : ℕ → System I E} {B : System I E}
    (hv : ∀ n, ‖v n‖ = 1) (hm : B.Matches A v)
    (hmin : ∀ n, (A n).MinimalAt (center v n)) : B.MinimalAt 0 := by
  intro g hg hrel i
  have ht : Tendsto (g i ∘ center v) atTop (𝓝 (g i 0)) :=
    (hg.self_of_nhds i).continuousAt.tendsto.comp (center_tendsto hv)
  apply tendsto_nhds_unique ht
  exact tendsto_const_nhds.congr'
    ((relations_eventually_zero hv hm hmin hg hrel).mono (fun _ h => (h i).symm))

end System

/-! ## Restriction of a local realization in a trivialization -/

/-- All representatives of vector-field germs in the module generated by `X`.
Equality of these sets tests equality of the images on smooth germs. -/
def germSpan (X : I → E → E) (x : E) : Set (E → E) :=
  {Z | ∃ g : I → E → ℝ, (∀ᶠ y in 𝓝 x, ∀ i, ContDiffAt ℝ ∞ (g i) y) ∧
    ∀ᶠ y in 𝓝 x, Z y = ∑ i, g i y • X i y}

theorem germSpan_subset {X Y : I → E → E} {x : E} {a : ℝ}
    (h : ∀ᶠ y in 𝓝 x, ∀ i, X i y = a • Y i y) :
    germSpan X x ⊆ germSpan Y x := by
  rintro Z ⟨g, hg, hZ⟩
  refine ⟨fun i y => g i y * a, ?_, ?_⟩
  · filter_upwards [hg] with y hy
    exact fun i => (hy i).mul contDiffAt_const
  · filter_upwards [h, hZ] with y hy he
    rw [he]
    apply Finset.sum_congr rfl
    intro i _
    rw [hy, mul_smul]

theorem germSpan_eq {X Y : I → E → E} {x : E} {a : ℝ}
    (ha : a ≠ 0) (h : ∀ᶠ y in 𝓝 x, ∀ i, X i y = a • Y i y) :
    germSpan X x = germSpan Y x := by
  refine Subset.antisymm (germSpan_subset h) (germSpan_subset (a := a⁻¹) ?_)
  filter_upwards [h] with y hy
  intro i
  rw [hy, inv_smul_smul₀ ha]

/-- Coordinate of the right-nested bracket of three frame elements. -/
def nested (X : I → E → E) (c : I × I × I → E → ℝ) (x : E) (i j k l : I) : ℝ :=
  fderiv ℝ (c (j, k, l)) x (X i x) + ∑ m, c (j, k, m) x * c (i, m, l) x

/-- Frame equations for an anchor and skew bracket at one point. Smoothness and
the equations will be required on a neighborhood. -/
def FrameAt (X : I → E → E) (c : I × I × I → E → ℝ) (x : E) : Prop :=
  (∀ i, ContDiffAt ℝ ∞ (X i) x) ∧ (∀ t, ContDiffAt ℝ ∞ (c t) x) ∧
  (∀ i j k, c (i, j, k) x = - c (j, i, k) x) ∧
  (∀ i j, lieBracket ℝ (X i) (X j) x = ∑ k, c (i, j, k) x • X k x) ∧
  (∀ i j k l, nested X c x i j k l + nested X c x j k i l + nested X c x k i j l = 0)

/-- A local rank-`r` frame satisfying the Lie algebroid equations with the prescribed
image on germs. Variables outside the neighborhood are unconstrained. -/
def Realizable (X : I → E → E) (r : ℕ) (x : E) : Prop :=
  ∃ (Y : Fin r → E → E) (c : Fin r × Fin r × Fin r → E → ℝ),
    ∀ᶠ y in 𝓝 x, FrameAt Y c y ∧ germSpan X y = germSpan Y y

theorem Realizable.nearby {X : I → E → E} {r : ℕ} {x : E} (h : Realizable X r x) :
    ∀ᶠ y in 𝓝 x, Realizable X r y := by
  obtain ⟨Y, c, hY⟩ := h
  exact hY.eventually_nhds.mono (fun _ hy => ⟨Y, c, hy⟩)

theorem Realizable.of_rescaling {X Z : I → E → E} {r : ℕ} {x : E} {a : ℝ}
    (h : Realizable X r x) (ha : a ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, ∀ i, X i y = a • Z i y) : Realizable Z r x := by
  obtain ⟨Y, c, hY⟩ := h
  refine ⟨Y, c, ?_⟩
  filter_upwards [hY, he.eventually_nhds] with y hy he'
  exact ⟨hy.1, (germSpan_eq ha he').symm.trans hy.2⟩

/-- §7, in a normed chart. Given the lower bound of Theorem B for the models
translated to the centers, together with the relation criterion of Lemma 5.1 there,
construct eight smooth generators with smooth structure functions, supported in the
unit chart, flat and minimal at zero and admitting no finite-rank local frame there. -/
theorem chart_counterexample_of_local_models [ProperSpace E] [HasContDiffBump E]
    (A : ℕ → System (Fin 8) E) (hv : ∀ n, ‖v n‖ = 1)
    (hmin : ∀ n, (A n).MinimalAt (center v n))
    (hlower : ∀ n r, Realizable (A n).X r (center v n) → 8 + 2 * (n + 1) ≤ r) :
    ∃ B : System (Fin 8) E, B.FlatSupported ∧ B.Matches A v ∧ B.OffPatches v ∧ B.MinimalAt 0 ∧
      ∀ r, ¬ Realizable B.X r 0 := by
  obtain ⟨B, hB, hm, hoff⟩ := System.glue A hv
  refine ⟨B, hB, hm, hoff, System.minimal_at_zero hv hm hmin, ?_⟩
  intro r hr
  apply rank_obstruction hv (U := {x | Realizable B.X r x}) hr.nearby r
  intro n hn
  obtain ⟨a, ha, he⟩ := hm n
  exact hlower n r (Realizable.of_rescaling hn ha.ne' he)

/-! ## A nonzero flat annihilator germ (§8)

Instead of fitting supports into the radial gaps, reflect all the balls through
zero. Equal-index balls are separated by the diameter, and the shell argument
still separates every unequal-index pair.
-/

theorem antipodal_disjoint (hv : ∀ n, ‖v n‖ = 1) (m n : ℕ) :
    Disjoint (patch v m) (patch (-v) n) := by
  have hw : ∀ n, ‖(-v) n‖ = 1 := fun n => by simp [hv]
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  rcases lt_trichotomy m n with h | h | h
  · linarith [(shell hv (subset_closure hx)).1, (shell hw (subset_closure hy)).2,
      scale_separation h, scale_pos m]
  · subst n
    have hd := dist_triangle_left (center v m) (center (-v) m) x
    have he : center (-v) m = -center v m := by simp [center]
    have hp : dist (center v m) (center (-v) m) = 2 * scale m := by
      rw [he, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, norm_center hv]
      norm_num
    rw [hp] at hd
    change dist x (center v m) < scale m / 8 at hx
    change dist x (center (-v) m) < scale m / 8 at hy
    linarith [scale_pos m]
  · linarith [(shell hw (subset_closure hy)).1, (shell hv (subset_closure hx)).2,
      scale_separation h, scale_pos n]

/-- A nonzero smooth germ annihilates every generator. Statement about the germ
is expressed by failure to vanish on any neighborhood of the origin. -/
theorem nonzero_annihilator [ProperSpace E] [HasContDiffBump E]
    {B : System I E} (hv : ∀ n, ‖v n‖ = 1) (hoff : B.OffPatches v) :
    ∃ f : E → ℝ, SmoothFlat f ∧ (¬ ∀ᶠ y in 𝓝 (0 : E), f y = 0) ∧
      ∀ x i, f x • B.X i x = 0 := by
  have hw : ∀ n, ‖(-v) n‖ = 1 := fun n => by simp [hv]
  let χ (n : ℕ) : ContDiffBump (center (-v) n) :=
    ⟨scale n / 32, scale n / 16, by linarith [scale_pos n], by linarith [scale_pos n]⟩
  have hs (n : ℕ) (x : E) (hx : x ∉ patch (-v) n) : χ n x = 0 := by
    apply (χ n).zero_of_le_dist
    change scale n / 16 ≤ dist x (center (-v) n)
    change ¬ dist x (center (-v) n) < scale n / 8 at hx
    linarith [scale_pos n]
  choose a ha hb using fun n => shrink (fun _ : Unit => (χ n : E → ℝ))
    (fun _ => (χ n).contDiff) (fun _ => compact_patch (hs n)) n
  let g (n : ℕ) : E → ℝ := a n • (χ n : E → ℝ)
  have hg (n : ℕ) (x : E) (hx : x ∉ patch (-v) n) : g n x = 0 := by simp [g, hs n x hx]
  have hf := scaled_series hw (g := g) (fun n => (χ n).contDiff.const_smul (a n)) hg
    (fun n => hb n (a n) (ha n) le_rfl ())
  refine ⟨_, hf.1, ?_, ?_⟩
  · intro h
    obtain ⟨n, hn⟩ := ((center_tendsto hw).eventually h).exists
    have hne := (patch_eq hw hg (mem_of_mem_nhds (patch_mem_nhds (-v) n))).eq_of_nhds
    change (∑' m, g m (center (-v) n)) = 0 at hn
    change (∑' m, g m (center (-v) n)) = g n (center (-v) n) at hne
    have he : χ n (center (-v) n) = 1 := (χ n).eventuallyEq_one.eq_of_nhds
    rw [hne] at hn
    simp [g, he, (ha n).ne'] at hn
  · intro x i
    by_cases h : ∃ m, x ∈ patch v m
    · obtain ⟨m, hm⟩ := h
      have hz (n : ℕ) : g n x = 0 :=
        hg n x (Set.disjoint_left.mp (antipodal_disjoint hv m n) hm)
      simp [hz]
    · push_neg at h
      rw [hoff x h i, smul_zero]

/-- The leading-coefficient test in §8. A candidate `H` for the first nonzero
homogeneous term of a relation entry must vanish on the entire unit sphere,
given the corresponding Taylor remainder estimate along the chosen sequence. -/
theorem relation_leading_term {A : ℕ → System I E} {B : System I E}
    (u : ℕ → sphere (0 : E) 1) (hu : ∀ N, Dense (u '' Ici N))
    (hm : B.Matches A (fun n => (u n : E)))
    (hmin : ∀ n, (A n).MinimalAt (center (fun n => (u n : E)) n))
    {g : I → E → ℝ} (hg : ∀ᶠ y in 𝓝 (0 : E), ∀ i, ContDiffAt ℝ ∞ (g i) y)
    (hrel : ∀ᶠ y in 𝓝 (0 : E), ∑ i, g i y • B.X i y = 0)
    (i : I) (d : ℕ) {H : sphere (0 : E) 1 → ℝ} (hc : Continuous H)
    (ht : Tendsto (fun n => H (u n) -
      g i (center (fun j => (u j : E)) n) / scale n ^ d) atTop (𝓝 0)) :
    ∀ x, H x = 0 := by
  have hv (n : ℕ) : ‖(u n : E)‖ = 1 :=
    (dist_zero_right (u n : E)).symm.trans (mem_sphere.mp (u n).property)
  apply dense_tails_vanishing hu hc
  apply ht.congr'
  filter_upwards [System.relations_eventually_zero hv hm hmin hg hrel] with n hn
  simp [hn i]

end SingFoli.Accumulation
