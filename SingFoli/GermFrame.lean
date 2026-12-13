import SingFoli.SmoothGerm
import SingFoli.FrameModel
import SingFoli.GeneratorRank

/-!
# Passing from smooth local frames to Lie–Rinehart presentations

The source and target generating families may have different cardinalities.
Neighborhood identities identify their anchor images as modules of derivations.
The cyclic identities on the realizing frame give strict Jacobi equations
on the germ coefficients.
-/

noncomputable section

open Filter VectorField
open scoped Topology ContDiff

namespace SingFoli.GermFrame

open SingFoli.Accumulation SingFoli.Syzygy.Origin SingFoli.SmoothGerm SingFoli.FrameModel

variable {I : Type} [Fintype I]

/-- Representatives of a finite linear combination are smooth near the origin. -/
theorem combination_smooth (u : I → R) (X : I → Space → Space) (hX : ∀ i, SmoothNear (X i)) :
    SmoothNear (fun y => ∑ i, rep (u i) y • X i y) := by
  filter_upwards [eventually_all.mpr hX, eventually_all.mpr (fun i => rep_smooth (u i))]
    with y hY hu
  exact ContDiffAt.sum (f := fun i z => rep (u i) z • X i z)
    (fun i _ => (hu i).smul (hY i))

/-- A linear combination of fields induces the corresponding linear
combination of derivations. Only a germ identity is needed. -/
theorem D_linear (u : I → R) (X : I → Space → Space) (hX : ∀ i, SmoothNear (X i))
    (Z : Space → Space) (hZ : SmoothNear Z)
    (hz : ∀ᶠ y in 𝓝 (0 : Space), Z y = ∑ i, rep (u i) y • X i y) (f : R) :
    D Z hZ f = ∑ i, u i * D (X i) (hX i) f := by
  have h (i : I) : ∀ᶠ y in 𝓝 (0 : Space),
      rep (u i * D (X i) (hX i) f) y = rep (u i) y * fderiv ℝ (rep f) y (X i y) := by
    filter_upwards [rep_mul (u i) (D (X i) (hX i) f), rep_D (X i) (hX i) f] with y hm hd
    rw [hm, hd]
  apply SmoothGerm.ext
  filter_upwards [rep_D Z hZ f, rep_sum (fun i => u i * D (X i) (hX i) f),
    eventually_all.mpr h, hz] with y hd hs hy he
  rw [hd, hs, he, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hy i, map_smul, smul_eq_mul]

/-- Germ coefficients from a smooth table, with no Jacobi requirement. -/
def localFrame (X : I → Space → Space) (c : I × I × I → Space → ℝ)
    (hX : ∀ i, SmoothNear (X i)) (hC : ∀ t, SmoothNear (c t))
    (sk : ∀ᶠ y in 𝓝 (0 : Space), ∀ i j k, c (i,j,k) y = -c (j,i,k) y)
    (hc : ∀ᶠ y in 𝓝 (0 : Space), ∀ i j,
      lieBracket ℝ (X i) (X j) y = ∑ k, c (i,j,k) y • X k y) : Frame R I where
  D i := D (X i) (hX i)
  c i j k := mk (c (i,j,k)) (hC _)
  skew i j k := by
    apply SmoothGerm.ext
    filter_upwards [rep_mk (c (i,j,k)) (hC _), rep_neg (mk (c (j,i,k)) (hC _)),
      rep_mk (c (j,i,k)) (hC _), sk] with y h1 h2 h3 h
    rw [h1, h2, h3, h i j k]
  compatible i j f := by
    rw [← Derivation.commutator_apply, D_lie]
    symm
    apply D_linear (fun k => mk (c (i,j,k)) (hC _)) X hX
    filter_upwards [hc, eventually_all.mpr (fun k => rep_mk (c (i,j,k)) (hC _))] with y h he
    rw [h i j]
    exact Finset.sum_congr rfl fun k _ => by rw [he k]

/-- A point leaf makes the action of every frame derivation vanish
after applying the residue map. -/
theorem point_of_zero (F : Frame R I) (X : I → Space → Space) (hX : ∀ i, SmoothNear (X i))
    (hD : ∀ i, F.D i = D (X i) (hX i)) (h0 : ∀ i, X i 0 = 0) :
    F.Point ε := by
  intro i f
  rw [hD, ε_apply, (rep_D (X i) (hX i) f).self_of_nhds]
  change fderiv ℝ (rep f) 0 (X i 0) = 0
  rw [h0, map_zero]

/-- Evaluation of a nested frame bracket agrees with taking its germ. -/
theorem rep_nested (F : Frame R I) (X : I → Space → Space) (c : I × I × I → Space → ℝ)
    (hX : ∀ i, SmoothNear (X i)) (hC : ∀ t, SmoothNear (c t))
    (hD : ∀ i, F.D i = D (X i) (hX i)) (he : ∀ i j k, F.c i j k = mk (c (i,j,k)) (hC _))
    (i j k l : I) :
    ∀ᶠ y in 𝓝 (0 : Space), rep (F.nested i j k l) y = nested X c y i j k l := by
  have hm (m : I) : ∀ᶠ y in 𝓝 (0 : Space),
      rep (F.c j k m * F.c i m l) y = c (j,k,m) y * c (i,m,l) y := by
    filter_upwards [rep_mul (F.c j k m) (F.c i m l),
      rep_mk (c (j,k,m)) (hC _), rep_mk (c (i,m,l)) (hC _)] with y h h1 h2
    rw [h, he, he, h1, h2]
  have hd : ∀ᶠ y in 𝓝 (0 : Space),
      rep (F.D i (F.c j k l)) y = fderiv ℝ (c (j,k,l)) y (X i y) := by
    rw [hD, he, D_mk]
    exact rep_mk _ _
  unfold Frame.nested
  filter_upwards [rep_add (F.D i (F.c j k l)) (∑ m, F.c j k m * F.c i m l), hd,
    rep_sum (fun m => F.c j k m * F.c i m l), eventually_all.mpr hm] with y ha h1 hs h2
  rw [ha, h1, hs, nested]
  exact congrArg _ (Finset.sum_congr rfl (fun m _ => h2 m))

theorem strict_of_frame (F : Frame R I) (X : I → Space → Space) (c : I × I × I → Space → ℝ)
    (hX : ∀ i, SmoothNear (X i)) (hC : ∀ t, SmoothNear (c t))
    (hD : ∀ i, F.D i = D (X i) (hX i)) (he : ∀ i j k, F.c i j k = mk (c (i,j,k)) (hC _))
    (hj : ∀ᶠ y in 𝓝 (0 : Space), FrameAt X c y) : F.Strict := by
  intro i j k l
  have hn := rep_nested F X c hX hC hD he
  apply SmoothGerm.ext
  filter_upwards [rep_add (F.nested i j k l + F.nested j k i l) (F.nested k i j l),
    rep_add (F.nested i j k l) (F.nested j k i l), hn i j k l, hn j k i l, hn k i j l,
    rep_zero, hj] with y h1 h2 h3 h4 h5 hz hy
  rw [h1, h2, h3, h4, h5, hz]
  exact hy.2.2.2.2 i j k l

variable {m r : ℕ}

/-- Inclusion of smooth spans gives inclusion of the images of the germ anchors. -/
theorem range_le (F : Frame R (Fin m)) (G : Frame R (Fin r))
    (X : Fin m → Space → Space) (Y : Fin r → Space → Space)
    (hX : ∀ i, SmoothNear (X i)) (hY : ∀ j, SmoothNear (Y j))
    (hx : ∀ i, F.D i = D (X i) (hX i)) (hy : ∀ j, G.D j = D (Y j) (hY j))
    (h : germSpan X 0 ⊆ germSpan Y 0) :
    LinearMap.range F.rho ≤ LinearMap.range G.rho := by
  obtain ⟨g, hg, he⟩ := germSpan_comparison h
  let s (i : Fin m) (j : Fin r) := mk (g i j) (hg.mono (fun _ hi => hi i j))
  have row (i : Fin m) (f : R) : F.D i f = ∑ j, s i j * G.D j f := by
    simp only [hx, hy]
    apply D_linear (s i) Y hY
    filter_upwards [he, eventually_all.mpr (fun j =>
      rep_mk (g i j) (hg.mono (fun _ hi => hi i j)))] with y hf hr
    rw [hf i]
    exact Finset.sum_congr rfl fun j _ => by simp only [s, hr j]
  rintro _ ⟨u,rfl⟩
  refine ⟨fun j => ∑ i, u i * s i j, ?_⟩
  apply Derivation.ext
  intro f
  rw [G.rho_apply, F.rho_apply]
  simp only [row, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Retain the specified skew structure functions of a smooth system. -/
def system (A : System (Fin m) Space)
    (sk : ∀ i j k x, A.c (i,j,k) x = - A.c (j,i,k) x) : Frame R (Fin m) :=
  localFrame A.X A.c (fun i => Eventually.of_forall fun _ => (A.smoothX i).contDiffAt)
    (fun t => Eventually.of_forall fun _ => (A.smoothC t).contDiffAt)
    (Eventually.of_forall fun y i j k => sk i j k y)
    (Eventually.of_forall fun y i j => A.bracket i j y)

variable (A : System (Fin m) Space) (sk : ∀ i j k x, A.c (i,j,k) x = - A.c (j,i,k) x)

theorem system_point (h0 : ∀ i, A.X i 0 = 0) : (system A sk).Point ε :=
  point_of_zero _ A.X (fun i => Eventually.of_forall fun _ => (A.smoothX i).contDiffAt)
    (fun _ => rfl) h0

theorem rho_system (u : Fin m → R) :
    (system A sk).rho u = D (fun x => ∑ i, rep (u i) x • A.X i x)
      (combination_smooth u A.X (fun i => Eventually.of_forall fun _ => (A.smoothX i).contDiffAt)) := by
  apply Derivation.ext
  intro f
  rw [Frame.rho_apply]
  exact (D_linear u A.X (fun i => Eventually.of_forall fun _ => (A.smoothX i).contDiffAt)
    _ _ (Eventually.of_forall fun _ => rfl) f).symm

/-- A smooth realization gives a strict presentation of the very same
module of germs, with the action vanishing on the residue field. -/
theorem of_realizable (h0 : ∀ i, A.X i 0 = 0) (h : Realizable A.X r 0) :
    ∃ B : Frame R (Fin r), B.Point ε ∧ B.Strict ∧
      LinearMap.range B.rho = LinearMap.range (system A sk).rho := by
  obtain ⟨Y, c, hY⟩ := h
  have hf := hY.mono (fun _ hy => hy.1)
  have eq := hY.self_of_nhds.2
  have sy : ∀ j, SmoothNear (Y j) := fun j => hf.mono (fun _ hf' => hf'.1 j)
  have sc : ∀ t, SmoothNear (c t) := fun t => hf.mono (fun _ hf' => hf'.2.1 t)
  have sx : ∀ i, SmoothNear (A.X i) := fun i => Eventually.of_forall fun _ => (A.smoothX i).contDiffAt
  let B := localFrame Y c sy sc (hf.mono (fun _ hy => hy.2.2.1)) (hf.mono (fun _ hy => hy.2.2.2.1))
  have hy0 : ∀ j, Y j 0 = 0 := by
    obtain ⟨g, _, he⟩ := germSpan_comparison eq.symm.subset
    intro j
    rw [he.self_of_nhds j]
    simp [h0]
  exact ⟨B, point_of_zero B Y sy (fun _ => rfl) hy0,
    strict_of_frame B Y c sy sc (fun _ => rfl) (fun _ _ _ => rfl) hf,
    le_antisymm
      (range_le B (system A sk) Y A.X sy sx (fun _ => rfl) (fun _ => rfl) eq.symm.subset)
      (range_le (system A sk) B A.X Y sx sy (fun _ => rfl) (fun _ => rfl) eq.subset)⟩

end SingFoli.GermFrame
