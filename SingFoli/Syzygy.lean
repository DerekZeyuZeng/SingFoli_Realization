import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Syzygies and the common annihilator in Sections 5.1–5.2

We work with coefficient arrays of truncated polynomials. The second exponent is
indexed in reverse order, so entry `(x,y)` represents the monomial
`p^x q^(N-1-y)`. With this convention each generator `Fⱼ` occupies one diagonal.
No domain hypothesis is imposed on the coefficient ring. Regularity of the
coordinates in the intended smooth germ ring is a separate analytic input.

The coefficient test in Lemma 5.1 is proved for continuous functions on the
actual eleven-dimensional coordinate space. In the residue calculation,
`Grid N` instead indexes ordinary powers of the two truncated variables.
The passage from smooth syzygies to the reduced coefficient map and the two
weighted actions in `ResidueAction.residue_quotient` remains an input.
-/

noncomputable section

namespace SingFoli.Syzygy

variable {C : Type*} [CommRing C] {a b : C} {N : ℕ}

/-- Multiplication by `a` is injective and multiplication by `b` is injective
modulo `(a)`. These hypotheses suffice even for the longer recurrences. -/
structure RegularPair (a b : C) : Prop where
  cancel : ∀ {x y : C}, a * x = a * y → x = y
  mod_a : ∀ {x : C}, a ∣ b * x → a ∣ x

/-- Distinct formal coordinates give regular pairs over any commutative
coefficient ring. This supplies one concrete instance for the coefficient
calculation, independently of the smooth-germ instance. -/
theorem formal_pair {ι : Type*} {i j : ι} (hij : i ≠ j) :
    RegularPair (MvPowerSeries.X i : MvPowerSeries ι C) (MvPowerSeries.X j) := by
  classical
  have shift (s : ι) (m : ι →₀ ℕ) (φ : MvPowerSeries ι C) :
      MvPowerSeries.coeff C (m + Finsupp.single s 1) (MvPowerSeries.X s * φ) =
        MvPowerSeries.coeff C m φ := by
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, if_pos le_add_self,
      add_tsub_cancel_right, one_mul]
  constructor
  · intro φ ψ he
    apply MvPowerSeries.ext
    intro m
    rw [← shift i m φ, he, shift]
  · intro φ hd
    apply MvPowerSeries.X_dvd_iff.mpr
    intro m hi
    rw [← shift j m φ]
    apply MvPowerSeries.X_dvd_iff.mp hd
    simp [Finsupp.single_apply, hij, hij.symm, hi]

lemma RegularPair.cancel_pow (h : RegularPair a b) (n : ℕ) {x y : C}
    (he : a ^ n * x = a ^ n * y) : x = y := by
  induction n with
  | zero => simpa using he
  | succ n ih =>
    rw [pow_succ', mul_assoc, mul_assoc] at he
    exact ih (h.cancel he)

lemma RegularPair.strip (h : RegularPair a b) (n : ℕ) {x : C}
    (hd : a ∣ b ^ n * x) : a ∣ x := by
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    rw [pow_succ', mul_assoc] at hd
    exact ih (h.mod_a hd)

/-- Solve one homogeneous block in Lemma 5.2. At the induction step, the last
equation forces one further factor of `a` in the previous parameter. -/
theorem solve_block (h : RegularPair a b) (c : ℕ → C) (m : ℕ)
    (hr : ∀ i < m, a * c (i + 1) = b * c i) :
    ∃! u : C, ∀ i ≤ m, c i = a ^ (m - i) * b ^ i * u := by
  induction m with
  | zero =>
    refine ⟨c 0, ?_, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      simp [this]
    · intro u hu
      simpa using (hu 0 le_rfl).symm
  | succ m ih =>
    obtain ⟨v, hv, _⟩ := ih fun i hi => hr i (by omega)
    have last := hr m (by omega)
    rw [hv m le_rfl, Nat.sub_self, pow_zero, one_mul, ← mul_assoc, ← pow_succ'] at last
    obtain ⟨u, rfl⟩ := h.strip (m + 1) (x := v) ⟨c (m + 1), last.symm⟩
    have formula : ∀ i ≤ m + 1, c i = a ^ (m + 1 - i) * b ^ i * u := by
      intro i hi
      by_cases hi' : i ≤ m
      · rw [hv i hi', show m + 1 - i = m - i + 1 by omega, pow_succ]
        ac_rfl
      · have : i = m + 1 := by omega
        rw [this, Nat.sub_self, pow_zero, one_mul]
        apply h.cancel
        rw [last]
        ac_rfl
    refine ⟨u, formula, fun w hw => h.cancel_pow (m + 1) ?_⟩
    simpa using (hw 0 (by omega)).symm.trans (formula 0 (by omega))

/-- Indices of the monomial basis, with reversed `q` exponent. -/
abbrev Grid (N : ℕ) := Fin N × Fin N

/-- Read one coefficient, extending by zero outside the truncation square. -/
def coeff (c : Grid N → C) (x y : ℕ) : C :=
  if hx : x < N then if hy : y < N then c (⟨x, hx⟩, ⟨y, hy⟩) else 0 else 0

@[simp] lemma coeff_fin (c : Grid N → C) (x y : Fin N) :
    coeff c x y = c (x, y) := by simp [coeff, x.isLt, y.isLt]

/-- Multiplication by `pb - qa` modulo `(p^N,q^N)`, in coefficient coordinates. -/
def mulD (a b : C) (c : Grid N → C) (i : Grid N) : C :=
  (if i.1.val = 0 then 0 else b * coeff c (i.1.val - 1) i.2.val) -
    a * coeff c i.1.val (i.2.val + 1)

theorem killed_iff (c : Grid N → C) :
    mulD a b c = 0 ↔
      (∀ y < N, a * coeff c 0 (y + 1) = 0) ∧
      (∀ x y, x + 1 < N → y < N →
        a * coeff c (x + 1) (y + 1) = b * coeff c x y) := by
  constructor
  · intro h
    constructor
    · intro y hy
      simpa [mulD] using congrFun h (⟨0, by omega⟩, ⟨y, hy⟩)
    · intro x y hx hy
      have he := congrFun h (⟨x + 1, hx⟩, ⟨y, hy⟩)
      symm
      simpa [mulD, sub_eq_zero] using he
  · rintro ⟨h₀, h⟩
    funext i
    rcases i with ⟨⟨_ | x, hx⟩, ⟨y, hy⟩⟩
    · simp [mulD, h₀ y hy]
    · simp [mulD, h x y hx hy]

/-- The blocks of total degree below `N-1` vanish. -/
lemma below_diagonal (h : RegularPair a b) {c : Grid N → C} (hc : mulD a b c = 0)
    (x y : ℕ) (hxy : x < y) (hy : y < N) : coeff c x y = 0 := by
  obtain ⟨h₀, hr⟩ := (killed_iff c).mp hc
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => omega
    | succ y => exact h.cancel (by rw [h₀ y (by omega), mul_zero])
  | succ x ih =>
    cases y with
    | zero => omega
    | succ y =>
      apply h.cancel
      rw [hr x y (by omega) (by omega), ih y (by omega) (by omega), mul_zero, mul_zero]

/-- The linear combination `∑ j, u j • Fⱼ` evaluated coefficientwise. -/
def expand (a b : C) (u : Fin N → C) (i : Grid N) : C :=
  if i.2.val ≤ i.1.val then
    a ^ (N - 1 - i.1.val) * b ^ i.2.val *
      u ⟨i.1.val - i.2.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.1.isLt⟩
  else 0

lemma expand_start (u : Fin N → C) (j : Fin N) (z : Fin N) (hz : z.val = 0) :
    expand a b u (j, z) = a ^ (N - 1 - j.val) * u j := by
  simp [expand, hz]

lemma expand_injective (h : RegularPair a b) :
    Function.Injective (expand (N := N) a b) := by
  intro u v huv
  funext j
  let z : Fin N := ⟨0, by have := j.isLt; omega⟩
  have he := congrFun huv (j, z)
  rw [expand_start u j z rfl, expand_start v j z rfl] at he
  exact h.cancel_pow _ he

lemma expand_killed (u : Fin N → C) : mulD a b (expand a b u) = 0 := by
  rw [killed_iff]
  constructor
  · intro y hy
    by_cases ht : y + 1 < N
    · simp [coeff, show 0 < N by omega, ht, expand]
    · simp [coeff, ht]
  · intro x y hx hy
    have hx' : x < N := by omega
    by_cases ht : y + 1 < N
    · by_cases he : y ≤ x
      · simp only [coeff, hx, hx', hy, ht, ↓reduceDIte, ↓reduceIte, expand, Nat.succ_le_succ_iff,
          he, Nat.add_sub_add_right]
        rw [show N - 1 - x = N - 1 - (x + 1) + 1 by omega, pow_succ, pow_succ]
        ac_rfl
      · simp [coeff, hx, hx', ht, hy, expand, he]
    · have he : ¬ y ≤ x := by omega
      simp [coeff, ht, hx, hx', hy, expand, he]

/-- The kernel for one pair is freely parametrized by the `N` diagonals. -/
theorem one_pair (h : RegularPair a b) (c : Grid N → C) :
    mulD a b c = 0 ↔ ∃! u, expand a b u = c := by
  constructor
  · intro hc
    have block (j : Fin N) : ∃ v : C, ∀ i ≤ N - 1 - j.val,
        coeff c (j.val + i) i = a ^ (N - 1 - j.val - i) * b ^ i * v := by
      apply ExistsUnique.exists
      apply solve_block h (fun i => coeff c (j.val + i) i)
      intro i hi
      exact ((killed_iff c).mp hc).2 (j.val + i) i (by omega) (by omega)
    choose u hu using block
    have he : expand a b u = c := by
      funext i
      rcases i with ⟨x,y⟩
      rw [← coeff_fin c x y]
      by_cases hy : y.val ≤ x.val
      · let j : Fin N := ⟨x.val - y.val, by omega⟩
        have eqn := hu j y.val (by dsimp [j]; omega)
        rw [show j.val + y.val = x.val by dsimp [j]; omega,
            show N - 1 - j.val - y.val = N - 1 - x.val by dsimp [j]; omega] at eqn
        simpa only [expand, hy, ↓reduceDIte, ↓reduceIte] using eqn.symm
      · simp [expand, hy, below_diagonal h hc x y (by omega) y.isLt]
    exact ⟨u, he, fun v hv => expand_injective h (hv.trans he.symm)⟩
  · rintro ⟨u, rfl, _⟩
    exact expand_killed u

lemma mulD_smul (r : C) (c : Grid N → C) :
    mulD a b (r • c) = r • mulD a b c := by
  have hs (x y : ℕ) : coeff (r • c) x y = r * coeff c x y := by
    by_cases hx : x < N <;> by_cases hy : y < N <;> simp [coeff, hx, hy]
  funext i
  simp only [mulD, hs, Pi.smul_apply, smul_eq_mul, mul_sub]
  by_cases hi : i.1.val = 0
  · simp [hi, mul_left_comm]
  · simp only [hi, ↓reduceIte]
    congr 1 <;> ac_rfl

variable {a' b' : C}

/-- Simultaneous expansion in the two pairs of variables. This is the matrix
of the `N²` proposed products of generators in the truncated monomial basis. -/
def products (a b a' b' : C) (N : ℕ) :
    (Grid N → C) →ₗ[C] (Grid N → Grid N → C) where
  toFun u p q := expand a b (fun i => expand a' b' (fun j => u (i,j)) q) p
  map_add' u v := by
    funext p q
    simp only [expand, Pi.add_apply]
    split_ifs <;> simp [mul_add]
  map_smul' r u := by
    funext p q
    simp only [expand, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [mul_comm, mul_left_comm, mul_assoc]

theorem products_injective (h : RegularPair a b) (h' : RegularPair a' b') :
    Function.Injective (products a b a' b' N) := by
  intro u v he
  have part (q : Grid N) :
      (fun i => expand a' b' (fun j => u (i,j)) q) =
      (fun i => expand a' b' (fun j => v (i,j)) q) :=
    expand_injective h (funext fun p => congrFun (congrFun he p) q)
  funext p
  rcases p with ⟨i, j⟩
  have hf : expand a' b' (fun k => u (i,k)) = expand a' b' (fun k => v (i,k)) :=
    funext fun q => congrFun (part q) i
  exact congrFun (expand_injective h' hf) j

/-- The coefficient conditions for joint annihilation by `d₁` and `d₂`. -/
def Common (a b a' b' : C) (c : Grid N → Grid N → C) : Prop :=
  (∀ q, mulD a b (fun p => c p q) = 0) ∧ (∀ p, mulD a' b' (c p) = 0)

/-- Lemma 5.2 in coefficient coordinates. After solving in the first pair,
the leading entries on the diagonals recover the second recurrence by cancellation. -/
theorem common_iff_range (h : RegularPair a b) (h' : RegularPair a' b')
    (c : Grid N → Grid N → C) :
    Common a b a' b' c ↔ c ∈ LinearMap.range (products a b a' b' N) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose u hu using fun q => ((one_pair h _).mp (h₁ q)).exists
    have hk (i : Fin N) : mulD a' b' (fun q => u q i) = 0 := by
      let z : Fin N := ⟨0, by have := i.isLt; omega⟩
      have eqn : a ^ (N - 1 - i.val) • (fun q => u q i) = c (i,z) := by
        funext q
        have he := congrFun (hu q) (i,z)
        rw [expand_start _ i z rfl] at he
        exact he
      have hz := h₂ (i, z)
      rw [← eqn, mulD_smul] at hz
      funext q
      apply h.cancel_pow (N - 1 - i.val)
      rw [Pi.zero_apply, mul_zero]
      exact congrFun hz q
    choose v hv using fun i => ((one_pair h' _).mp (hk i)).exists
    refine ⟨fun ij => v ij.1 ij.2, ?_⟩
    funext p q
    change expand a b (fun i => expand a' b' (v i) q) p = _
    simp_rw [hv]
    exact congrFun (hu q) p
  · rintro ⟨u, rfl⟩
    constructor
    · intro q
      exact expand_killed (fun i => expand a' b' (fun j => u (i,j)) q)
    · intro p
      by_cases hp : p.2.val ≤ p.1.val
      · let i : Fin N := ⟨p.1.val - p.2.val, by omega⟩
        have he : products a b a' b' N u p =
            (a ^ (N - 1 - p.1.val) * b ^ p.2.val) • expand a' b' (fun j => u (i,j)) := by
          funext q
          have hpp : p.2 ≤ p.1 := hp
          simp [products, expand, hpp, i]
        rw [he, mulD_smul, expand_killed, smul_zero]
      · have he : products a b a' b' N u p = 0 := by
          funext q
          have hpp : ¬ p.2 ≤ p.1 := hp
          simp [products, expand, hpp]
        rw [he]
        funext q
        simp [mulD, coeff]

/-- A basis of the submodule identified with the common annihilator by
`common_iff_range`. Index `(j,k)` gives precisely the product of the two
diagonal generators, as specified by `productBasis_apply`. -/
def productBasis (h : RegularPair a b) (h' : RegularPair a' b') (N : ℕ) :
    Basis (Grid N) C (LinearMap.range (products a b a' b' N)) :=
  Basis.ofEquivFun (LinearEquiv.ofInjective _ (products_injective h h')).symm

theorem productBasis_apply (h : RegularPair a b) (h' : RegularPair a' b') (i : Grid N) :
    (productBasis h h' N i).val = products a b a' b' N (Pi.single i 1) := by
  rw [productBasis, Basis.coe_ofEquivFun]
  rfl

namespace Origin

open Filter Topology

/-- The coordinates in (5.3), grouped as `(x,y,a,b,z,s₁,s₂)`. -/
abbrev Space := (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ × ℝ × ℝ

/-- Coefficients of a putative relation among the eight fields of (5.3). -/
structure Relation where
  e : Fin 2 → Space → ℝ
  T : Space → ℝ
  U : Space → ℝ
  A : Fin 2 → Space → ℝ
  B : Fin 2 → Space → ℝ

def Relation.ContinuousAtZero (r : Relation) : Prop :=
  ContinuousAt r.T 0 ∧ ContinuousAt r.U 0 ∧ ∀ i,
    ContinuousAt (r.e i) 0 ∧ ContinuousAt (r.A i) 0 ∧ ContinuousAt (r.B i) 0

/-- The `∂z`, `∂aᵢ` and `∂sᵢ` components alone suffice for the conclusion.
The `∂sᵢ` coefficient of the anchor of `T` may be arbitrary. -/
def Relation.Vanishes (r : Relation) (N : ℕ) (extra : Fin 2 → Space → ℝ) (v : Space) : Prop :=
  v.2.2.2.2.1 ^ 2 * r.T v = 0 ∧ ∀ i,
    (v.1 i) ^ 2 * r.e i v = 0 ∧
    ((v.1 i)^2 * v.2.2.2.1 i - (v.2.1 i)^2 * v.2.2.1 i) * r.U v +
      ((v.1 i)^2)^N * r.A i v + ((v.2.1 i)^2)^N * r.B i v + extra i v * r.T v = 0

private def ray (x y b t : ℝ) : Space :=
  (fun _ => x * t, fun _ => y * t, 0, fun _ => b * t, t, 0, 0)

private lemma ray_limit (x y b : ℝ) : Tendsto (ray x y b) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have block (w : ℝ) : Tendsto (fun t : ℝ => fun _ : Fin 2 => w * t)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa using (tendsto_const_nhds (x := w)).mul ht
  exact (block x).prodMk_nhds ((block y).prodMk_nhds (tendsto_const_nhds.prodMk_nhds
    ((block b).prodMk_nhds (ht.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      tendsto_const_nhds)))))

private lemma limit_zero {f : ℝ → ℝ} {c : ℝ}
    (hf : Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 c))
    (hz : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t = 0) : c = 0 :=
  tendsto_nhds_unique hf (tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm))

/-- Coefficient comparison in Lemma 5.1, strengthened to continuous germs.
Restrict to three punctured lines, all with `z=t` so the `T` component vanishes.
On the third line the equation reduces to `U + t^(2N-3) A₀ = 0`. -/
theorem relation_at_origin (r : Relation) (hN : 2 ≤ N) (extra : Fin 2 → Space → ℝ)
    (hc : r.ContinuousAtZero) (hr : ∀ᶠ v in 𝓝 (0 : Space), r.Vanishes N extra v) :
    r.T 0 = 0 ∧ r.U 0 = 0 ∧ ∀ i, r.e i 0 = 0 ∧ r.A i 0 = 0 ∧ r.B i 0 = 0 := by
  obtain ⟨hT,hU,hc⟩ := hc
  have hN' : N ≠ 0 := by omega
  have line (x y b : ℝ) : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      t ≠ 0 ∧ r.T (ray x y b t) = 0 ∧ ∀ i,
      (x*t)^2 * r.e i (ray x y b t) = 0 ∧
      (x*t)^2 * (b*t) * r.U (ray x y b t) +
        ((x*t)^2)^N * r.A i (ray x y b t) + ((y*t)^2)^N * r.B i (ray x y b t) = 0 := by
    filter_upwards [self_mem_nhdsWithin, (ray_limit x y b).eventually hr] with t ht h
    have ht' : t ≠ 0 := ht
    have hz : r.T (ray x y b t) = 0 := (mul_eq_zero.mp h.1).resolve_left (pow_ne_zero _ ht')
    refine ⟨ht', hz, fun i => ⟨(h.2 i).1, ?_⟩⟩
    have he := (h.2 i).2
    rw [hz, mul_zero, add_zero] at he
    simpa [ray] using he
  refine ⟨limit_zero (hT.tendsto.comp (ray_limit 1 0 0))
    ((line 1 0 0).mono fun _ h => h.2.1), ?_, ?_⟩
  · have hp : 0 < 2 * N - 3 := by omega
    have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlim := (hU.tendsto.comp (ray_limit 1 0 1)).add
      ((ht.pow (2 * N - 3)).mul ((hc 0).2.1.tendsto.comp (ray_limit 1 0 1)))
    rw [zero_pow hp.ne', zero_mul, add_zero] at hlim
    apply limit_zero hlim
    filter_upwards [line 1 0 1] with t h
    have he := (h.2.2 0).2
    simp only [one_mul, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_pow hN', add_zero,
      ← pow_mul] at he
    refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 3 h.1)
    simp only [Function.comp_apply, mul_add, ← mul_assoc, ← pow_add,
      show 3 + (2 * N - 3) = 2 * N by omega]
    rw [show t ^ 3 = t ^ 2 * t by rw [← pow_succ]]
    exact he
  · intro i
    obtain ⟨he,hA,hB⟩ := hc i
    refine ⟨limit_zero (he.tendsto.comp (ray_limit 1 0 0)) ?_,
      limit_zero (hA.tendsto.comp (ray_limit 1 0 0)) ?_,
      limit_zero (hB.tendsto.comp (ray_limit 0 1 0)) ?_⟩
    · filter_upwards [line 1 0 0] with t h
      simpa [h.1] using (h.2.2 i).1
    · filter_upwards [line 1 0 0] with t h
      simpa [h.1, hN'] using (h.2.2 i).2
    · filter_upwards [line 0 1 0] with t h
      simpa [h.1, hN'] using (h.2.2 i).2

end Origin

section Residue

variable {k V M : Type*} [Field k] [CharZero k]
  [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]

/-- The two actions on the residue of the common annihilator in its product
basis, as dictated by (5.7), including the terminal zero at either edge. -/
structure ResidueAction (k V : Type*) [Field k] [AddCommGroup V] [Module k V] (N : ℕ) where
  basis : Basis (Grid N) k V
  E₁ : V →ₗ[k] V
  E₂ : V →ₗ[k] V
  first : ∀ x y : Fin N, E₁ (basis (x,y)) =
    if h : x.val + 1 < N then ((N - x.val : ℕ) : k) • basis (⟨x.val+1,h⟩, y) else 0
  second : ∀ x y : Fin N, E₂ (basis (x,y)) =
    if h : y.val + 1 < N then ((N - y.val : ℕ) : k) • basis (x, ⟨y.val+1,h⟩) else 0

/-- The change of basis is diagonal with falling factorial entries. -/
def weight (k : Type*) [Field k] (i : Grid N) : k :=
  (N.descFactorial i.1.val : k) * (N.descFactorial i.2.val : k)

lemma weight_unit (i : Grid N) : IsUnit (weight k i) := by
  apply isUnit_iff_ne_zero.mpr
  refine mul_ne_zero (Nat.cast_ne_zero.mpr ?_) (Nat.cast_ne_zero.mpr ?_)
  · rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  · rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega

namespace ResidueAction

variable (A : ResidueAction k V N)

/-- In this basis both operators act by unweighted shifts. -/
def orbit : Basis (Grid N) k V := A.basis.isUnitSMul weight_unit

lemma orbit_apply (i : Grid N) : A.orbit i = weight k i • A.basis i :=
  Basis.isUnitSMul_apply _ i

lemma orbit_first (x y : Fin N) : A.E₁ (A.orbit (x,y)) =
    if h : x.val + 1 < N then A.orbit (⟨x.val+1,h⟩, y) else 0 := by
  rw [A.orbit_apply, map_smul, A.first]
  split
  · rw [A.orbit_apply, smul_smul]
    simp only [weight, Nat.descFactorial_succ, Nat.cast_mul]
    congr 1
    rw [mul_comm (_ * _) _, ← mul_assoc]
  · exact smul_zero _

lemma orbit_second (x y : Fin N) : A.E₂ (A.orbit (x,y)) =
    if h : y.val + 1 < N then A.orbit (x, ⟨y.val+1,h⟩) else 0 := by
  rw [A.orbit_apply, map_smul, A.second]
  split
  · rw [A.orbit_apply, smul_smul]
    simp only [weight, Nat.descFactorial_succ, Nat.cast_mul]
    congr 1
    rw [mul_assoc, mul_comm (N.descFactorial y.val : k)]
  · exact smul_zero _

lemma orbit_origin [NeZero N] : A.orbit (0,0) = A.basis (0,0) := by
  simp [A.orbit_apply, weight]

/-- An invariant subspace containing the residue of `F₁,₀ F₂,₀` is all of `V`. -/
theorem cyclic [NeZero N] (W : Submodule k V)
    (h₀ : A.basis (0,0) ∈ W)
    (h₁ : ∀ v ∈ W, A.E₁ v ∈ W) (h₂ : ∀ v ∈ W, A.E₂ v ∈ W) : W = ⊤ := by
  have axis (i : ℕ) (hi : i < N) : A.orbit (⟨i,hi⟩,0) ∈ W := by
    induction i with
    | zero => exact A.orbit_origin.symm ▸ h₀
    | succ i ih =>
      have he := h₁ _ (ih (by omega))
      rw [A.orbit_first, dif_pos hi] at he
      exact he
  have full (x : Fin N) (j : ℕ) (hj : j < N) : A.orbit (x,⟨j,hj⟩) ∈ W := by
    induction j with
    | zero => exact axis x x.isLt
    | succ j ih =>
      have he := h₂ _ (ih (by omega))
      rw [A.orbit_second, dif_pos hj] at he
      exact he
  apply top_unique
  intro v _
  rw [← A.orbit.sum_repr v]
  exact W.sum_mem fun i _ => W.smul_mem _ (full i.1 i.2 i.2.isLt)

/-- The monomials of `W_N` in coefficient coordinates. -/
def monomials (k : Type*) [Field k] (N : ℕ) : Basis (Grid N) k (Grid N → k) :=
  Basis.ofEquivFun (LinearEquiv.refl k _)

/-- Multiplication by the first truncated variable. -/
def t₁ (k : Type*) [Field k] (N : ℕ) : (Grid N → k) →ₗ[k] (Grid N → k) :=
  (monomials k N).constr k fun i =>
    if h : i.1.val + 1 < N then monomials k N (⟨i.1.val+1,h⟩, i.2) else 0

/-- Multiplication by the second truncated variable. -/
def t₂ (k : Type*) [Field k] (N : ℕ) : (Grid N → k) →ₗ[k] (Grid N → k) :=
  (monomials k N).constr k fun i =>
    if h : i.2.val + 1 < N then monomials k N (i.1, ⟨i.2.val+1,h⟩) else 0

/-- Extract a coefficient on the truncated square as a linear functional. -/
def atIndex (k : Type*) [Field k] (N i j : ℕ) : (Grid N → k) →ₗ[k] k where
  toFun c := coeff c i j
  map_add' u v := by
    by_cases hi : i < N <;> by_cases hj : j < N <;> simp [coeff, hi, hj]
  map_smul' r u := by
    by_cases hi : i < N <;> by_cases hj : j < N <;> simp [coeff, hi, hj]

omit [CharZero k] in
@[simp] lemma atIndex_apply (u : Grid N → k) (i j : ℕ) :
    atIndex k N i j u = coeff u i j := rfl

omit [CharZero k] in
lemma coeff_monomials (x y : Fin N) (i j : ℕ) :
    coeff (monomials k N (x,y)) i j =
      if i = x.val ∧ j = y.val then 1 else 0 := by
  by_cases hi : i < N
  · by_cases hj : j < N
    · simp [coeff, hi, hj, monomials, Basis.coe_ofEquivFun, Pi.single_apply,
        Prod.mk.injEq, Fin.ext_iff, eq_comm]
    · rw [if_neg (show ¬ (i = x.val ∧ j = y.val) by omega)]
      simp [coeff, hi, hj]
  · rw [if_neg (show ¬ (i = x.val ∧ j = y.val) by omega)]
    simp [coeff, hi]

omit [CharZero k] in
/-- The first shift with its left boundary, in the indexing used in §4. -/
lemma coeff_t₁ (u : Grid N → k) (i j : ℕ) (hi : i < N) :
    coeff (t₁ k N u) i j = if i = 0 then 0 else coeff u (i - 1) j := by
  have he : (atIndex k N i j).comp (t₁ k N) =
      if i = 0 then 0 else atIndex k N (i - 1) j := by
    apply (monomials k N).ext
    rintro ⟨x,y⟩
    rw [LinearMap.comp_apply, t₁, Basis.constr_basis]
    by_cases h : x.val + 1 < N
    · rw [dif_pos h]
      by_cases hz : i = 0
      · rw [if_pos hz, LinearMap.zero_apply]
        change coeff (monomials k N (_, _)) i j = _
        rw [coeff_monomials, if_neg]
        change ¬ (i = x.val + 1 ∧ j = y.val)
        omega
      · rw [if_neg hz]
        change coeff (monomials k N (_, _)) i j = coeff (monomials k N (_, _)) (i-1) j
        rw [coeff_monomials, coeff_monomials]
        change (if i = x.val + 1 ∧ j = y.val then (1 : k) else 0) =
          (if i - 1 = x.val ∧ j = y.val then 1 else 0)
        split_ifs <;> first | rfl | omega
    · rw [dif_neg h, map_zero]
      by_cases hz : i = 0
      · rw [if_pos hz, LinearMap.zero_apply]
      · rw [if_neg hz]
        change 0 = coeff (monomials k N (x, y)) (i-1) j
        rw [coeff_monomials, if_neg]
        omega
  have hv := DFunLike.congr_fun he u
  by_cases hz : i = 0 <;> simp [hz, atIndex] at hv ⊢ <;> exact hv

omit [CharZero k] in
/-- The second shift with its lower boundary, in the indexing used in §4. -/
lemma coeff_t₂ (u : Grid N → k) (i j : ℕ) (hj : j < N) :
    coeff (t₂ k N u) i j = if j = 0 then 0 else coeff u i (j - 1) := by
  have he : (atIndex k N i j).comp (t₂ k N) =
      if j = 0 then 0 else atIndex k N i (j - 1) := by
    apply (monomials k N).ext
    rintro ⟨x,y⟩
    rw [LinearMap.comp_apply, t₂, Basis.constr_basis]
    by_cases h : y.val + 1 < N
    · rw [dif_pos h]
      by_cases hz : j = 0
      · rw [if_pos hz, LinearMap.zero_apply]
        change coeff (monomials k N (_, _)) i j = _
        rw [coeff_monomials, if_neg]
        change ¬ (i = x.val ∧ j = y.val + 1)
        omega
      · rw [if_neg hz]
        change coeff (monomials k N (_, _)) i j = coeff (monomials k N (_, _)) i (j-1)
        rw [coeff_monomials, coeff_monomials]
        change (if i = x.val ∧ j = y.val + 1 then (1 : k) else 0) =
          (if i = x.val ∧ j - 1 = y.val then 1 else 0)
        split_ifs <;> first | rfl | omega
    · rw [dif_neg h, map_zero]
      by_cases hz : j = 0
      · rw [if_pos hz, LinearMap.zero_apply]
      · rw [if_neg hz]
        change 0 = coeff (monomials k N (x, y)) i (j-1)
        rw [coeff_monomials, if_neg]
        omega
  have hv := DFunLike.congr_fun he u
  by_cases hz : j = 0 <;> simp [hz, atIndex] at hv ⊢ <;> exact hv

def coordinates : V ≃ₗ[k] (Grid N → k) := A.orbit.equiv (monomials k N) (Equiv.refl _)

@[simp] theorem coordinates_orbit (i : Grid N) :
    A.coordinates (A.orbit i) = monomials k N i := by
  simp [coordinates]

theorem coordinates_first (v : V) : A.coordinates (A.E₁ v) = t₁ k N (A.coordinates v) := by
  have he : A.coordinates.toLinearMap.comp A.E₁ =
      (t₁ k N).comp A.coordinates.toLinearMap := by
    apply A.orbit.ext
    rintro ⟨x,y⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, A.orbit_first, coordinates_orbit,
      t₁, Basis.constr_basis]
    split <;> simp
  exact DFunLike.congr_fun he v

theorem coordinates_second (v : V) : A.coordinates (A.E₂ v) = t₂ k N (A.coordinates v) := by
  have he : A.coordinates.toLinearMap.comp A.E₂ =
      (t₂ k N).comp A.coordinates.toLinearMap := by
    apply A.orbit.ext
    rintro ⟨x,y⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, A.orbit_second, coordinates_orbit,
      t₂, Basis.constr_basis]
    split <;> simp
  exact DFunLike.congr_fun he v

/-- The last step of Proposition 5.3. Given the reduced coefficient map
and its two equivariance identities, obtain a surjection onto the truncated
coefficient model carrying the distinguished syzygy to the constant monomial. -/
theorem residue_quotient [NeZero N] (f : M →ₗ[k] V) (D₁ D₂ : M →ₗ[k] M) (S : M)
    (hS : f S = A.basis (0,0)) (h₁ : ∀ x, f (D₁ x) = A.E₁ (f x))
    (h₂ : ∀ x, f (D₂ x) = A.E₂ (f x)) :
    ∃ σ : M →ₗ[k] (Grid N → k), Function.Surjective σ ∧
      σ S = monomials k N (0,0) ∧
      (∀ x, σ (D₁ x) = t₁ k N (σ x)) ∧ (∀ x, σ (D₂ x) = t₂ k N (σ x)) := by
  have hf : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply A.cyclic (LinearMap.range f) ⟨S, hS⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨D₁ x, h₁ x⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨D₂ x, h₂ x⟩
  refine ⟨A.coordinates.toLinearMap.comp f, A.coordinates.surjective.comp hf, ?_, ?_, ?_⟩
  · change A.coordinates (f S) = _
    rw [hS, ← A.orbit_origin, coordinates_orbit]
  · intro x
    change A.coordinates (f (D₁ x)) = _
    rw [h₁]
    exact A.coordinates_first _
  · intro x
    change A.coordinates (f (D₂ x)) = _
    rw [h₂]
    exact A.coordinates_second _

end ResidueAction

end Residue

end SingFoli.Syzygy
