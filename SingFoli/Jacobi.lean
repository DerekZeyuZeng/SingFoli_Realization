import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Tactic.Abel

/-!
# Jacobiators and the obstruction on the first syzygies

We use the right-nested convention of §§2–3 of *A smooth singular foliation
with no local finite-rank Lie algebroid realization*. All differentials below
are written on arguments, so that their signs can be checked without fixing
an exterior algebra implementation.
-/

namespace SingFoli.Jacobi

variable {H L G V : Type*} [AddCommGroup H] [AddCommGroup L] [AddCommGroup V]

/-- An alternating biadditive operation. The Jacobi identity is deliberately absent. -/
structure Alternating (b : H → H → H) : Prop where
  add : ∀ x y z, b x (y + z) = b x y + b x z
  skew : ∀ x y, b x y = -b y x
  diag : ∀ x, b x x = 0

variable {b : H → H → H}

theorem Alternating.hom (hb : Alternating b) (x : H) :
    ∃ f : H →+ H, ∀ y, f y = b x y :=
  ⟨AddMonoidHom.mk' (b x) (hb.add x), by intro y; rfl⟩

theorem Alternating.neg (hb : Alternating b) (x y : H) : b x (-y) = -b x y := by
  obtain ⟨f, hf⟩ := hb.hom x
  rw [← hf, map_neg, hf]

theorem Alternating.sub (hb : Alternating b) (x y z : H) :
    b x (y - z) = b x y - b x z := by
  rw [sub_eq_add_neg, hb.add, hb.neg, ← sub_eq_add_neg]

theorem Alternating.add_left (hb : Alternating b) (x y z : H) :
    b (x + y) z = b x z + b y z := by
  rw [hb.skew, hb.add, hb.skew z x, hb.skew z y]
  abel

/-- The right-nested Jacobiator. -/
def J (b : H → H → H) (x y z : H) : H := b x (b y z) + b y (b z x) + b z (b x y)

theorem cyclic (b : H → H → H) (x y z : H) : J b x y z = J b y z x := by
  unfold J
  ac_rfl

theorem curvature (hb : Alternating b) (x y z : H) :
    J b x y z = b x (b y z) - b y (b x z) - b (b x y) z := by
  rw [J, hb.skew z x, hb.neg, hb.skew z (b x y)]
  abel

/-- Degree two Chevalley–Eilenberg differential, in cyclic form on alternating cochains. -/
def d₂ (br : G → G → G) (act : G → V → V) (f : G → G → V) (x y z : G) : V :=
  act x (f y z) + f x (br y z) +
    (act y (f z x) + f y (br z x)) + (act z (f x y) + f z (br x y))


/-- Naturality under a coefficient morphism, the cochain step used in (3.3)
and in applying Proposition 5.3. No surjectivity of the coefficient map is needed. -/
theorem coefficients {W : Type*} [AddCommGroup W]
    (br : G → G → G) (act : G → V → V) (act' : G → W → W)
    (σ : V →+ W) (hσ : ∀ x v, σ (act x v) = act' x (σ v))
    (D : G → G → V) (x y z : G) :
    σ (d₂ br act D x y z) = d₂ br act' (fun u v => σ (D u v)) x y z := by
  simp only [d₂, map_add, hσ]

/-- Degree three Chevalley–Eilenberg differential. -/
def d₃ (br : G → G → G) (act : G → V → V) (f : G → G → G → V) (w x y z : G) : V :=
  act w (f x y z) - act x (f w y z) + act y (f w x z) - act z (f w x y) -
    f (br w x) y z + f (br w y) x z - f (br w z) x y -
    f (br x y) w z + f (br x z) w y - f (br y z) w x

/-- The insertion identity used in §2.3 and Proposition 3.1. -/
theorem insertion (hb : Alternating b) (w x y z : H) : d₃ b b (J b) w x y z = 0 := by
  simp only [d₃, J, hb.add, hb.skew (b w x) y, hb.skew (b w y) x, hb.skew (b w z) x,
    hb.skew (b x y) w, hb.skew (b x z) w, hb.skew (b y z) w,
    hb.skew z x, hb.skew z w, hb.skew y w, hb.skew (b y z) (b w x),
    hb.skew (b x z) (b w y), hb.skew (b x y) (b w z), hb.neg]
  abel

/-- The exact change of Jacobiator, retaining the quadratic term before reduction. -/
theorem deformation {φ : H → H → H} (hb : Alternating b) (hφ : Alternating φ) (x y z : H) :
    J (fun u v => b u v + φ u v) x y z =
      J b x y z + d₂ b b φ x y z + J φ x y z := by
  simp only [J, hb.add, hφ.add, d₂]
  abel

/-- Relative strictification at the last stage of Theorem 2.2 for a given
central correction. Its self-insertions vanish because it factors through the quotient. -/
theorem central_correction {φ : H → H → H} (hb : Alternating b) (hφ : Alternating φ)
    (hc : ∀ x y z, φ x (φ y z) = 0) :
    (∀ x y z, J (fun u v => b u v + φ u v) x y z = 0) ↔
    ∀ x y z, d₂ b b φ x y z = -J b x y z := by
  have h0 (x y z : H) : J φ x y z = 0 := by simp [J, hc]
  simp only [deformation hb hφ, h0, add_zero, add_eq_zero_iff_neg_eq]
  constructor <;> intro h x y z <;> exact (h x y z).symm

/-- Defect of a lift of presentations, as in Proposition 3.2. -/
def defect (b : H → H → H) (a : L → L → L) (T : L → H) (x y : L) : H :=
  b (T x) (T y) - T (a x y)

/-- Comparison before strictification (Remark 3.3), also for a source bracket
whose Jacobiator is nonzero. No bracket compatibility is required of the lift. -/
theorem comparison (hb : Alternating b) (a : L → L → L) (T : L →+ H) (x y z : L) :
    J b (T x) (T y) (T z) - T (J a x y z) =
      d₂ a (fun u => b (T u)) (defect b a T) x y z := by
  simp only [J, d₂, defect, hb.sub, map_add]
  abel

theorem strict_comparison (hb : Alternating b) {a : L → L → L}
    (ha : ∀ x y z, J a x y z = 0) (T : L →+ H) (x y z : L) :
    J b (T x) (T y) (T z) = d₂ a (fun u => b (T u)) (defect b a T) x y z := by
  simpa only [ha, map_zero, sub_zero] using comparison hb a T x y z

omit [AddCommGroup L] in
/-- The term quadratic in a change of lift vanishes modulo the maximal ideal
when the new summand maps into the kernel of a minimal cover. -/
theorem change_lift (hb : Alternating b) (a : L → L → L) (T S : L → H) (x y : L) :
    defect b a (fun u => T u + S u) x y - defect b a T x y =
      b (T x) (S y) - b (T y) (S x) - S (a x y) + b (S x) (S y) := by
  rw [defect, defect, hb.add, hb.add_left, hb.add_left, hb.skew (S x) (T y)]
  abel

open scoped Pointwise

variable {R : Type*} [CommRing R] [Module R H] [Module R L] {I : Ideal R}

/-- Algebraic data of a presentation at a point leaf. The submodule `K` is
the kernel of the cover. Stability of `K` and membership of the Jacobiator in
`K` are the two consequences of the Lie bracket on the quotient that we need.
The source of a comparison need not be a minimal presentation. -/
structure Cover (I : Ideal R) (H : Type*) [AddCommGroup H] [Module R H] where
  K : Submodule R H
  br : H → H → H
  alt : Alternating br
  symbol : H → R → R
  leibniz : ∀ x y r, br x (r • y) = r • br x y + symbol x r • y
  anchor : ∀ x y r, symbol (br x y) r = symbol x (symbol y r) - symbol y (symbol x r)
  point : ∀ x r, symbol x r ∈ I
  vertical : ∀ k ∈ K, ∀ r, symbol k r = 0
  stable : ∀ x k, k ∈ K → br x k ∈ K
  jac : ∀ x y z, J br x y z ∈ K

abbrev Fiber (I : Ideal R) (H : Type*) [AddCommGroup H] [Module R H] :=
  H ⧸ I • (⊤ : Submodule R H)

abbrev red (I : Ideal R) {H : Type*} [AddCommGroup H] [Module R H] :
    H →ₗ[R] Fiber I H := (I • (⊤ : Submodule R H)).mkQ

theorem red_surj (I : Ideal R) : Function.Surjective (red I (H := H)) :=
  Submodule.mkQ_surjective _

theorem red_eq {x y : H} : red I x = red I y ↔ x - y ∈ I • (⊤ : Submodule R H) :=
  Submodule.Quotient.eq _

theorem red_K_eq {K : Submodule R H} {k k' : K} :
    red I k = red I k' ↔ (k : H) - (k' : H) ∈ I • K :=
  red_eq.trans (Submodule.mem_smul_top_iff I K (k - k'))

noncomputable section

/-- Representatives serve only to define the functions on quotients. Their
computation rules on arbitrary representatives are proved below. -/
private def rep (x : Fiber I H) : H := Function.surjInv (red_surj I) x

private theorem red_rep (x : Fiber I H) : red I (rep x) = x :=
  Function.surjInv_eq (red_surj I) x

private theorem diff_mem (x : H) : rep (red I x) - x ∈ I • (⊤ : Submodule R H) :=
  red_eq.mp (red_rep _)

namespace Cover

variable (C : Cover I H)

/-- This is the condition `K ⊆ I H` in (3.1). -/
def Minimal : Prop := C.K ≤ I • (⊤ : Submodule R H)

/-- Cancellation of the symbol terms in the Jacobiator. -/
theorem jac_smul (x y z : H) (r : R) :
    J C.br x y (r • z) = r • J C.br x y z := by
  simp only [curvature C.alt, C.leibniz, C.alt.add, C.anchor, sub_smul, smul_sub]
  abel

theorem jac_sub (x y z t : H) :
    J C.br x y (z - t) = J C.br x y z - J C.br x y t := by
  simp only [curvature C.alt, C.alt.sub]
  abel

theorem jac_small (x y z : H) (hz : z ∈ I • (⊤ : Submodule R H)) :
    J C.br x y z ∈ I • C.K := by
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro r hr t _
    rw [C.jac_smul]
    exact Submodule.smul_mem_smul hr (C.jac x y t)
  · intro u v hu hv
    have h : J C.br x y (u + v) = J C.br x y u + J C.br x y v := by
      simp only [curvature C.alt, C.alt.add]
      abel
    rw [h]
    exact add_mem hu hv

theorem br_small (x y : H) (hy : y ∈ I • (⊤ : Submodule R H)) :
    C.br x y ∈ I • (⊤ : Submodule R H) := by
  refine Submodule.smul_induction_on hy ?_ ?_
  · intro r hr t ht
    rw [C.leibniz]
    exact add_mem (Submodule.smul_mem_smul hr Submodule.mem_top)
      (Submodule.smul_mem_smul (C.point x r) ht)
  · intro u v hu hv
    rw [C.alt.add]
    exact add_mem hu hv

theorem br_small_K (x k : H) (hk : k ∈ I • C.K) : C.br x k ∈ I • C.K := by
  refine Submodule.smul_induction_on hk ?_ ?_
  · intro r hr t ht
    rw [C.leibniz]
    exact add_mem (Submodule.smul_mem_smul hr (C.stable _ _ ht))
      (Submodule.smul_mem_smul (C.point x r) ht)
  · intro u v hu hv
    rw [C.alt.add]
    exact add_mem hu hv

theorem br_K_small (k x : H) (hk : k ∈ C.K) (hx : x ∈ I • (⊤ : Submodule R H)) :
    C.br k x ∈ I • C.K := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr t _
    rw [C.leibniz, C.vertical k hk, zero_smul, add_zero, C.alt.skew]
    exact Submodule.smul_mem_smul hr (neg_mem (C.stable _ _ hk))
  · intro u v hu hv
    rw [C.alt.add]
    exact add_mem hu hv

/-- The bracket on the isotropy fiber. -/
def bracket (x y : Fiber I H) := red I (C.br (rep x) (rep y))

theorem bracket_red (x y : H) :
    C.bracket (red I x) (red I y) = red I (C.br x y) := by
  unfold bracket
  trans red I (C.br (rep (red I x)) y)
  · rw [red_eq, ← C.alt.sub]
    exact C.br_small _ _ (diff_mem _)
  · rw [red_eq, C.alt.skew _ y, C.alt.skew x y, neg_sub_neg, ← neg_sub, ← C.alt.sub]
    exact neg_mem (C.br_small _ _ (diff_mem _))

theorem bracket_jacobi (hC : C.Minimal) (x y z : Fiber I H) : J C.bracket x y z = 0 := by
  obtain ⟨a, rfl⟩ := red_surj I x
  obtain ⟨b, rfl⟩ := red_surj I y
  obtain ⟨c, rfl⟩ := red_surj I z
  simp only [J, C.bracket_red, ← map_add]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hC (C.jac a b c))

/-- The action on first syzygies before reduction. -/
def actK (x : H) (k : C.K) : C.K := ⟨C.br x k, C.stable _ _ k.property⟩

def action (x : Fiber I H) (k : Fiber I C.K) := red I (C.actK (rep x) (rep k))

theorem action_red (x : H) (k : C.K) :
    C.action (red I x) (red I k) = red I (C.actK x k) := by
  unfold action
  trans red I (C.actK (rep (red I x)) k)
  · rw [red_K_eq]
    change C.br _ _ - C.br _ _ ∈ I • C.K
    rw [← C.alt.sub]
    exact C.br_small_K _ _ (red_K_eq.mp (red_rep _))
  · rw [red_K_eq]
    change C.br _ _ - C.br _ _ ∈ I • C.K
    rw [C.alt.skew _ (k : H), C.alt.skew x k, neg_sub_neg, ← neg_sub, ← C.alt.sub]
    exact neg_mem (C.br_K_small _ _ k.property (diff_mem _))

/-- Flatness of the induced action, Proposition 3.1. -/
theorem flat (hC : C.Minimal) (x y : Fiber I H) (k : Fiber I C.K) :
    C.action x (C.action y k) - C.action y (C.action x k) = C.action (C.bracket x y) k := by
  obtain ⟨u, rfl⟩ := red_surj I x
  obtain ⟨v, rfl⟩ := red_surj I y
  obtain ⟨t, rfl⟩ := red_surj I k
  simp only [C.action_red, C.bracket_red, ← map_sub]
  rw [red_K_eq]
  change C.br u (C.br v t) - C.br v (C.br u t) - C.br (C.br u v) t ∈ I • C.K
  rw [← curvature C.alt]
  exact C.jac_small _ _ _ (hC t.property)

def jacK (x y z : H) : C.K := ⟨J C.br x y z, C.jac x y z⟩

/-- The ternary cochain in Proposition 3.1. -/
def ternary (x y z : Fiber I H) := red I (C.jacK (rep x) (rep y) (rep z))

theorem ternary_red (x y z : H) :
    C.ternary (red I x) (red I y) (red I z) = red I (C.jacK x y z) := by
  have last (u v t : H) : red I (C.jacK u v (rep (red I t))) = red I (C.jacK u v t) := by
    rw [red_K_eq]
    change J C.br u v _ - J C.br u v t ∈ I • C.K
    rw [← C.jac_sub]
    exact C.jac_small _ _ _ (diff_mem _)
  have rot (u v t : H) : C.jacK u v t = C.jacK v t u := Subtype.ext (cyclic C.br u v t)
  unfold ternary
  rw [last, rot, last, rot, last, rot]

/-- Proposition 3.1, the cocycle equation on the actual quotient modules. -/
theorem cocycle (w x y z : Fiber I H) : d₃ C.bracket C.action C.ternary w x y z = 0 := by
  obtain ⟨a, rfl⟩ := red_surj I w
  obtain ⟨b, rfl⟩ := red_surj I x
  obtain ⟨c, rfl⟩ := red_surj I y
  obtain ⟨d, rfl⟩ := red_surj I z
  simp only [d₃, C.bracket_red, C.ternary_red, C.action_red, ← map_add, ← map_sub]
  rw [← map_zero (red I (H := C.K))]
  apply congrArg (red I (H := C.K))
  apply Subtype.ext
  exact insertion C.alt a b c d

/-- The reduced bracket is alternating and biadditive. -/
theorem bracket_alt : Alternating C.bracket := by
  constructor
  · intro x y z
    obtain ⟨a, rfl⟩ := red_surj I x
    obtain ⟨b, rfl⟩ := red_surj I y
    obtain ⟨c, rfl⟩ := red_surj I z
    rw [← map_add, C.bracket_red, C.bracket_red, C.bracket_red, C.alt.add, map_add]
  · intro x y
    obtain ⟨a, rfl⟩ := red_surj I x
    obtain ⟨b, rfl⟩ := red_surj I y
    rw [C.bracket_red, C.bracket_red, C.alt.skew, map_neg]
  · intro x
    obtain ⟨a, rfl⟩ := red_surj I x
    rw [C.bracket_red, C.alt.diag, map_zero]

theorem bracket_smul (x y : Fiber I H) (r : R) :
    C.bracket x (r • y) = r • C.bracket x y := by
  obtain ⟨a, rfl⟩ := red_surj I x
  obtain ⟨b, rfl⟩ := red_surj I y
  rw [← map_smul, C.bracket_red, C.bracket_red, C.leibniz, map_add, map_smul]
  have h : red I (C.symbol a r • b) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul (C.point _ _) Submodule.mem_top)
  rw [h, add_zero]

theorem action_add (x : Fiber I H) (k l : Fiber I C.K) :
    C.action x (k + l) = C.action x k + C.action x l := by
  obtain ⟨a, rfl⟩ := red_surj I x
  obtain ⟨b, rfl⟩ := red_surj I k
  obtain ⟨c, rfl⟩ := red_surj I l
  rw [← map_add, C.action_red, C.action_red, C.action_red, ← map_add]
  exact congrArg (red I) (Subtype.ext (C.alt.add a b c))

theorem action_smul (x : Fiber I H) (k : Fiber I C.K) (r : R) :
    C.action x (r • k) = r • C.action x k := by
  obtain ⟨a, rfl⟩ := red_surj I x
  obtain ⟨b, rfl⟩ := red_surj I k
  rw [← map_smul, C.action_red, C.action_red, ← map_smul, red_K_eq]
  change C.br a (r • (b : H)) - r • C.br a b ∈ I • C.K
  rw [C.leibniz, add_sub_cancel_left]
  exact Submodule.smul_mem_smul (C.point a r) b.property

theorem action_add_left (x y : Fiber I H) (k : Fiber I C.K) :
    C.action (x + y) k = C.action x k + C.action y k := by
  obtain ⟨a, rfl⟩ := red_surj I x
  obtain ⟨b, rfl⟩ := red_surj I y
  obtain ⟨c, rfl⟩ := red_surj I k
  rw [← map_add, C.action_red, C.action_red, C.action_red, ← map_add]
  exact congrArg (red I) (Subtype.ext (C.alt.add_left a b c))

theorem action_smul_left (x : Fiber I H) (k : Fiber I C.K) (r : R) :
    C.action (r • x) k = r • C.action x k := by
  obtain ⟨a, rfl⟩ := red_surj I x
  obtain ⟨b, rfl⟩ := red_surj I k
  rw [← map_smul, C.action_red, C.action_red, ← map_smul]
  apply congrArg (red I (H := C.K))
  apply Subtype.ext
  change C.br (r • a) b = r • C.br a b
  rw [C.alt.skew, C.leibniz, C.vertical _ b.property, zero_smul, add_zero, C.alt.skew a b,
    smul_neg]

theorem ternary_cyclic (x y z : Fiber I H) :
    C.ternary x y z = C.ternary y z x := by
  unfold ternary
  exact congrArg (red I) (Subtype.ext (cyclic C.br _ _ _))

theorem ternary_diag (x y : Fiber I H) : C.ternary x x y = 0 := by
  obtain ⟨a, rfl⟩ := red_surj I x
  obtain ⟨b, rfl⟩ := red_surj I y
  rw [C.ternary_red, ← map_zero (red I (H := C.K))]
  apply congrArg (red I (H := C.K))
  apply Subtype.ext
  change J C.br a a b = 0
  rw [curvature C.alt, sub_self, C.alt.diag, C.alt.skew]
  obtain ⟨f, hf⟩ := C.alt.hom b
  rw [← hf, map_zero, neg_zero, sub_self]

theorem ternary_add (x y z t : Fiber I H) :
    C.ternary x y (z + t) = C.ternary x y z + C.ternary x y t := by
  obtain ⟨a, rfl⟩ := red_surj I x
  obtain ⟨b, rfl⟩ := red_surj I y
  obtain ⟨c, rfl⟩ := red_surj I z
  obtain ⟨d, rfl⟩ := red_surj I t
  rw [← map_add, C.ternary_red, C.ternary_red, C.ternary_red, ← map_add]
  apply congrArg (red I (H := C.K))
  apply Subtype.ext
  change J C.br a b (c + d) = J C.br a b c + J C.br a b d
  simp only [curvature C.alt, C.alt.add]
  abel

theorem ternary_smul (x y z : Fiber I H) (r : R) :
    C.ternary x y (r • z) = r • C.ternary x y z := by
  obtain ⟨a, rfl⟩ := red_surj I x
  obtain ⟨b, rfl⟩ := red_surj I y
  obtain ⟨c, rfl⟩ := red_surj I z
  rw [← map_smul, C.ternary_red, C.ternary_red, ← map_smul]
  exact congrArg (red I) (Subtype.ext (C.jac_smul a b c r))

end Cover

/-- A comparison of presentations. The two compatibility conditions say
that the lift preserves the anchor and induces a bracket morphism modulo
the target kernel. Neither strictness nor surjectivity of the lift is assumed. -/
structure Lift (A : Cover I L) (C : Cover I H) where
  T : L →ₗ[R] H
  symbol : ∀ x r, C.symbol (T x) r = A.symbol x r
  over : ∀ x y, defect C.br A.br T x y ∈ C.K

/-- Reduction of a linear map. -/
def reduceMap (I : Ideal R) (T : L →ₗ[R] H) : Fiber I L → Fiber I H :=
  fun x => red I (T (rep x))

theorem reduceMap_red (T : L →ₗ[R] H) (x : L) :
    reduceMap I T (red I x) = red I (T x) := by
  rw [reduceMap, red_eq, ← map_sub]
  have small (y : L) (h : y ∈ I • (⊤ : Submodule R L)) : T y ∈ I • (⊤ : Submodule R H) := by
    refine Submodule.smul_induction_on h ?_ ?_
    · intro r hr t _
      rw [map_smul]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro u v hu hv
      rw [map_add]
      exact add_mem hu hv
  exact small _ (diff_mem _)

def fiberMap (I : Ideal R) (T : L →ₗ[R] H) : Fiber I L →ₗ[R] Fiber I H where
  toFun := reduceMap I T
  map_add' := by
    intro x y
    obtain ⟨a, rfl⟩ := red_surj I x
    obtain ⟨b, rfl⟩ := red_surj I y
    rw [← map_add, reduceMap_red, reduceMap_red, reduceMap_red, map_add, map_add]
  map_smul' := by
    intro r x
    obtain ⟨a, rfl⟩ := red_surj I x
    rw [← map_smul, reduceMap_red, reduceMap_red, map_smul, map_smul]
    rfl

theorem fiberMap_red (T : L →ₗ[R] H) (x : L) :
    fiberMap I T (red I x) = red I (T x) := reduceMap_red T x

namespace Lift

variable {A : Cover I L} {C : Cover I H} (F : Lift A C)

/-- The induced map to the target isotropy. -/
def π : Fiber I L →ₗ[R] Fiber I H := fiberMap I F.T

theorem π_red (x : L) : F.π (red I x) = red I (F.T x) := fiberMap_red F.T x

theorem π_surjective (hC : C.Minimal) (h : ∀ y : H, ∃ x : L, F.T x - y ∈ C.K) :
    Function.Surjective F.π := by
  intro y
  obtain ⟨b, rfl⟩ := red_surj I y
  obtain ⟨a, ha⟩ := h b
  exact ⟨red I a, (F.π_red a).trans (red_eq.mpr (hC ha))⟩

theorem π_bracket (hC : C.Minimal) (x y : Fiber I L) :
    C.bracket (F.π x) (F.π y) = F.π (A.bracket x y) := by
  obtain ⟨a, rfl⟩ := red_surj I x
  obtain ⟨b, rfl⟩ := red_surj I y
  rw [F.π_red, F.π_red, C.bracket_red, A.bracket_red, F.π_red, red_eq]
  exact hC (F.over a b)

def D (x y : L) : C.K := ⟨defect C.br A.br F.T x y, F.over x y⟩

theorem D_add (x y z : L) : F.D x (y + z) = F.D x y + F.D x z := by
  apply Subtype.ext
  change defect C.br A.br F.T x (y + z) = defect C.br A.br F.T x y + defect C.br A.br F.T x z
  simp only [defect, map_add, C.alt.add, A.alt.add]
  abel

theorem D_sub (x y z : L) : F.D x (y - z) = F.D x y - F.D x z := by
  apply Subtype.ext
  change defect C.br A.br F.T x (y - z) = defect C.br A.br F.T x y - defect C.br A.br F.T x z
  simp only [defect, map_sub, C.alt.sub, A.alt.sub]
  abel

theorem D_smul (x y : L) (r : R) : F.D x (r • y) = r • F.D x y := by
  apply Subtype.ext
  change defect C.br A.br F.T x (r • y) = r • defect C.br A.br F.T x y
  simp only [defect, map_smul, C.leibniz, A.leibniz, F.symbol, map_add, smul_sub]
  abel

theorem D_skew (x y : L) : F.D x y = -F.D y x := by
  apply Subtype.ext
  change defect C.br A.br F.T x y = -defect C.br A.br F.T y x
  rw [defect, defect, C.alt.skew, A.alt.skew, map_neg]
  abel

theorem D_diag (x : L) : F.D x x = 0 := by
  apply Subtype.ext
  change defect C.br A.br F.T x x = 0
  rw [defect, C.alt.diag, A.alt.diag, map_zero, sub_self]

/-- The actual primitive on the isotropy fiber. -/
def primitive (x y : Fiber I L) : Fiber I C.K := red I (F.D (rep x) (rep y))

theorem primitive_red (x y : L) :
    F.primitive (red I x) (red I y) = red I (F.D x y) := by
  have last (u v : L) : red I (F.D u (rep (red I v))) = red I (F.D u v) := by
    rw [red_eq, ← F.D_sub]
    refine Submodule.smul_induction_on (diff_mem v (I := I)) ?_ ?_
    · intro r hr t _
      rw [F.D_smul]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro a b ha hb
      rw [F.D_add]
      exact add_mem ha hb
  unfold primitive
  rw [last, F.D_skew, map_neg, last, ← map_neg, ← F.D_skew]

theorem primitive_add (x y z : Fiber I L) :
    F.primitive x (y + z) = F.primitive x y + F.primitive x z := by
  obtain ⟨a, rfl⟩ := red_surj I x
  obtain ⟨b, rfl⟩ := red_surj I y
  obtain ⟨c, rfl⟩ := red_surj I z
  rw [← map_add, F.primitive_red, F.primitive_red, F.primitive_red, F.D_add, map_add]

theorem primitive_smul (x y : Fiber I L) (r : R) :
    F.primitive x (r • y) = r • F.primitive x y := by
  obtain ⟨a, rfl⟩ := red_surj I x
  obtain ⟨b, rfl⟩ := red_surj I y
  rw [← map_smul, F.primitive_red, F.primitive_red, F.D_smul, map_smul]

theorem primitive_skew (x y : Fiber I L) : F.primitive x y = -F.primitive y x := by
  unfold primitive
  rw [F.D_skew, map_neg]

theorem primitive_diag (x : Fiber I L) : F.primitive x x = 0 := by
  unfold primitive
  rw [F.D_diag, map_zero]

/-- Proposition 3.2 at cochain level. The explicit alternating, bilinear
primitive above is a nullhomotopy of the pulled-back ternary cochain. -/
theorem pullback_exact (strict : ∀ x y z, J A.br x y z = 0) (x y z : Fiber I L) :
    C.ternary (F.π x) (F.π y) (F.π z) =
      d₂ A.bracket (fun u => C.action (F.π u)) F.primitive x y z := by
  obtain ⟨a, rfl⟩ := red_surj I x
  obtain ⟨b, rfl⟩ := red_surj I y
  obtain ⟨c, rfl⟩ := red_surj I z
  simp only [d₂, F.π_red, C.ternary_red, A.bracket_red, F.primitive_red, C.action_red, ← map_add]
  apply congrArg (red I (H := C.K))
  apply Subtype.ext
  exact strict_comparison C.alt strict F.T.toAddMonoidHom a b c

/-- The syzygy map before reduction, when the lift preserves kernels. -/
def kernelMap (h : ∀ k ∈ A.K, F.T k ∈ C.K) : A.K →ₗ[R] C.K :=
  (F.T.comp A.K.subtype).codRestrict C.K (fun k => h k k.property)

/-- Remark 3.3. Transporting the source cochain along the syzygy map
accounts for the additional term when the source need not be strict. -/
theorem naturality (h : ∀ k ∈ A.K, F.T k ∈ C.K) (x y z : Fiber I L) :
    C.ternary (F.π x) (F.π y) (F.π z) -
      fiberMap I (F.kernelMap h) (A.ternary x y z) =
      d₂ A.bracket (fun u => C.action (F.π u)) F.primitive x y z := by
  obtain ⟨a, rfl⟩ := red_surj I x
  obtain ⟨b, rfl⟩ := red_surj I y
  obtain ⟨c, rfl⟩ := red_surj I z
  simp only [d₂, F.π_red, C.ternary_red, A.ternary_red, fiberMap_red, A.bracket_red,
    F.primitive_red, C.action_red, ← map_add, ← map_sub]
  apply congrArg (red I (H := C.K))
  apply Subtype.ext
  exact comparison C.alt A.br F.T.toAddMonoidHom a b c

theorem equivariant (hA : A.Minimal) (h : ∀ k ∈ A.K, F.T k ∈ C.K)
    (x : Fiber I L) (k : Fiber I A.K) :
    C.action (F.π x) (fiberMap I (F.kernelMap h) k) =
      fiberMap I (F.kernelMap h) (A.action x k) := by
  obtain ⟨a, rfl⟩ := red_surj I x
  obtain ⟨b, rfl⟩ := red_surj I k
  rw [F.π_red, fiberMap_red, C.action_red, A.action_red, fiberMap_red]
  have small : red I (b : L) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (hA b.property)
  have zeroD : red I (F.D a (b : L)) = 0 := by
    rw [← F.primitive_red, small, ← zero_smul R (0 : Fiber I L), F.primitive_smul, zero_smul]
  rw [red_K_eq]
  exact (Submodule.mem_smul_top_iff I C.K (F.D a b)).mp
    ((Submodule.Quotient.mk_eq_zero _).mp zeroD)

/-- Changes of lift induce the same map on the isotropy fibers. -/
theorem same_map (G : Lift A C) (hC : C.Minimal) (h : ∀ x, G.T x - F.T x ∈ C.K) :
    G.π = F.π := by
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := red_surj I x
  rw [G.π_red, F.π_red, red_eq]
  exact hC (h a)

def difference (G : Lift A C) (h : ∀ x, G.T x - F.T x ∈ C.K) : L →ₗ[R] C.K :=
  (G.T - F.T).codRestrict C.K h

/-- The last assertion of the proof of Proposition 3.2. -/
theorem change_primitive (G : Lift A C) (hC : C.Minimal) (h : ∀ x, G.T x - F.T x ∈ C.K)
    (x y : Fiber I L) :
    G.primitive x y - F.primitive x y =
      C.action (F.π x) (fiberMap I (F.difference G h) y) -
      C.action (F.π y) (fiberMap I (F.difference G h) x) -
      fiberMap I (F.difference G h) (A.bracket x y) := by
  obtain ⟨a, rfl⟩ := red_surj I x
  obtain ⟨b, rfl⟩ := red_surj I y
  simp only [F.primitive_red, G.primitive_red, F.π_red, A.bracket_red, fiberMap_red,
    C.action_red, ← map_sub]
  rw [red_K_eq]
  let S : L → H := fun x => G.T x - F.T x
  have he : (fun x => F.T x + S x) = G.T := by
    funext x
    dsimp [S]
    abel
  have hc := change_lift C.alt A.br F.T S a b
  rw [he] at hc
  change defect C.br A.br G.T a b - defect C.br A.br F.T a b -
    (C.br (F.T a) (S b) - C.br (F.T b) (S a) - S (A.br a b)) ∈ I • C.K
  rw [hc, add_sub_cancel_left]
  exact C.br_K_small _ _ (h a) (hC (h b))

end Lift

variable {P : Type*} [AddCommGroup P] [Module R P]

/-- A cover mapping onto a specified bracketed module, such as the module of germs. -/
structure Presentation (C : Cover I H) (br : P → P → P) (σ : P → R → R) where
  p : H →ₗ[R] P
  onto : Function.Surjective p
  kernel : ∀ x, x ∈ C.K ↔ p x = 0
  brackets : ∀ x y, p (C.br x y) = br (p x) (p y)
  symbols : ∀ x r, C.symbol x r = σ (p x) r

namespace Presentation

variable {A : Cover I L} {C : Cover I H} {br : P → P → P} {σ : P → R → R}
  (a : Presentation A br σ) (c : Presentation C br σ)

/-- A lift exists by projectivity, in particular when the source is free. -/
theorem exists_lift [Module.Projective R L] :
    ∃ F : Lift A C, ∀ x, c.p (F.T x) = a.p x := by
  obtain ⟨T, hT⟩ := Module.projective_lifting_property c.p a.p c.onto
  have ev (x : L) : c.p (T x) = a.p x := DFunLike.congr_fun hT x
  refine ⟨⟨T, ?_, ?_⟩, ev⟩
  · intro x r
    rw [c.symbols, ev, a.symbols]
  · intro x y
    rw [c.kernel, defect, map_sub, c.brackets, ev, ev, ev, a.brackets, sub_self]

theorem onto_mod_kernel {F : Lift A C} (hF : ∀ x, c.p (F.T x) = a.p x) (y : H) :
    ∃ x, F.T x - y ∈ C.K := by
  obtain ⟨x, hx⟩ := a.onto (c.p y)
  exact ⟨x, (c.kernel _).mpr (by rw [map_sub, hF, hx, sub_self])⟩

include a c in
/-- Proposition 3.2 for projective strict presentations at a point leaf.
The pullback is expressed as a cochain equation, including the alternating
and bilinearity conditions on the primitive. The lift is constructed in the proof. -/
theorem obstruction [Module.Projective R L] (hC : C.Minimal)
    (strict : ∀ x y z, J A.br x y z = 0) :
    ∃ π : Fiber I L →ₗ[R] Fiber I H, Function.Surjective π ∧
      (∀ x y, C.bracket (π x) (π y) = π (A.bracket x y)) ∧
      ∃ D : Fiber I L → Fiber I L → Fiber I C.K,
        (∀ x, D x x = 0) ∧ (∀ x y, D x y = -D y x) ∧
        (∀ x y z, D x (y + z) = D x y + D x z) ∧
        (∀ x y (r : R), D x (r • y) = r • D x y) ∧
        ∀ x y z, C.ternary (π x) (π y) (π z) =
          d₂ A.bracket (fun u => C.action (π u)) D x y z := by
  obtain ⟨F, hF⟩ := a.exists_lift c
  exact ⟨F.π, F.π_surjective hC (a.onto_mod_kernel c hF), F.π_bracket hC, F.primitive,
    F.primitive_diag, F.primitive_skew, F.primitive_add, F.primitive_smul,
    F.pullback_exact strict⟩


theorem preserves_kernel {F : Lift A C} (hF : ∀ x, c.p (F.T x) = a.p x) :
    ∀ x ∈ A.K, F.T x ∈ C.K := by
  intro x hx
  rw [c.kernel, hF, ← a.kernel]
  exact hx

theorem inverse_isotropy (hA : A.Minimal) {F : Lift A C} {G : Lift C A}
    (hF : ∀ x, c.p (F.T x) = a.p x) (hG : ∀ y, a.p (G.T y) = c.p y) :
    Function.LeftInverse G.π F.π := by
  intro x
  obtain ⟨u, rfl⟩ := red_surj I x
  rw [F.π_red, G.π_red, red_eq]
  exact hA ((a.kernel _).mpr (by rw [map_sub, hG, hF, sub_self]))

theorem inverse_syzygies (hA : A.Minimal) {F : Lift A C} {G : Lift C A}
    (hF : ∀ x, c.p (F.T x) = a.p x) (hG : ∀ y, a.p (G.T y) = c.p y) :
    Function.LeftInverse (fiberMap I (G.kernelMap (c.preserves_kernel a hG)))
      (fiberMap I (F.kernelMap (a.preserves_kernel c hF))) := by
  intro k
  obtain ⟨t, rfl⟩ := red_surj I k
  rw [fiberMap_red, fiberMap_red, ← sub_eq_zero, ← map_sub]
  have diff : ∀ x : L, G.T (F.T x) - x ∈ A.K := by
    intro x
    rw [a.kernel, map_sub, hG, hF, sub_self]
  let S := (G.T.comp F.T - LinearMap.id).codRestrict A.K diff
  have small : red I (t : L) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (hA t.property)
  change red I (S t) = 0
  rw [← fiberMap_red, small, map_zero]

include a c in
/-- Independence of a projective minimal cover in Proposition 3.1. The
isomorphisms on isotropy and syzygy fibers are induced by a common lift.
Its explicit primitive relates the two ternary cochains by `Lift.naturality`. -/
theorem independence [Module.Projective R L] [Module.Projective R H]
    (hA : A.Minimal) (hC : C.Minimal) :
    ∃ (F : Lift A C) (h : ∀ k ∈ A.K, F.T k ∈ C.K),
      Function.Bijective F.π ∧ Function.Bijective (fiberMap I (F.kernelMap h)) ∧
      (∀ x y, C.bracket (F.π x) (F.π y) = F.π (A.bracket x y)) ∧
      (∀ x k, C.action (F.π x) (fiberMap I (F.kernelMap h) k) =
        fiberMap I (F.kernelMap h) (A.action x k)) ∧
      ∀ x y z, C.ternary (F.π x) (F.π y) (F.π z) -
        fiberMap I (F.kernelMap h) (A.ternary x y z) =
        d₂ A.bracket (fun u => C.action (F.π u)) F.primitive x y z := by
  obtain ⟨F, hF⟩ := a.exists_lift c
  obtain ⟨G, hG⟩ := c.exists_lift a
  have h := a.preserves_kernel c hF
  refine ⟨F, h, ?_, ?_, F.π_bracket hC, F.equivariant hA h, F.naturality h⟩
  · exact ⟨(a.inverse_isotropy c hA hF hG).injective, F.π_surjective hC (a.onto_mod_kernel c hF)⟩
  · exact ⟨(a.inverse_syzygies c hA hF hG).injective,
      (c.inverse_syzygies a hC hG hF).surjective⟩

end Presentation
end
end SingFoli.Jacobi
