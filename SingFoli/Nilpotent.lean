import Mathlib.Algebra.Lie.EngelSubalgebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Nilpotent reduction and rank rigidity

Lemma 4.2 of *A smooth singular foliation with no local finite-rank Lie
algebroid realization*, over an arbitrary field. The rank and equality steps
of Theorem 4.1 are separated from the weight argument. Mathlib numbers the
lower central series starting at zero, so index `i` denotes γ_(i+1).
-/

namespace SingFoli.Nilpotent

open Function Module LieAlgebra LieModule LieSubalgebra

variable {K H A : Type*} [Field K] [LieRing H] [LieAlgebra K H]
  [LieRing A] [LieAlgebra K A] [IsLieAbelian A]

/-- Every Engel subalgebra still surjects onto an abelian target.
The complementary Fitting space is killed by π. -/
theorem engel_surjective [FiniteDimensional K H]
    (π : H →ₗ⁅K⁆ A) (hπ : Surjective π) (x : H) :
    Surjective (π.comp (engel K x).incl) := by
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    (ad K H x).eventually_codisjoint_ker_pow_range_pow
  have h := (hk (k + 1) (Nat.le_succ k)).eq_top
  rw [Submodule.eq_top_iff'] at h
  intro a
  obtain ⟨y, hy⟩ := hπ a
  obtain ⟨u, hu, _, ⟨z, rfl⟩, hsum⟩ := Submodule.mem_sup.mp (h y)
  refine ⟨⟨u, (mem_engel_iff K x u).mpr ⟨k + 1, LinearMap.mem_ker.mp hu⟩⟩, ?_⟩
  change π u = a
  rw [← hsum, π.map_add, pow_succ', Module.End.mul_apply, ad_apply, π.map_lie,
    trivial_lie_zero, add_zero] at hy
  exact hy

/-- A minimal-dimensional subalgebra mapping onto the given abelian
quotient lies in the Engel subalgebra of each of its elements. -/
theorem exists_nilpotent_subalgebra [FiniteDimensional K H]
    (π : H →ₗ⁅K⁆ A) (hπ : Surjective π) :
    ∃ N : LieSubalgebra K H, Surjective (π.comp N.incl) ∧ LieRing.IsNilpotent N := by
  classical
  have hex : ∃ n : ℕ, ∃ N : LieSubalgebra K H, Surjective (π.comp N.incl) ∧
      finrank K N = n := by
    refine ⟨_, ⊤, ?_, rfl⟩
    intro a
    obtain ⟨x, hx⟩ := hπ a
    exact ⟨⟨x, mem_top x⟩, hx⟩
  obtain ⟨N, hN, hdim⟩ := Nat.find_spec hex
  refine ⟨N, hN, isNilpotent_of_forall_le_engel N ?_⟩
  intro x hx
  let X : N := ⟨x, hx⟩
  let S := (engel K X).map N.incl
  have hs : Surjective (π.comp S.incl) := by
    intro a
    obtain ⟨y, hy⟩ := engel_surjective (π.comp N.incl) hN X a
    exact ⟨⟨N.incl y, (mem_map _ _ _).mpr ⟨y, y.property, rfl⟩⟩, hy⟩
  have hle : S ≤ N := by
    intro z hz
    obtain ⟨y, _, rfl⟩ := (mem_map _ _ _).mp hz
    exact y.property
  have heq : S = N := by
    apply toSubmodule_injective
    apply Submodule.eq_of_le_of_finrank_le hle
    change finrank K N ≤ finrank K S
    rw [hdim]
    exact Nat.find_min' hex ⟨S, hs, rfl⟩
  intro z hz
  obtain ⟨y, hy, rfl⟩ := (mem_map _ _ _).mp (show z ∈ S from heq.symm ▸ hz)
  obtain ⟨m, hm⟩ := (mem_engel_iff K X y).mp hy
  apply (mem_engel_iff K x _).mpr
  refine ⟨m, ?_⟩
  change ((ad K H (X : H)) ^ m) (y : H) = 0
  rw [← LieSubalgebra.coe_ad_pow K H N X y m, hm]
  rfl

/-- The commutator ideal lies in the kernel of any map to an abelian Lie algebra. -/
theorem commutator_le_ker (π : H →ₗ⁅K⁆ A) :
    lowerCentralSeries K H H 1 ≤ π.ker := by
  apply LieIdeal.map_eq_bot_iff.mp
  exact eq_bot_iff.mpr ((LieIdeal.map_lowerCentralSeries_le 1).trans
    ((trivial_iff_lower_central_eq_bot K A A).mp inferInstance).le)

/-- The series drops strictly at every index below the nilpotency class. -/
theorem lowerCentralSeries_lt (K : Type*) [Field K] (H : Type*) [LieRing H]
    [LieAlgebra K H] {i : ℕ} (hi : i < nilpotencyLength H H) :
    lowerCentralSeries K H H (i+1) < lowerCentralSeries K H H i := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le i |>.trans_lt hi))
  obtain ⟨hz, hn⟩ := (nilpotencyLength_eq_succ_iff K H H j).mp hj
  refine lt_of_le_of_ne (antitone_lowerCentralSeries K H H (Nat.le_succ i)) ?_
  intro he
  have stable : ∀ n, i ≤ n → lowerCentralSeries K H H n = lowerCentralSeries K H H i := by
    intro n h
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n _ ih => rw [lowerCentralSeries_succ, ih, ← lowerCentralSeries_succ, he]
  exact hn ((stable j (by omega)).trans ((stable (j+1) (by omega)).symm.trans hz))

/-- Each strict step accounts for at least one dimension. -/
theorem dimension_budget (K : Type*) [Field K] (H : Type*) [LieRing H]
    [LieAlgebra K H] [FiniteDimensional K H]
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ nilpotencyLength H H) :
    finrank K (lowerCentralSeries K H H j) + j ≤
      finrank K (lowerCentralSeries K H H i) + i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hs := lowerCentralSeries_lt K H hj
    have hs' : (lowerCentralSeries K H H (j+1)).toSubmodule <
        (lowerCentralSeries K H H j).toSubmodule := lt_iff_le_not_le.mpr ⟨hs.le, (lt_iff_le_not_le.mp hs).2⟩
    have hdim : finrank K (lowerCentralSeries K H H (j+1)) <
        finrank K (lowerCentralSeries K H H j) := Submodule.finrank_lt_finrank_of_lt hs'
    specialize ih ((Nat.le_succ j).trans hj)
    omega

/-- The class bound from Lemma 4.2. The zero algebra is included. -/
theorem class_le_ker_add_one [FiniteDimensional K H] (π : H →ₗ⁅K⁆ A) :
    nilpotencyLength H H ≤ finrank K π.ker + 1 := by
  by_cases h : 1 ≤ nilpotencyLength H H
  · have hdim : finrank K (lowerCentralSeries K H H 1) ≤ finrank K π.ker :=
      Submodule.finrank_mono (show (lowerCentralSeries K H H 1).toSubmodule ≤
        π.ker.toSubmodule from commutator_le_ker π)
    have hd := dimension_budget K H h le_rfl
    omega
  · omega

omit [IsLieAbelian A] in
/-- Rank-nullity in the notation of Lie algebra maps. -/
theorem rank_nullity [FiniteDimensional K H] (π : H →ₗ⁅K⁆ A) (hπ : Surjective π) :
    finrank K A + finrank K π.ker = finrank K H := by
  have h := (π : H →ₗ[K] A).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Surjective (π : H →ₗ[K] A) from hπ), finrank_top] at h
  exact h

/-- Lemma 4.2, including the comparison with the original kernel. -/
theorem lemma_4_2 [FiniteDimensional K H] (π : H →ₗ⁅K⁆ A) (hπ : Surjective π) :
    ∃ N : LieSubalgebra K H, Surjective (π.comp N.incl) ∧ LieRing.IsNilpotent N ∧
      nilpotencyLength N N ≤ finrank K (π.comp N.incl).ker + 1 ∧
      finrank K (π.comp N.incl).ker ≤ finrank K π.ker := by
  obtain ⟨N, hN, hn⟩ := exists_nilpotent_subalgebra π hπ
  refine ⟨N, hN, hn, class_le_ker_add_one _, ?_⟩
  apply Nat.le_of_add_le_add_left (a := finrank K A)
  rw [rank_nullity _ hN, rank_nullity _ hπ]
  exact N.toSubmodule.finrank_le

/-- A nonzero term of the series bounds the class from below, provided
the algebra is nilpotent. -/
theorem class_gt_of_nonzero [LieRing.IsNilpotent H] {s : ℕ}
    (hne : lowerCentralSeries K H H s ≠ ⊥) :
    s < nilpotencyLength H H := by
  by_contra! h
  apply hne
  cases hc : nilpotencyLength H H with
  | zero =>
    haveI : Subsingleton (LieSubmodule K H H) :=
      (LieSubmodule.subsingleton_iff K H H).mpr ((nilpotencyLength_eq_zero_iff H H).mp hc)
    exact Subsingleton.elim _ _
  | succ i =>
    have hz := ((nilpotencyLength_eq_succ_iff K H H i).mp hc).1
    exact eq_bot_iff.mpr ((antitone_lowerCentralSeries K H H (by omega : i+1 ≤ s)).trans hz.le)

/-- The dimension of γ_(i+1) / γ_(i+2). -/
noncomputable def layerDim (K : Type*) [Field K] (H : Type*) [LieRing H] [LieAlgebra K H]
    (i : ℕ) : ℕ :=
  let U := (lowerCentralSeries K H H i).toSubmodule
  let V := (lowerCentralSeries K H H (i+1)).toSubmodule
  finrank K (U ⧸ V.submoduleOf U)

/-- The conclusions in the equality case of Theorem 4.1. -/
structure IsSharp (π : H →ₗ⁅K⁆ A) (s : ℕ) : Prop where
  nilpotent : LieRing.IsNilpotent H
  class_eq : nilpotencyLength H H = s + 1
  commutator_eq : lowerCentralSeries K H H 1 = π.ker
  layers : ∀ i : ℕ, 1 ≤ i → i ≤ s → layerDim K H i = 1

/-- Rigidity follows by saturation of the dimension bounds for every
interval in the lower central series. -/
theorem sharp_of_class [FiniteDimensional K H] [hn : LieRing.IsNilpotent H]
    (π : H →ₗ⁅K⁆ A) (s : ℕ) (he : finrank K π.ker = s)
    (hc : s < nilpotencyLength H H) : IsSharp π s := by
  have hbound := class_le_ker_add_one π
  have hcl : nilpotencyLength H H = s + 1 := by omega
  have hdim : finrank K (lowerCentralSeries K H H 1) ≤ finrank K π.ker :=
    Submodule.finrank_mono (show (lowerCentralSeries K H H 1).toSubmodule ≤
        π.ker.toSubmodule from commutator_le_ker π)
  have hall : ∀ i, 1 ≤ i → i ≤ s+1 → finrank K (lowerCentralSeries K H H i) + i = s + 1 := by
    intro i hi hi'
    have h₁ := dimension_budget K H hi (hi'.trans hcl.ge)
    have h₂ := dimension_budget K H hi' hcl.ge
    omega
  refine ⟨hn, hcl, ?_, ?_⟩
  · apply LieSubmodule.toSubmodule_injective
    apply Submodule.eq_of_le_of_finrank_eq (commutator_le_ker π)
    change finrank K (lowerCentralSeries K H H 1) = finrank K π.ker
    have := hall 1 le_rfl (by omega)
    omega
  · intro i hi his
    have h₁ := hall i hi (by omega)
    have h₂ := hall (i+1) (by omega) (by omega)
    have hle : (lowerCentralSeries K H H (i+1)).toSubmodule ≤
        (lowerCentralSeries K H H i).toSubmodule :=
      antitone_lowerCentralSeries K H H (Nat.le_succ i)
    have heq := ((lowerCentralSeries K H H (i+1)).toSubmodule.submoduleOf
      (lowerCentralSeries K H H i).toSubmodule).finrank_quotient_add_finrank
    rw [(Submodule.submoduleOfEquivOfLe hle).finrank_eq] at heq
    change layerDim K H i + finrank K (lowerCentralSeries K H H (i+1)) =
      finrank K (lowerCentralSeries K H H i) at heq
    omega

/-- The rank and rigidity implications of Theorem 4.1. The explicit input
`witness` is the nonvanishing of γ_(s+1) in each nilpotent subalgebra
surjecting onto A. This formulation separates the cochain calculation. -/
theorem rank_and_rigidity [FiniteDimensional K H] (π : H →ₗ⁅K⁆ A)
    (hπ : Surjective π) (s : ℕ)
    (witness : ∀ N : LieSubalgebra K H, Surjective (π.comp N.incl) →
      LieRing.IsNilpotent N → lowerCentralSeries K N N s ≠ ⊥) :
    s ≤ finrank K π.ker ∧ (finrank K π.ker = s → IsSharp π s) := by
  obtain ⟨N, hs, hn, hc, hk⟩ := lemma_4_2 π hπ
  have hne := witness N hs hn
  have hgt := class_gt_of_nonzero hne
  refine ⟨by omega, ?_⟩
  intro he
  have hd : finrank K N = finrank K H := by
    rw [← rank_nullity _ hs, ← rank_nullity _ hπ]
    omega
  have htop : N.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq hd
  have hon : Surjective N.incl := fun x =>
    ⟨⟨x, show x ∈ N.toSubmodule by rw [htop]; exact Submodule.mem_top⟩, rfl⟩
  haveI : LieRing.IsNilpotent H := hon.lieAlgebra_isNilpotent
  apply sharp_of_class π s he
  apply class_gt_of_nonzero (K := K)
  intro hzero
  apply hne
  apply LieIdeal.bot_of_map_eq_bot (f := N.incl) Subtype.coe_injective
  rw [LieIdeal.lowerCentralSeries_map_eq s hon, hzero]

end SingFoli.Nilpotent
