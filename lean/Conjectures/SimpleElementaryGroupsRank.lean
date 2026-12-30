import Conjectures.AmenableNonElementaryGroup.LargeRank
import Conjectures.SimpleElementaryGroupsRank.Definition
import Conjectures.SimpleElementaryGroupsRank.RankTwo
import Conjectures.SimpleElementaryGroupsRank.Theorem

/-!
# Topologically simple elementary groups of large rank

`Elementary` is Wesolek's class of elementary totally disconnected locally compact second countable groups
and `xi` is the decomposition rank.  Caprace and Monod ask in Problem 9.3 of their problem list whether all
topologically simple elementary groups have rank 2.

* `theorem_1`: every elementary group `G` is a quotient of a closed subgroup of a topologically simple
  elementary group `S`, so `ξ(G) ≤ ξ(S)`.
* `theorem_2`: some topologically simple elementary group has rank at least `ω + 1`.
* `problem_9_3_negative`: not all topologically simple elementary groups have rank 2.
* `exists_simple_rank_ge`: topologically simple elementary groups have arbitrarily large countable rank.

The proofs of the parts are in the modules `Definition` (the definition of the class), `Start` (Lemma 1),
`Wreath` and `WreathTopology` (Lemmas 2, 3 and 4), `Extension` (Proposition 5), `Thompson` and
`ThompsonPerfect` (the facts on Thompson's group), `Limit` and `Theorem` (Theorem 1), and `RankTwo` (the facts
(E3) and (E4), and Remark 2).
-/

namespace SimpleElementaryGroupsRank

open AmenableNonElementaryGroup hiding theorem_1
open scoped Ordinal

/-- **Theorem 2.** There is a topologically simple elementary group of rank at least `ω + 1`.  As in the
written proof, this is Theorem 1 for the group `(ℤ/2)^ℤ ⋊ ℤ` of rank at least 3, together with (E4). -/
theorem theorem_2 : ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S),
    Elementary S ∧ TopologicallySimple S ∧ ω + 1 ≤ xi S := by
  obtain ⟨S, _, _, -, -, hS, hs, -, -, h⟩ := theorem_1 elementary_lamp
  have := hs.1
  have := hS.tdlcsc
  exact ⟨S, _, _, hS, hs, omega_add_one_le hS (topCharSimple_of_simple hs) (three_le_xi_lamp.trans h)⟩

/-- The answer to the question of Problem 9.3 of Caprace and Monod is negative: not every topologically
simple elementary group has rank 2. -/
theorem problem_9_3_negative :
    ¬ ∀ (S : Type) [Group S] [TopologicalSpace S], Elementary S → TopologicallySimple S → xi S = 2 := by
  intro h
  obtain ⟨S, _, _, hS, hs, h1⟩ := theorem_2
  rw [h S hS hs] at h1
  exact absurd ((le_self_add : ω ≤ ω + 1).trans h1) (not_le.2 (Ordinal.natCast_lt_omega0 2))

/-- Remark 1: for every countable ordinal `α` there is a topologically simple elementary group of rank at
least `α`. -/
theorem exists_simple_rank_ge (α : Ordinal.{0}) (hα : α < ω₁) :
    ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S),
      Elementary S ∧ TopologicallySimple S ∧ α ≤ xi S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨G, _, _, -, hG, -, -, -, h⟩ := proposition_8 2 α hα
  obtain ⟨S, _, _, -, -, hS, hs, -, -, h'⟩ := theorem_1 hG.elementary
  exact ⟨S, _, _, hS, hs, h.trans h'⟩

/-- Remark 1: for every `n` there is a topologically simple elementary group of rank greater than
`ω ^ n + 2`. -/
theorem exists_simple_rank_gt_omega_pow (n : ℕ) :
    ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S),
      Elementary S ∧ TopologicallySimple S ∧ ω ^ n + 2 < xi S := by
  have h1 : (ω ^ n + 2 : Ordinal.{0}) < ω₁ := by
    have h2 : ∀ n : ℕ, (n : Ordinal.{0}) < ω₁ := fun n =>
      (Ordinal.natCast_lt_omega0 n).trans Ordinal.omega0_lt_omega_one
    rw [← Ordinal.opow_natCast]
    exact Ordinal.isPrincipal_add_omega 1
      (Ordinal.isPrincipal_opow_omega 1 Ordinal.omega0_lt_omega_one (h2 n)) (h2 2)
  obtain ⟨S, _, _, hS, hs, h⟩ := exists_simple_rank_ge (ω ^ n + 2 + 1)
    (Ordinal.isPrincipal_add_omega 1 h1 (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one))
  exact ⟨S, _, _, hS, hs, Order.add_one_le_iff.1 h⟩

/-- The elements of `Q = [F, F]` are the identity near 0 and near 1. -/
theorem thompsonQ_le_thompsonC : thompsonQ ≤ thompsonC := by
  change commutator thompsonF ≤ thompsonC
  rw [commutator_eq_commC]
  exact Subgroup.commutator_le_right _ _

/-- `Q` is infinite. -/
instance : Infinite thompsonQ := by
  have : Infinite Dy01 := NoMinOrder.infinite
  obtain ⟨o⟩ := (inferInstance : Nonempty Dy01)
  exact Infinite.of_surjective (fun q : thompsonQ => dyAct q o) fun l => thompsonQ_transitive o l

/-- Theorem 2 for the definition of the class `𝓔` in Section 1, together with Remark 2: some topologically
simple elementary group has rank at least `ω + 1` and is not compactly generated. -/
theorem exists_simple_not_cg : ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S),
    WesolekElementary S ∧ TopologicallySimple S ∧ ω + 1 ≤ xi S ∧ ¬ CG S := by
  obtain ⟨S, _, _, hS, hs, h⟩ := theorem_2
  refine ⟨S, _, _, elementary_iff_wesolek.1 hS, hs, h, not_cg_of_two_lt hS hs ?_⟩
  exact (Ordinal.natCast_lt_omega0 2).trans_le ((le_self_add : ω ≤ ω + 1).trans h)

end SimpleElementaryGroupsRank
