import Conjectures.NonpowerWordPartsKernel

/-! Separate the common parts from the remaining parts. The mixed terms
are equal because the merger is symmetric in its two selected copies. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

def insideRow (F : RankTest) (m x : Parts) (a : ℝ) :=
  cutSum F (m+x) a + hit (x.erase a) (joinTest F (m+x) a)

def inside (F : RankTest) (m x : Parts) := hit x (insideRow F m x)

def across (F : RankTest) (m x : Parts) :=
  hit m (fun a => hit x (joinTest F (m+x) a))

theorem across_comm (F : RankTest) (m x : Parts) : across F m x = across F x m := by
  rw [across,across,hit_swap,add_comm m]
  refine hit_congr fun a _ => hit_congr fun b _ => ?_
  rw [joinTest,joinTest,partsJoin_comm]

theorem hit_partsRow (F : RankTest) (m x : Parts) :
    hit x (partsRow F (m+x)) = inside F m x + across F x m := by
  rw [inside,across,← hit_add]
  apply hit_congr
  intro a ha
  rw [partsRow,insideRow,Multiset.erase_add_right_pos _ ha,hit_union,add_comm x m]
  ring

theorem parts_blocks (F : RankTest) (m x : Parts) :
    partsKernel F (m+x) = inside F x m + 2 * across F m x + inside F m x := by
  rw [partsKernel,hit_union,hit_partsRow F m x,across_comm F x m]
  have he : hit m (partsRow F (m+x)) = inside F x m + across F m x := by
    rw [add_comm m x,hit_partsRow]
  rw [he]
  ring

theorem partsJoin_internal (m x : Parts) {a b : ℝ} (ha : a ∈ x) (hb : b ∈ x.erase a) :
    partsJoin (m+x) a b = m + partsJoin x a b := by
  rw [partsJoin,partsJoin,Multiset.erase_add_right_pos _ ha,
    Multiset.erase_add_right_pos _ hb,Multiset.add_cons]

theorem partsJoin_across {m x : Parts} {a b : ℝ} (ha : a ∈ m) (hb : b ∈ x) :
    partsJoin (m+x) a b = m.erase a + ((a+b) ::ₘ x.erase b) := by
  rw [partsJoin,Multiset.erase_add_left_pos _ ha,Multiset.erase_add_right_pos _ hb,
    Multiset.add_cons]

theorem partsSplit_internal (m x : Parts) {a : ℝ} (ha : a ∈ x) (z : ℝ) :
    partsSplit (m+x) a z = m + partsSplit x a z := by
  rw [partsSplit,partsSplit,Multiset.erase_add_right_pos _ ha,
    Multiset.add_cons,Multiset.add_cons]

theorem partsSplit_shared (m x : Parts) {a : ℝ} (ha : a ∈ x) (z : ℝ) :
    partsSplit (m+x) a z = (z ::ₘ m) + ((a-z) ::ₘ x.erase a) := by
  rw [partsSplit,Multiset.erase_add_right_pos _ ha,Multiset.cons_add,Multiset.add_cons]


end
end FerayNonpower
