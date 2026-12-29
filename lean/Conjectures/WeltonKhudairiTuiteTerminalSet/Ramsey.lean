import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith

/-!
# A graph in which every induced union of cliques is small

The counting bound of Erdős gives a graph without large cliques or independent sets. A set that
contains no induced path on three vertices is a union of cliques without edges between them, so it
is small as well.
-/

namespace WeltonKhudairiTuiteTerminalSet

open Finset

/-- The set contains no induced path on three vertices. -/
def Cluster {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ z → G.Adj x y → G.Adj y z → G.Adj x z

section Count

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The unordered pairs of distinct members of `T`. -/
def pairs (T : Finset V) : Finset (Sym2 V) := T.offDiag.image (Function.uncurry Sym2.mk)

/-- The graph of a two-colouring of the pairs. -/
def ofColouring (f : Sym2 V → Bool) : SimpleGraph V where
  Adj x y := x ≠ y ∧ f s(x, y) = true
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma card_constant (T : Finset V) (c : Bool) :
    #(univ.filter fun f : Sym2 V → Bool => ∀ e ∈ pairs T, f e = c) * 2 ^ (#T).choose 2 =
      2 ^ Fintype.card (Sym2 V) := by
  have h1 : (univ.filter fun f : Sym2 V → Bool => ∀ e ∈ pairs T, f e = c) =
      Fintype.piFinset fun e => if e ∈ pairs T then {c} else univ := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun e => ?_
    split_ifs with h <;> simp [h]
  have h2 : #(pairs T) = (#T).choose 2 := Sym2.card_image_offDiag T
  have h3 : ∀ e, #(if e ∈ pairs T then ({c} : Finset Bool) else univ) =
      if e ∈ pairs T then 1 else 2 := fun e => by split_ifs <;> simp
  rw [h1, Fintype.card_piFinset]
  simp only [h3]
  rw [prod_ite]
  simp only [prod_const, one_pow, one_mul]
  rw [← h2, ← pow_add]
  congr 1
  have := card_filter_add_card_filter_not (s := (univ : Finset (Sym2 V))) (· ∈ pairs T)
  rw [filter_mem_eq_inter, univ_inter, card_univ] at this
  omega

/-- If `2 * C(|V|, b) < 2 ^ C(b, 2)`, some graph on `V` has no clique and no independent set with
`b` vertices. -/
lemma exists_ramsey (b : ℕ) (h : 2 * (Fintype.card V).choose b < 2 ^ b.choose 2) :
    ∃ G : SimpleGraph V, ∀ T : Finset V, #T = b → ¬ G.IsClique T ∧ ¬ G.IsIndepSet T := by
  by_contra! hno
  let E : Finset V × Bool → Finset (Sym2 V → Bool) := fun p =>
    univ.filter fun f => ∀ e ∈ pairs p.1, f e = p.2
  have hcover : (univ : Finset (Sym2 V → Bool)) ⊆
      ((univ.powersetCard b) ×ˢ (univ : Finset Bool)).biUnion E := by
    intro f _
    obtain ⟨T, hT, hf⟩ := hno (ofColouring f)
    have hTm : T ∈ univ.powersetCard b := mem_powersetCard.mpr ⟨subset_univ _, hT⟩
    by_cases hc : (ofColouring f).IsClique T
    · refine mem_biUnion.mpr ⟨(T, true), mem_product.mpr ⟨hTm, mem_univ _⟩, ?_⟩
      refine mem_filter.mpr ⟨mem_univ _, fun e he => ?_⟩
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp (show e ∈ T.offDiag.image _ from he)
      obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hxy
      exact (hc hx hy hne).2
    · refine mem_biUnion.mpr ⟨(T, false), mem_product.mpr ⟨hTm, mem_univ _⟩, ?_⟩
      refine mem_filter.mpr ⟨mem_univ _, fun e he => ?_⟩
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp (show e ∈ T.offDiag.image _ from he)
      obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hxy
      exact Bool.eq_false_of_not_eq_true fun h1 => hf hc hx hy hne ⟨hne, h1⟩
  have h1 := (card_le_card hcover).trans card_biUnion_le
  have h2 : (∑ p ∈ (univ.powersetCard b) ×ˢ (univ : Finset Bool), #(E p)) * 2 ^ b.choose 2 =
      2 * (Fintype.card V).choose b * 2 ^ Fintype.card (Sym2 V) := by
    rw [sum_mul, sum_congr rfl (g := fun _ => 2 ^ Fintype.card (Sym2 V))]
    · rw [sum_const, card_product, card_powersetCard, card_univ, card_univ, Fintype.card_bool,
        smul_eq_mul, mul_comm (Nat.choose _ _)]
    · intro p hp
      rw [← (mem_powersetCard.mp (mem_product.mp hp).1).2]
      exact card_constant p.1 p.2
  have h3 : Fintype.card (Sym2 V → Bool) = 2 ^ Fintype.card (Sym2 V) := by simp
  rw [card_univ, h3] at h1
  have h4 := Nat.mul_le_mul_right (2 ^ b.choose 2) h1
  rw [h2, mul_comm] at h4
  exact absurd (Nat.le_of_mul_le_mul_right h4 (by positivity)) (by omega)

/-- A union of cliques without edges between them has at most `b * b` vertices if every clique and
every independent set in it has at most `b` vertices. -/
lemma card_cluster_le {G : SimpleGraph V} {b : ℕ}
    (hc : ∀ T : Finset V, G.IsClique T → #T ≤ b) (hi : ∀ T : Finset V, G.IsIndepSet T → #T ≤ b)
    (S : Finset V) (hS : Cluster G S) : #S ≤ b * b := by
  classical
  -- a maximal independent subset
  obtain ⟨A, -, hA, hmax⟩ := (Set.toFinite {A : Finset V | A ⊆ S ∧ G.IsIndepSet A}).exists_le_maximal
    (a := ∅) (by simp [SimpleGraph.IsIndepSet])
  have hrep : ∀ x ∈ S, ∃ a ∈ A, x = a ∨ G.Adj x a := by
    intro x hx
    by_contra! hno
    refine (hno x (hmax (y := insert x A) ⟨insert_subset hx hA.1, ?_⟩ (subset_insert x A)
      (mem_insert_self x A))).1 rfl
    intro y hy z hz hyz
    rw [mem_coe, mem_insert] at hy hz
    rcases hy with rfl | hy <;> rcases hz with rfl | hz
    · exact absurd rfl hyz
    · exact (hno z hz).2
    · exact fun h => (hno y hy).2 h.symm
    · exact hA.2 hy hz hyz
  choose! r hr1 hr2 using hrep
  refine (card_le_mul_card_image_of_maps_to hr1 b fun a ha => hc _ ?_).trans
    (Nat.mul_le_mul_left b (hi A hA.2))
  intro x hx y hy hxy
  obtain ⟨hxS, hxa⟩ := mem_filter.mp hx
  obtain ⟨hyS, hya⟩ := mem_filter.mp hy
  have h1 := hr2 x hxS
  have h2 := hr2 y hyS
  rw [hxa] at h1
  rw [hya] at h2
  rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
  · exact absurd h2.symm hxy
  · exact h2.symm
  · rw [h2]; exact h1
  · exact hS x hxS a (hA.1 ha) y hyS hxy h1 h2.symm

end Count

/-- For every `k` there is a graph on `4 ^ k` vertices in which every set without an induced path on
three vertices has at most `(4k + 2) ^ 2` members. -/
theorem exists_small_clusters {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (hV : Fintype.card V = 2 ^ (2 * k)) :
    ∃ G : SimpleGraph V, ∀ S : Finset V, Cluster G S → #S ≤ (4 * k + 2) * (4 * k + 2) := by
  obtain ⟨G, hG⟩ := exists_ramsey (V := V) (4 * k + 3) (by
    have h1 : (4 * k + 3).choose 2 = (4 * k + 3) * (2 * k + 1) := by
      rw [Nat.choose_two_right, show (4 * k + 3) * (4 * k + 3 - 1) = (4 * k + 3) * (2 * k + 1) * 2 by
        rw [show 4 * k + 3 - 1 = (2 * k + 1) * 2 by omega, mul_assoc], Nat.mul_div_cancel _ two_pos]
    calc 2 * (Fintype.card V).choose (4 * k + 3) ≤ 2 * (Fintype.card V) ^ (4 * k + 3) :=
          Nat.mul_le_mul_left 2 (Nat.choose_le_pow _ _)
      _ = 2 ^ (2 * k * (4 * k + 3) + 1) := by rw [hV, ← pow_mul, pow_succ, mul_comm]
      _ < _ := by
        rw [h1]
        exact Nat.pow_lt_pow_right one_lt_two (by nlinarith))
  refine ⟨G, card_cluster_le ?_ ?_⟩
  · intro T hT
    by_contra h
    obtain ⟨T', hT', hc⟩ := exists_subset_card_eq (show 4 * k + 3 ≤ #T by omega)
    exact (hG T' hc).1 (hT.subset (coe_subset.mpr hT'))
  · intro T hT
    by_contra h
    obtain ⟨T', hT', hc⟩ := exists_subset_card_eq (show 4 * k + 3 ≤ #T by omega)
    exact (hG T' hc).2 (Set.Pairwise.mono (coe_subset.mpr hT') hT)

end WeltonKhudairiTuiteTerminalSet
