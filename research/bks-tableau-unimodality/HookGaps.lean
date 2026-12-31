import HookLabels

/-!
# Numerical semigroup gaps among the hooks

Apply the matching bound to all hooks whose lengths are nongaps.
All matching sums are nongaps by closure. Compare the two counts.
-/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells Moves

structure Closed (G : Finset ℕ) : Prop where
  zero : 0 ∉ G
  add : ∀ x, x ∉ G → ∀ y, y ∉ G → x+y ∉ G

def tally (G : Finset ℕ) (a : Shape) :=
  ((hooks a).filter fun h => h ∈ G).length

def before (G : Finset ℕ) (n : ℕ) := G.filter (fun t => t ≤ n)

variable {a : Shape} {G : Finset ℕ}

theorem row_tally (G : Finset ℕ) (a : Shape) :
    tally G a = ∑ i : Fin a.length,
      ((range (width a i.val)).filter fun b => hook a i b ∈ G).card := by
  let num := fun i : Fin a.length =>
    ((range (width a i.val)).filter fun b => hook a i b ∈ G).card
  have count (i : Fin a.length) :
      ((row a i).filter fun h => h ∈ G).length = num i := by
    rw [row,List.filter_map,List.length_map,
      ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    have eq (n) : (List.range n).toFinset = range n := by ext; simp
    simp [num,Function.comp_def,List.toFinset_filter,eq]
  have aux (l : List (Fin a.length)) :
      ((l.flatMap (row a)).filter fun h => h ∈ G).length = (l.map num).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.filter_append,List.length_append,ih,count,
        List.map_cons,List.sum_cons]
  rw [tally,hooks,aux,← Fin.sum_univ_def]

theorem cells_total (a : Shape) : (∑ i : Fin a.length, width a i.val) = a.sum := by
  rw [← Fin.sum_univ_getElem a]
  exact sum_congr rfl fun i _ => by simp [width,i.isLt]

/-- Inequality G1 for arbitrary diagrams and arbitrary finite gap sets. -/
theorem lower (ha : a.Pairwise (· ≥ ·)) (sem : Closed G) :
    (before G a.sum).card ≤ tally G a := by
  let marks := fun i : Fin a.length =>
    (range (width a i.val)).filter fun b => ¬ hook a i b ∈ G
  have cell : ∀ i, ∀ b ∈ marks i, b < width a i.val :=
    fun _ _ h => mem_range.mp (mem_filter.mp h).1
  have ant := decreasing ha
  obtain ⟨S,big,get⟩ := rooks ant cell
  have sep : Disjoint S (before G a.sum) := by
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨_,f,m,rfl⟩ := get x hx
    have out : score (targets a) f ∈ (↑G : Set ℕ)ᶜ := by
      refine additive m _ sem.zero sem.add ?_
      intro p hp q hq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      rw [choices,(rows ant).injective.extend_apply] at hq
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
      rw [(difference ant i (cell i b hb)).2]
      exact (mem_filter.mp hb).2
    exact out (mem_filter.mp h).1
  have sub : S ∪ before G a.sum ⊆ range (a.sum+1) := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le ((mem_union.mp hx).elim
      (fun h => (get x h).1) (fun h => (mem_filter.mp h).2)))
  have budget' := card_le_card sub
  rw [card_union_of_disjoint sep,card_range] at budget'
  have t : tally G a + (∑ i, (marks i).card) = a.sum := by
    rw [row_tally,← sum_add_distrib,← cells_total a]
    apply sum_congr rfl
    intro i _
    unfold marks
    rw [card_filter_add_card_filter_not,card_range]
  omega

end HookAudit.Gaps
