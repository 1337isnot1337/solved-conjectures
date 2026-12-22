import Conjectures.MooreGapLarge

/-! In a graph on two T-sets plus e vertices, adjacent disjoint T-sets
leave just e exceptions to switching membership. Around an odd closed
walk, every vertex is an exception for at least one edge. -/

namespace MooreGap.EvenWalk
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (R : V → Finset V)

def misses {u v : V} (p : G.Walk u v) :=
  univ.filter fun a => ¬ (Even p.length ↔ (a ∈ R u ↔ a ∈ R v))

theorem misses_nil (u : V) : (misses R (SimpleGraph.Walk.nil : G.Walk u u)).card = 0 := by
  simp [misses]

theorem misses_step {u w v : V} (h : G.Adj u w) (p : G.Walk w v)
    (dis : Disjoint (R u) (R w)) :
    misses R (p.cons h) ⊆ (R u ∪ R w)ᶜ ∪ misses R p := by
  intro a ha
  have ne : a ∈ R u → a ∉ R w := fun h => Finset.disjoint_left.mp dis h
  simp only [misses,mem_filter,mem_univ,true_and,SimpleGraph.Walk.length_cons,
    Nat.even_add_one,mem_union,mem_compl] at ha ⊢
  tauto

theorem misses_bound {s e : ℕ} (size : ∀ u, (R u).card = s)
    (dis : ∀ ⦃u v⦄, G.Adj u v → Disjoint (R u) (R v)) (eq : Fintype.card V = 2*s+e)
    {u v : V} (p : G.Walk u v) : (misses R p).card ≤ p.length*e := by
  induction p with
  | nil => rw [misses_nil]; exact Nat.zero_le _
  | @cons a b c h p ih =>
    have d := dis h
    have sz : (R a ∪ R b)ᶜ.card = e := by
      rw [card_compl,card_union_of_disjoint d,size,size,eq]
      omega
    have cover := (card_le_card (misses_step R h p d)).trans (card_union_le _ _)
    rw [SimpleGraph.Walk.length_cons,Nat.succ_mul]
    omega

theorem closed_even {s e : ℕ} (size : ∀ u, (R u).card = s)
    (dis : ∀ ⦃u v⦄, G.Adj u v → Disjoint (R u) (R v)) (eq : Fintype.card V = 2*s+e)
    {u : V} (p : G.Walk u u) (lim : p.length*e < Fintype.card V) : Even p.length := by
  have cost := misses_bound R size dis eq p
  by_contra odd
  have bad : misses R p = univ := by ext; simp [misses,odd]
  rw [bad,card_univ] at cost
  omega

end
end MooreGap.EvenWalk
