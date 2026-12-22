import Conjectures.RohrbachCore

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


variable {α : Type} [Fintype α] {f : α → ℕ}

abbrev Rows (n K : ℕ) := Fin n × Fin K

structure Teams (n K : ℕ) (f : α → ℕ) where
  pair : Rows n K → α × α
  ok : ∀ u, edge f u.1.val (pair u)
  unique : Function.Injective pair

theorem select_pairs (h : ∀ z < n, K ≤ num (edge f z)) :
    Nonempty (Teams n K f) := by
  have hm : ∀ z : Fin n, Nonempty (Fin K ↪ {p // edge f z.val p}) := by
    intro z
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,← num_card]
    exact h _ z.isLt
  let a := fun z => Classical.choice (hm z)
  refine ⟨⟨fun u => (a u.1 u.2).val,fun u => (a u.1 u.2).property,?_⟩⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  change (a i u).val = (a j v).val at he
  have hi := (a i u).property.1
  rw [he] at hi
  have h' := (a j v).property.1
  have hij : i = j := Fin.ext (hi.symm.trans h')
  subst j
  exact Prod.ext rfl ((a i).injective (Subtype.ext he))

namespace Teams
variable (p : Teams n K f)

def team (u : Rows n K) : Fin 2 ↪ α where
  toFun i := if i = 0 then (p.pair u).1 else (p.pair u).2
  inj' := by
    intro i j he
    have hn := edge_ne (p.ok u)
    fin_cases i <;> fin_cases j <;> simp_all

theorem value (u : Rows n K) :
    (∑ i, (f (p.team u i) : ℤ)) = (u.1.val : ℤ) := by
  rw [Fin.sum_univ_two]
  exact_mod_cast (show f (p.team u 0) + f (p.team u 1) = u.1.val from (p.ok u).1)

theorem before (u : Rows n K) :
    Fintype.equivFin α (p.team u 0) < Fintype.equivFin α (p.team u 1) := (p.ok u).2

theorem inj (u v : Rows n K) (h₀ : p.team u 0 = p.team v 0)
    (h₁ : p.team u 1 = p.team v 1) : u = v := p.unique (Prod.ext h₀ h₁)

theorem recover (u v : Rows n K)
    (h : ∀ i, ∃ j, p.team u i = p.team v j) : u = v := by
  obtain ⟨i,hi⟩ := h 0
  obtain ⟨j,hj⟩ := h 1
  have hn : i ≠ j := by
    intro he
    subst j
    exact (by decide : (0 : Fin 2) ≠ 1) ((p.team u).injective (hi.trans hj.symm))
  fin_cases i <;> fin_cases j
  · exact (hn rfl).elim
  · exact p.inj u v hi hj
  · have ht := p.before u
    rw [hi,hj] at ht
    exact (p.before v).not_ge ht.le |>.elim
  exact (hn rfl).elim

end Teams

end
end Rohrbach
