import Conjectures.UlamPairColumn
import Conjectures.UlamPairTier

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Pairs
open Duo Real Filter
variable [DecidableEq V] {A B Q R : System V} {T U : Finset V} {g : Finset V → Finset V}
  {s h d j b : ℕ} {p : Equiv.Perm V}

/-- After the heavily repeated pairs have been removed, a single level in
the tripartite projection still has enough pairs to use the embedding lemma. -/
theorem level [Fintype V] (tr : Triple B) (hm : 0 < m) (size : m ≤ 2*B.card)
    (sm : ∀ e : Finset V, e.card = 2 → codegree B e ≤ s) :
    ∃ z : ℕ, 0 < z ∧ z ≤ s ∧ ∃ R g, Fan B R g z ∧ m ≤ 216*z^2*R.card ∧
      (∀ e ∈ R, (g e).card ≤ s) ∧
      (∀ x l, (R.filter fun e => x ∈ e ∧ l ∈ g e).card ≤ s) := by
  obtain ⟨R,g,a,l⟩ := columns tr sm
  obtain ⟨j,hj,b⟩ := tier (s:=s) (fun j => (R.filter fun e => j+1 ≤ (g e).card).card) hm
    (by rw [layer_count a.sites]; omega)
  refine ⟨j+1,by omega,mem_range.mp hj,_,g,?_,b,?_,?_⟩
  · intro e he
    obtain ⟨i,d⟩ := mem_filter.mp he
    refine ⟨a.pairs e i,d,fun x hx => ⟨fun h => (a.edges e i x hx).1 ?_,(a.edges e i x hx).2⟩⟩
    obtain ⟨f,hf,h⟩ := mem_biUnion.mp h
    exact cover (mem_filter.mp hf).1 h
  · exact fun e he => a.sites e (mem_filter.mp he).1
  intro x y
  refine le_trans (card_le_card ?_) (a.local_bound x y)
  intro e he
  obtain ⟨u,v⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨(mem_filter.mp u).1,v⟩

end Pairs

end
end Ulam
