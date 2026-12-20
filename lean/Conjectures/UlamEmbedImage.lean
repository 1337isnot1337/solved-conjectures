import Conjectures.UlamEmbedOutput
import Conjectures.UlamEmbedDiscard
import Conjectures.UlamConcentratedDefs

namespace Ulam.Embed
open Finset Function Real
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {Q R : System V} {l : Finset V → Finset V}
    {P : Finset (V × V)} {g f : V → V} {Y T J : Finset V} {x y v : V}

structure Drawn (Q R : System V) (l : Finset V → Finset V)
    (T Y : Finset V) (P : Finset (V × V)) (g f : V → V) : Prop
    extends Placement Q R l P g f where
  inside : ∀ p ∈ P, p.1 ∈ Y ∧ p.2 ∈ T
  away : ∀ p ∈ P, ∀ x ∈ T, g p.1 ≠ f x

def batch (y : V) (J : Finset V) := ({y} : Finset V) ×ˢ J

omit [DecidableEq V] in
theorem mem_batch {p : V × V} :
    p ∈ batch y J ↔ p.1 = y ∧ p.2 ∈ J := by simp only [batch, mem_product, mem_singleton]

theorem Drawn.split (h : Drawn Q R l T Y P g f) (hy : y ∉ Y)
    {p : V × V} (m : p ∈ P ∪ batch y J) (v : V) :
    (p ∈ P ∧ update g y v p.1 = g p.1) ∨
      (p.1 = y ∧ p.2 ∈ J ∧ update g y v p.1 = v) := by
  rcases mem_union.mp m with a|a
  · have ne : p.1 ≠ y := by
      intro e
      exact hy (e ▸ (h.inside p a).1)
    exact Or.inl ⟨a,update_of_ne ne _ _⟩
  obtain ⟨eq,i⟩ := mem_batch.mp a
  exact Or.inr ⟨eq,i,by rw [eq,update_self]⟩

theorem Drawn.card_add (h : Drawn Q R l T Y P g f) (hy : y ∉ Y) (J : Finset V) :
    (P ∪ batch y J).card = P.card + J.card := by
  have d : Disjoint P (batch y J) := by
    apply disjoint_left.mpr
    exact fun p hp m => hy ((mem_batch.mp m).1 ▸ (h.inside p hp).1)
  rw [card_union_of_disjoint d]
  simp [batch]

theorem Drawn.append (h : Drawn Q R l T Y P g f) (hy : y ∉ Y)
    (inj : Set.InjOn f ↑T) (sub : J ⊆ T)
    (src : ∀ x ∈ J, ({y,x} : Finset V) ∈ Q)
    (hit : ∀ x ∈ J, ({v,f x} : Finset V) ∈ R)
    (free : ∀ p ∈ P, g p.1 ≠ v) (avoid : ∀ x ∈ T, v ≠ f x)
    (clean : (↑J : Set V).PairwiseDisjoint (fun x => l {v,f x}))
    (old : ∀ p ∈ P, ∀ x ∈ J, Disjoint (l {g p.1,f p.2}) (l {v,f x})) :
    Drawn Q R l T (insert y Y) (P ∪ batch y J) (update g y v) f := by
  have inside (p) (m : p ∈ P ∪ batch y J) : p.1 ∈ insert y Y ∧ p.2 ∈ T := by
    rcases h.split hy m v with ⟨a,_⟩|⟨a,b,_⟩
    · exact ⟨mem_insert_of_mem (h.inside _ a).1,(h.inside _ a).2⟩
    exact ⟨mem_insert.mpr (Or.inl a),sub b⟩
  have away (p) (m : p ∈ P ∪ batch y J) (x) (hx : x ∈ T) : update g y v p.1 ≠ f x := by
    rcases h.split hy m v with ⟨a,e⟩|⟨_,_,e⟩
    · rw [e]; exact h.away p a x hx
    rw [e]; exact avoid x hx
  refine ⟨⟨?_,?_,?_,fun _ a _ b e => inj (inside _ a).2 (inside _ b).2 e,
    fun _ a _ b => away _ a _ (inside _ b).2,?_⟩,inside,away⟩
  · intro p m
    rcases h.split hy m v with ⟨a,_⟩|⟨a,b,_⟩
    · exact h.src _ a
    rw [a]; exact src _ b
  · intro p m
    rcases h.split hy m v with ⟨a,e⟩|⟨_,a,e⟩ <;> rw [e]
    · exact h.hit _ a
    exact hit _ a
  · intro p m q n e
    rcases h.split hy m v with ⟨a,i⟩|⟨a,_,i⟩ <;>
      rcases h.split hy n v with ⟨b,j⟩|⟨b,_,j⟩ <;> rw [i,j] at e
    · exact h.rows _ a _ b e
    · exact False.elim (free _ a e)
    · exact False.elim (free _ b e.symm)
    exact a.trans b.symm
  intro p m q n ne
  change Disjoint (l {update g y v p.1,f p.2}) (l {update g y v q.1,f q.2})
  rcases h.split hy m v with ⟨a,i⟩|⟨a,u,i⟩ <;>
    rcases h.split hy n v with ⟨b,j⟩|⟨b,w,j⟩ <;> rw [i,j]
  · exact h.dis a b ne
  · exact old p a _ w
  · exact (old q b _ u).symm
  exact clean u w (fun e => ne (Prod.ext (a.trans b.symm) e))

end
end Ulam.Embed
