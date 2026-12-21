import Conjectures.CageGraphPath

namespace MooreGap.Cage.Graph
open Finset SimpleGraph EvenWalk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d m : ℕ}

variable {u v w x : V} {p q : G.Walk u v} {j n : ℕ}

theorem prepend_mem (e : G.Adj w u) (hp : p ∈ row G j u v) (ne : p.snd ≠ w)
    {t : G.Walk w x} (ht : t ∈ Walk.away G n u w x) (len : m = j+n+1) :
    t.reverse.append (p.cons e) ∈ row G m x v := by
  obtain ⟨⟨lt,rt⟩,diff⟩ := Walk.mem_away.mp ht
  obtain ⟨lp,rp,ep⟩ := mem_row.mp hp
  refine mem_row.mpr ⟨?_, reverse_extend ⟨ne,rp⟩ rt (by rw [SimpleGraph.Walk.snd_cons]; exact diff), ?_⟩
  · rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons]
    omega
  · rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons]
    simp only [Nat.even_iff] at ep ⊢
    omega

theorem prepend_count (e : G.Adj w u) (hp : p ∈ row G j u v) (hq : q ∈ row G j u v)
    (diff : p ≠ q) (np : p.snd ≠ w) (nq : q.snd ≠ w)
    (len : m = j+n+1) (pos : (Walk.away G n u w x).Nonempty) :
    1 + Walk.tailCount G n u w x ≤ (row G m x v).card := by
  let f (t : G.Walk w x) := t.reverse.append (p.cons e)
  obtain ⟨s,hs⟩ := pos
  let b := s.reverse.append (q.cons e)
  have lengths {a b : G.Walk w x} (ha : a ∈ Walk.away G n u w x)
      (hb : b ∈ Walk.away G n u w x) : a.reverse.length = b.reverse.length := by
    rw [SimpleGraph.Walk.length_reverse,SimpleGraph.Walk.length_reverse,
      (Walk.mem_away.mp ha).1.1,(Walk.mem_away.mp hb).1.1]
  have inj : Set.InjOn f (↑(Walk.away G n u w x)) := by
    intro a ha b hb eq
    exact SimpleGraph.Walk.reverse_injective (split_walk (lengths ha hb) eq).1
  have fresh : b ∉ (Walk.away G n u w x).image f := by
    intro h
    obtain ⟨a,ha,eq⟩ := mem_image.mp h
    have ne : p.cons e ≠ q.cons e := by simpa using diff
    exact ne (split_walk (lengths ha hs) eq).2
  have sub : insert b ((Walk.away G n u w x).image f) ⊆ row G m x v := by
    refine insert_subset (prepend_mem e hq nq hs len) ?_
    intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    exact prepend_mem e hp np ht len
  have h := card_le_card sub
  rw [card_insert_of_notMem fresh, card_image_of_injOn inj, add_comm] at h
  exact h

end
end MooreGap.Cage.Graph
