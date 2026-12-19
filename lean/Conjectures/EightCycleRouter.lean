import Conjectures.EightCycleRetain

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}

theorem connect (hs : a ∈ S) (ha : a ∈ B) (hb : b ∈ B)
    (hne : a ≠ b) (hg : ¬bad G A a b) (w t : α) :
    ∃ p ∈ retained G A B w S, p ≠ t ∧
      (cut G (insert w (retained G A B w S)) B).Adj p a ∧
      (cut G (insert w (retained G A B w S)) B).Adj p b := by
  obtain ⟨p,hp,ht,h1,h2⟩ := witness hne hg w t
  have hv : p ∈ retained G A B w S := mem_filter.mpr
    ⟨hp,two_neighbors ha hb hne h1 h2,a,mem_nbr.mpr ⟨ha,h1⟩,hs⟩
  exact ⟨p,hv,ht,cut_edge (mem_insert_of_mem hv) ha h1,cut_edge (mem_insert_of_mem hv) hb h2⟩

theorem routed (hd : Disjoint A B) (hw : w ∈ A) (hh : ∀ b ∈ B, G.Adj w b)
    (hs : S ⊆ B) (hz : z ∈ S) (hp : ∀ a ∈ B, ¬bad G A z a)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬bad G A a b) :
    Router (cut G (insert w (retained G A B w S)) B) w z (retained G A B w S) B S := by
  refine ⟨?_,?_,fun _ _ he => he.2,?_,?_,?_,hs,hz,?_,?_⟩
  · exact hd.mono_left (insert_subset hw (retained_sub.trans (erase_subset _ _)))
  · exact fun hw => notMem_erase _ _ (retained_sub hw)
  · exact fun _ hb => cut_edge (mem_insert_self _ _) hb (hh _ hb)
  · intro u hu b
    obtain ⟨c,hc,hne,he⟩ := extra_edge (mem_filter.mp hu).2.1 b
    exact ⟨c,hc,hne,cut_edge (mem_insert_of_mem hu) hc he⟩
  · intro u hu
    obtain ⟨a,ha,has⟩ := (mem_filter.mp hu).2.2
    exact ⟨a,has,cut_edge (mem_insert_of_mem hu) (hs has) (mem_nbr.mp ha).2⟩
  · intro a ha hne t
    obtain ⟨p,hv,ht,he,hf⟩ := connect hz (hs hz) ha hne.symm (hp a ha) w t
    exact ⟨p,hv,ht,hf,he⟩
  · intro a ha b hb hne
    obtain ⟨p,hv,_,he,hf⟩ := connect ha (hs ha) (hs hb) hne (h a ha b hb hne) w w
    exact ⟨p,hv,he,hf⟩

end
end EightCycle
