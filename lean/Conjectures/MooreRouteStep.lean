import Conjectures.MooreRouteLarge

namespace MooreGap.Route
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype J] [DecidableEq I]

def over (S : Finset I) (f : I → Finset J) :=
  (S ×ˢ univ).filter fun p => p.2 ∈ f p.1

omit [DecidableEq I] in
theorem mem_over {S : Finset I} {f : I → Finset J} {i : I} {j : J} :
    (i,j) ∈ over S f ↔ i ∈ S ∧ j ∈ f i := by simp [over]

theorem card_over (S : Finset I) (f : I → Finset J) :
    (over S f).card = ∑ i ∈ S, (f i).card := by
  have sub : Set.MapsTo (fun p : I × J => p.1) ↑(over S f) ↑S := by
    rintro ⟨i,j⟩ hp
    exact (mem_over.mp hp).1
  rw [card_eq_sum_card_fiberwise sub]
  apply sum_congr rfl
  intro i hi
  refine card_bij (fun p _ => p.2) ?_ ?_ ?_
  · rintro ⟨x,y⟩ hp
    obtain ⟨h,rfl⟩ := mem_filter.mp hp
    exact (mem_over.mp h).2
  · intro p hp q hq e
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e
  · intro j hj
    exact ⟨(i,j),mem_filter.mpr ⟨mem_over.mpr ⟨hi,hj⟩,rfl⟩,rfl⟩

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d t : ℕ} {x y a b : V}

def costs (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (x y : V) :=
  ∑ p ∈ Trip G x y, (light G t x y p).card

def source (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :=
  over (univ : Finset (V × V)) fun p => over (Trip G p.1 p.2) (light G t p.1 p.2)

def target (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :=
  over (univ : Finset (V × V)) fun p => over (Trip G p.1 p.2)
    fun q => if w G p.1 p.2 ≤ t then (Trip G p.1 p.2).erase q else ∅

theorem Thin.rotate_bound (h : Thin G) (t : ℕ) :
    (source G t).card ≤ (target G t).card := by
  refine card_le_card_of_injOn
    (fun ⟨(x,y),(a,b),(u,v)⟩ => ((b,u),(a,x),(y,v))) ?_ ?_
  · rintro ⟨⟨x,y⟩,⟨a,b⟩,⟨u,v⟩⟩ hp
    obtain ⟨_,hp⟩ := mem_over.mp hp
    obtain ⟨p,q⟩ := mem_over.mp hp
    obtain ⟨q,le⟩ := mem_filter.mp q
    obtain ⟨ne,q⟩ := mem_erase.mp q
    obtain ⟨r,s,diff⟩ := h.rotate p q ne
    refine mem_over.mpr ⟨mem_univ _,mem_over.mpr ⟨r,?_⟩⟩
    change w G b u ≤ t at le
    simpa only [ite_eq_left le] using (show (y,v) ∈ (Trip G b u).erase (a,x)
      from mem_erase.mpr ⟨diff.symm,s⟩)
  · rintro ⟨⟨x,y⟩,⟨a,b⟩,⟨u,v⟩⟩ _ ⟨⟨x',y'⟩,⟨a',b'⟩,⟨u',v'⟩⟩ _ eq
    simp only [Prod.mk.injEq] at eq ⊢
    tauto

end
end MooreGap.Route
