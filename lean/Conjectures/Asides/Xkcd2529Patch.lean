import Conjectures.Asides.Xkcd2529Route
import Conjectures.Asides.Xkcd2529Run

/-! # Replacing a short factor by a copy of the pattern -/

namespace MarbleWalk.Patterns
open Finset Slots
open scoped Classical
noncomputable section

def Spot (f : Bool) (w : Path) (p : Point) :=
  ∃ x, slot f x <:+: w ∧ (slot f x).head? = some p

def spots (f : Bool) (w : Path) := w.toFinset.filter (Spot f w)

structure Patch (f : Bool) (L : ℕ) (w : Path) (p : Point) (u v : Path) : Prop where
  old : u <:+: w
  first : u.head? = some p
  same : v.head? = u.head?
  last : v.getLast? = u.getLast?
  oldLen : u.length ≤ L
  newLen : v.length ≤ L
  simple : v.Nodup
  chain : v.IsChain Adj
  fresh : ∀ x ∈ v, x ∈ w → x ∈ u
  pat : Has f v

def room (f : Bool) (L : ℕ) (w : Path) :=
  w.toFinset.filter fun p => ∃ u v, Patch f L w p u v

variable {f : Bool} {w u v a b : Path} {p : Point} {L n : ℕ}

theorem head_mem (he : w.head? = some p) : p ∈ w := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp he
  exact List.mem_cons_self

theorem Spot.mem (he : Spot f w p) : p ∈ spots f w := by
  refine mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,he⟩
  obtain ⟨_,h,e⟩ := he
  exact h.subset (head_mem e)

theorem Has.nonempty (h : Has f w) : (spots f w).Nonempty := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x+(4,1),Spot.mem ⟨x,hx,slot_head _ _⟩⟩

theorem Patch.mem (h : Patch f L w p u v) : p ∈ room f L w :=
  mem_filter.mpr ⟨List.mem_toFinset.mpr (h.old.subset (head_mem h.first)),u,v,h⟩

theorem Patch.vfirst (h : Patch f L w p u v) : v.head? = some p := h.same.trans h.first

theorem Patch.old_ne (h : Patch f L w p u v) : u ≠ [] := by
  have := h.first
  rintro rfl
  contradiction

theorem Patch.new_ne (h : Patch f L w p u v) : v ≠ [] := by
  have := h.vfirst
  rintro rfl
  contradiction

theorem factor_chain (hw : w.IsChain Adj) (hu : u <:+: w) : u.IsChain Adj := by
  obtain ⟨a,b,rfl⟩ := hu
  exact (List.isChain_append.mp (List.isChain_append.mp hw).1).2.1

theorem Patch.safe (h : Patch f L (a ++ u ++ b) p u v) (hw : SAW n (a ++ u ++ b)) :
    ∃ m ≤ n+L, SAW m (a ++ v ++ b) := by
  obtain ⟨hal,hb,e₁⟩ := List.isChain_append.mp hw.chain
  obtain ⟨ha,_,e₂⟩ := List.isChain_append.mp hal
  obtain ⟨hdl,hdb,d₁⟩ := List.nodup_append.mp hw.2.2
  obtain ⟨hda,_,d₂⟩ := List.nodup_append.mp hdl
  have len := hw.1
  simp only [List.length_append] at len
  have hv := h.newLen
  have hv' := List.length_pos_iff.mpr h.new_ne
  refine ⟨a.length + v.length + b.length - 1,by omega,saw_iff.mpr ⟨?_,?_,?_,?_⟩⟩
  · simp only [List.length_append]
    omega
  · exact (ha.append h.chain (by rwa [h.same])).append hb
      (by rwa [List.getLast?_append,h.last,← List.getLast?_append])
  · rw [List.getLast?_append,List.getLast?_append,h.last,← List.getLast?_append,
      ← List.getLast?_append]
    exact hw.last
  · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hda,h.simple,?_⟩,hdb,?_⟩
    · rintro x hx y hy rfl
      have h' := h.fresh x hy (List.mem_append_left _ (List.mem_append_left _ hx))
      exact d₂ _ hx _ h' rfl
    · rintro x hx y hy rfl
      apply d₁ _ _ _ hy rfl
      rcases List.mem_append.mp hx with hx|hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (h.fresh x hx (List.mem_append_right _ hy))

theorem retain {s : Path} (hne : u ≠ []) (hs : s <:+: a ++ u ++ b)
    (sep : ∀ x ∈ s, x ∉ u) (v : Path) : s <:+: a ++ v ++ b := by
  rcases avoid_infix hne hs sep with ha|hb
  · exact (ha.trans List.infix_append_left).trans List.infix_append_left
  · exact hb.trans List.infix_append_right

end
end MarbleWalk.Patterns
