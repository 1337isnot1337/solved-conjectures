import Conjectures.PCFLowCost

/-! Constructing and finishing the low-degree invariant. -/

namespace PCF

open Finset

variable {V C : Type} [DecidableEq V] [DecidableEq C] {N : V → Finset V}
  {A : V → Finset C} {X Y : Finset V} {W : ↥Y → Finset V}
  {f : V → Option C} {c : V → C} {h Δ L : ℕ}

def excluded (N : V → Finset V) (X Y : Finset V) (c : V → C) (i : V) :=
  if i ∈ Y then palette (initial X c) (N i) else ∅

theorem excluded_cap (N : V → Finset V) (X : Finset V) (c : V → C) (L : ℕ)
    (v : V) (hv : v ∈ exceptions N X L) :
    (excluded N X (exceptions N X L) c v).card ≤ L := by
  rw [excluded,ite_eq_left hv]
  have sub : palette (initial X c) (N v) ⊆ (front N X v).image (initial X c) := by
    intro a ha
    obtain ⟨na,used⟩ := mem_erase.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp used
    have ix : i ∈ X := by
      by_contra hin
      exact na (ite_eq_right hin)
    exact mem_image_of_mem _ (mem_inter.mpr ⟨hi,ix⟩)
  exact (card_le_card sub).trans (card_image_le.trans (mem_filter.mp hv).2.le)

theorem ready_initial (hw : Designated N X Y h W)
    (count : ∀ v ∉ Y, min h (front N X v).card ≤ (witnesses c (front N X v)).card) :
    Ready N X Y h W (excluded N X Y c) (initial X c) := by
  refine ⟨fun x hx => by simp [initial,hx],?_,?_⟩
  · intro v
    by_cases hv : v ∈ Y
    · right
      intro i hi
      obtain ⟨hn,col,out⟩ := mem_filter.mp hi
      rw [excluded,ite_eq_left hv] at out
      exact (out (mem_erase.mpr ⟨col,mem_image_of_mem _ hn⟩)).elim
    have bound := count v hv
    unfold Protected
    rw [initial_singles]
    rcases min_le_iff.mp bound with large|all
    · exact Or.inl large
    right
    have sub : witnesses c (front N X v) ⊆ front N X v := filter_subset _ _
    rw [← front,eq_of_subset_of_card_le sub all]
    intro i hi
    obtain ⟨hn,col,_⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨hn,by by_contra ne; exact col (ite_eq_right ne)⟩
  intro i x hx
  have low := (mem_sdiff.mp (hw.sub i hx)).2
  simp [excluded,i.property,initial,low,palette]

theorem Ready.finish (hw : Designated N X Y h W)
    (ok : Ready N X Y h W (excluded N X Y c) f)
    (full : ∀ x, f x ≠ none) (v : V) :
    min h (N v).card ≤ (singles f (N v)).card := by
  rcases ok.safe v with enough|sub
  · exact (min_le_left _ _).trans enough
  apply le_trans _ (card_le_card sub)
  by_cases hv : v ∈ Y
  · let i : ↥Y := ⟨v,hv⟩
    apply (min_le_left _ _).trans
    rw [← hw.size i]
    exact card_le_card fun x hx => mem_filter.mpr
      ⟨(mem_sdiff.mp (hw.sub i hx)).1,full x,ok.designated i x hx⟩
  apply (min_le_right _ _).trans
  exact card_le_card fun x hx => mem_filter.mpr ⟨hx,full x,by simp [excluded,hv]⟩

theorem finish [Fintype V] (sn : Simple N) (pos : 1 ≤ h) (room : 8*(L+h) ≤ Δ)
    (lists : ∀ x, h*Δ < (A x).card) (ok : Coloring (aux N (high N Δ) h) A c)
    (count : ∀ v ∉ exceptions N (high N Δ) L,
      min h (front N (high N Δ) v).card ≤ (witnesses c (front N (high N Δ) v)).card) :
    ∃ g, PCFColor N A h g := by
  obtain ⟨W,hw⟩ := designate sn (by omega : 0 < Δ) room
  obtain ⟨g,pg,hg,_,full⟩ := fill sn
    (low_step sn pos room lists hw (excluded_cap N (high N Δ) c L)) univ
    (initial_proper ok) (ready_initial hw count)
  obtain ⟨a,ha,rfl⟩ := pg.total (fun x => full x (mem_univ _))
  exact ⟨a,ha,hg.finish hw (fun x => full x (mem_univ _))⟩

end PCF
