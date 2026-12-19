import Conjectures.PropertySRanks

/-! # Splitting each majority-sized subset into heads and tails -/

noncomputable section
namespace PropertyS
open Finset
open scoped Classical

abbrev Point (m : ℕ) := Fin (2*m - 1)
abbrev Half (m : ℕ) := {s : Finset (Point m) // s.card = m}

variable {m : ℕ}

def Meets (s t : Half m) : Prop := ∃ x, s.val ∩ t.val = {x}

theorem meets_symm (s t : Half m) : Meets s t ↔ Meets t s := by
  unfold Meets
  rw [inter_comm]

theorem majority_meets (hm : 0 < m) (s t : Half m) :
    ∃ x, x ∈ s.val ∧ x ∈ t.val := by
  have h := card_union_add_card_inter s.val t.val
  have h' := card_le_univ (s.val ∪ t.val)
  rw [s.property,t.property] at h
  rw [Fintype.card_fin] at h'
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (s.val ∩ t.val).card)
  exact ⟨x,mem_inter.mp hx⟩

def mate (s : Half m) (x : Point m) (hx : x ∈ s.val) : Half m :=
  ⟨insert x (univ \ s.val),by
    rw [card_insert_of_notMem (by simp [hx]), card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,s.property]
    have hp := card_pos.mpr ⟨x,hx⟩
    rw [s.property] at hp
    omega⟩

theorem mate_inter (s : Half m) (x : Point m) (hx : x ∈ s.val) :
    s.val ∩ (mate s x hx).val = {x} := by
  ext y
  simp [mate]
  grind

theorem mate_unique (s t : Half m) (x : Point m) (hx : x ∈ s.val)
    (h : s.val ∩ t.val = {x}) : mate s x hx = t := by
  apply Subtype.ext
  symm
  apply eq_of_subset_of_card_le _ (by rw [t.property,(mate s x hx).property])
  intro y hy
  by_cases hys : y ∈ s.val
  · have he : y ∈ ({x} : Finset _) := h ▸ mem_inter.mpr ⟨hys,hy⟩
    obtain rfl := mem_singleton.mp he
    exact mem_insert_self ..
  · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _,hys⟩)

def select (s : Half m) (P : Half m → Prop) [DecidablePred P] : Finset (Point m) :=
  s.val.filter fun x => ∃ t, s.val ∩ t.val = {x} ∧ P t

theorem card_select (s : Half m) (P : Half m → Prop) [DecidablePred P] :
    (select s P).card = #{t | Meets s t ∧ P t} := by
  apply card_bij (fun x hx => mate s x (mem_filter.mp hx).1)
  · intro x hx
    obtain ⟨hm,t,ht,hp⟩ := mem_filter.mp hx
    rw [mate_unique s t x hm ht]
    exact mem_filter.mpr ⟨mem_univ _,⟨x,ht⟩,hp⟩
  · intro x hx y hy he
    have h := mate_inter s x (mem_filter.mp hx).1
    rw [he,mate_inter] at h
    exact (singleton_inj.mp h).symm
  · intro t ht
    obtain ⟨_,⟨x,he⟩,hp⟩ := mem_filter.mp ht
    have hx := (mem_inter.mp (he.symm ▸ mem_singleton_self x : x ∈ s.val ∩ t.val)).1
    exact ⟨x,mem_filter.mpr ⟨hx,t,he,hp⟩,mate_unique s t x hx he⟩

theorem degree (s : Half m) : #{t | Meets s t} = m := by
  have he : select s (fun _ => True) = s.val := by
    apply Subset.antisymm (filter_subset ..)
    intro x hx
    exact mem_filter.mpr ⟨hx,_,mate_inter s x hx,trivial⟩
  have h := card_select s (fun _ => True)
  rw [he,s.property] at h
  simpa using h.symm

structure Split (m : ℕ) where
  take : Bool → ℕ → Half m → Finset (Point m)
  sub : ∀ b k s, take b k s ⊆ s.val
  count : ∀ b k s, k ≤ m → (take b k s).card = k
  safe : ∀ a b, a+b ≤ m → ∀ s t x, s.val ∩ t.val = {x} →
    x ∈ take false a s → x ∉ take true b t

theorem split_exists (m : ℕ) : Nonempty (Split m) := by
  obtain ⟨f,_,h₁,h₂⟩ := factor m (Meets (m := m)) degree (by
    intro t
    convert degree t using 2
    ext s
    simp [meets_symm s t])
  let L (k : ℕ) (s : Half m) := select s (fun t => f s t < k)
  let R (k : ℕ) (t : Half m) := select t (fun s => f s t < k)
  refine ⟨⟨fun b k s => if b then s.val \ R (m-k) s else L k s, ?_,?_,?_⟩⟩
  · intro b k s
    cases b
    · exact filter_subset ..
    · exact sdiff_subset
  · intro b k s hk
    cases b
    · change (L k s).card = k
      unfold L
      rw [card_select]
      refine Eq.trans (congrArg Finset.card ?_) (h₁ s k hk)
      ext t
      simp
    · change (s.val \ R (m-k) s).card = k
      have he : (R (m-k) s).card = m-k := by
        unfold R
        rw [card_select]
        refine Eq.trans (congrArg Finset.card ?_) (h₂ s (m-k) (by omega))
        ext t
        simp [meets_symm s t]
      rw [card_sdiff_of_subset (show R (m-k) s ⊆ s.val from filter_subset ..),he,s.property]
      omega
  · intro a b hab s t x he hL hR
    obtain ⟨hx,v,hv,hlt⟩ := mem_filter.mp (show x ∈ L a s from hL)
    have hvt := (mate_unique s v x hx hv).symm.trans (mate_unique s t x hx he)
    subst v
    have h := mem_sdiff.mp (show x ∈ t.val \ R (m-b) t from hR)
    exact h.2 (mem_filter.mpr ⟨h.1,s,(inter_comm ..).trans he,by omega⟩)

end PropertyS
