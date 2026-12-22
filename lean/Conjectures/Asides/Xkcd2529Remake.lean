import Conjectures.Asides.Xkcd2529Choices
import Conjectures.Asides.Xkcd2529Deficit

/-! # Changing a factor without moving the set of marks -/

namespace MarbleWalk.Grouping
open Finset Slots Blocks
variable {N k i : ℕ} {w v a b u : Path} {x : Point}

private theorem every {w : Path} (hw : SAW (1*k) w) {p : Point} :
    p ∈ beads 1 k w ↔ p ∈ w ∧ p ≠ origin := by
  rw [one_mul] at hw
  have hm := (marks_every k w).resolve_right (by rw [hw.1]; omega)
  have ht : w.take k = w.dropLast := by
    calc
      _ = (w.dropLast ++ [origin]).take w.dropLast.length := by rw [hw.recover,hw.body_length]
      _ = _ := List.take_left
  rw [beads,List.mem_toFinset,hm,ht]
  conv => rhs; rw [← hw.recover]
  simp only [List.mem_append,List.mem_singleton]
  exact ⟨fun h => ⟨Or.inl h,fun e => hw.no_origin (e ▸ h)⟩,fun h => h.1.resolve_right h.2⟩

private theorem preserve (hN : 0 < N)
    (hw : SAW (N*k) (a ++ slot (long N) x ++ b)) (hv : SAW (N*k) (a ++ shift x u ++ b))
    (hu : u.length = size (long N))
    (he : N = 1 → ∀ p, p ∈ u ↔ p ∈ shape true)
    (hg : 1 < N → ∀ i < 16, N ∣ a.length+i → u[i]? = (shape false)[i]?) :
    beads N k (a ++ shift x u ++ b) = beads N k (a ++ slot (long N) x ++ b) := by
  by_cases h : N = 1
  · subst N
    ext p
    rw [every hv,every hw]
    simp only [List.mem_append,slot,shift_mem,he rfl,long,decide_true]
  rw [beads_eq hv,beads_eq hw]
  have hf : long N = false := by simp [long,h]
  rw [hf] at hu ⊢
  apply image_congr
  intro j _
  dsimp only [mark,site]
  have hs := slot_length false x
  have ht := shift_length x u
  by_cases hl : N*j < a.length+16
  · rw [List.getElem?_append_left (show N*j < (a ++ shift x u).length by rw [List.length_append,ht,hu]; exact hl),
      List.getElem?_append_left (show N*j < (a ++ slot false x).length by rw [List.length_append,hs]; exact hl)]
    by_cases hj : N*j < a.length
    · rw [List.getElem?_append_left hj,List.getElem?_append_left hj]
    have hj := le_of_not_gt hj
    have hm := hg (by omega) (N*j-a.length) (by omega)
      (by rw [Nat.add_sub_of_le hj];exact dvd_mul_right _ _)
    rw [List.getElem?_append_right hj,List.getElem?_append_right hj,slot,shift,shift,
      List.getElem?_map,List.getElem?_map,hm]
  have le : (a ++ slot false x).length ≤ N*j := by rw [List.length_append,hs];exact le_of_not_gt hl
  have eq : (a ++ shift x u).length = (a ++ slot false x).length := by
    rw [List.length_append,List.length_append,ht,hs,hu]
  rw [List.getElem?_append_right (eq.trans_le le),List.getElem?_append_right le,eq]

theorem remake (hN : 0 < N) (hw : SAW (N*k) w) (ho : occurs w (long N) i) :
    ∃ v, SAW (N*k) v ∧ beads N k v = beads N k w ∧ v.take i = w.take i ∧
      v.take (i+size (long N)) ≠ w.take (i+size (long N)) ∧
      v.drop (i+size (long N)) = w.drop (i+size (long N)) := by
  obtain ⟨a,b,x,rfl,rfl⟩ := occurs_iff.mp ho
  obtain ⟨u,⟨hne,hu,hh,hl,hc,hd,hs⟩,he,hg⟩ := replacement hN a.length
  have hs₁ : (a ++ shift x u).length = a.length + size (long N) := by simp [hu]
  have hs₂ : (a ++ slot (long N) x).length = a.length + size (long N) := by simp
  have hv : SAW (N*k) (a ++ shift x u ++ b) := by
    apply reroute hw (shift_chain _ hc) ((shift_nodup _ _).mpr hd)
    · simp [shift,hh]
    · simp [shift,hl]
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := shift_mem.mp hp
      exact shift_mem.mpr ⟨q,hs q hq,rfl⟩
    · have := hw.1
      rwa [List.length_append,hs₂,← hs₁,← List.length_append] at this
  refine ⟨_,hv,preserve hN hw hv hu he hg,?_,?_,?_⟩
  · simp only [List.append_assoc,List.take_left]
  · rw [List.take_left' hs₁,List.take_left' hs₂]
    exact fun e => hne (shift_injective x (List.append_cancel_left e))
  · rw [List.drop_left' hs₁,List.drop_left' hs₂]

end MarbleWalk.Grouping
