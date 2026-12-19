import Conjectures.Asides.Xkcd2529Means
import Conjectures.Asides.Xkcd2529Offsets

/-! # Subadditivity of the best score when cutting at a marked time -/

namespace MarbleWalk
open Finset Blocks
open scoped Classical
noncomputable section

variable {a b w : Path} {N k m i : ℕ}

theorem mark_join_right (hb : SAW (N*m) b) (hN : 0 < N) (hi : i < m) (a : Path) :
    mark N i (join a b) = tip a + mark N i b := by
  have h : N*i < N*m := Nat.mul_lt_mul_of_pos_left hi hN
  have hl : N*i < (shift (tip a) b.dropLast).length := by rw [shift_length,hb.body_length]; exact h
  have h' : N*i < b.length - 1 := by rw [hb.1]; omega
  rw [mark,site,join,List.getElem?_append_left hl,shift,List.getElem?_map,List.getElem?_dropLast]
  simp [mark,site,List.getElem?_eq_getElem (show N*i < b.length by omega),h']

theorem mark_join_left (hb : SAW (N*m) b) (a : Path) (i : ℕ) :
    mark N (m+i) (join a b) = mark N i a := by
  have h : (shift (tip a) b.dropLast).length = N*m := (shift_length _ _).trans hb.body_length
  rw [mark,Nat.mul_add,site,join,List.getElem?_append_right (by omega),h,Nat.add_sub_cancel_left]
  rfl

theorem beads_join (hN : 0 < N) (ha : SAW (N*k) a) (hb : SAW (N*m) b)
    (hw : SAW (N*(k+m)) (join a b)) :
    beads N (k+m) (join a b) = beads N k a ∪ (beads N m b).image (tip a+·) := by
  rw [beads_eq hw,beads_eq ha,beads_eq hb]
  ext x
  simp only [mem_image,mem_range,mem_union]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases h : i < m
    · exact Or.inr ⟨_,⟨i,h,rfl⟩,(mark_join_right hb hN h a).symm⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    exact Or.inl ⟨j,by omega,(mark_join_left hb a j).symm⟩
  · rintro (⟨i,hi,rfl⟩|⟨_,⟨i,hi,rfl⟩,rfl⟩)
    · exact ⟨m+i,by omega,mark_join_left hb a i⟩
    · exact ⟨i,by omega,mark_join_right hb hN hi a⟩

theorem maximum_join (hN : 0 < N) (ha : SAW (N*k) a) (hb : SAW (N*m) b)
    (hw : SAW (N*(k+m)) (join a b)) :
    maximum N (k+m) (join a b) ≤ maximum N k a + maximum N m b := by
  obtain ⟨l,hl⟩ := (score_spec (beads N (k+m) (join a b))).2
  have sub : l.trace (beads N (k+m) (join a b)) ⊆ l.trace (beads N k a) ∪
      ((l.offset (tip a)).trace (beads N m b)).image (tip a+·) := by
    intro p hp
    obtain ⟨hp,e⟩ := Line.mem_trace.mp hp
    rw [beads_join hN ha hb hw] at hp
    rcases mem_union.mp hp with hp|hp
    · exact mem_union_left _ (Line.mem_trace.mpr ⟨hp,e⟩)
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have h := Line.offset_on (q := q) e
    rw [add_sub_cancel_right] at h
    exact mem_union_right _ (mem_image.mpr ⟨q,Line.mem_trace.mpr ⟨hq,h⟩,rfl⟩)
  rw [maximum,← hl]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (Line.trace_le_score _ _) (card_image_le.trans (Line.trace_le_score _ _))))

namespace Perfect

def H (N k : ℕ) := count N k k
def missing (N k : ℕ) (w : Path) := k - maximum N k w
def near (N k j : ℕ) := ((space (N*k)).filter fun w => k ≤ maximum N k w + j).card

theorem H_pos (hN : 0 < N) (k : ℕ) : 0 < H N k := by
  obtain ⟨w,h⟩ := Bridges.pole (N*k)
  have hw : SAW (N*k) w := h.length ▸ h.arch.1.walk
  unfold H count
  apply card_pos.mpr
  refine ⟨w,mem_filter.mpr ⟨mem_space.mpr hw,le_antisymm (maximum_le N k w) ?_⟩⟩
  apply le_trans _ (Line.trace_le_score (Line.vertical 0) _)
  apply le_trans (beads_card hN hw).symm.le
  apply card_le_card
  intro p hp
  exact Line.mem_trace.mpr ⟨hp,by simp [Line.On,Line.vertical,h.axis p (beads_subset hN hw hp)]⟩

theorem H_le (N k j : ℕ) : H N k ≤ near N k j := by
  unfold H count near
  apply card_le_card
  intro w hw
  obtain ⟨hw,he⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hw,by omega⟩

theorem submult (hN : 0 < N) (k m : ℕ) : H N (k+m) ≤ H N k * H N m := by
  let X := fun t => (space (N*t)).filter fun w => maximum N t w = t
  have h : X (k+m) ⊆ (X k ×ˢ X m).image (fun p => join p.1 p.2) := by
    intro w hw
    obtain ⟨hw,e⟩ := mem_filter.mp hw
    have hs := mem_space.mp hw
    have hs' := hs
    rw [Nat.mul_add] at hs'
    obtain ⟨a,b,ha,hb,rfl⟩ := cut hs'
    have g := maximum_join hN ha hb hs
    have := maximum_le N k a
    have := maximum_le N m b
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_filter.mpr ⟨mem_space.mpr ha,by dsimp; omega⟩,
      mem_filter.mpr ⟨mem_space.mpr hb,by dsimp; omega⟩⟩,rfl⟩
  exact (card_le_card h).trans (card_image_le.trans_eq (card_product _ _))

end Perfect
end
end MarbleWalk
