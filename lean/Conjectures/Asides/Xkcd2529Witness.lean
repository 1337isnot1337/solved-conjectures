import Conjectures.Asides.Xkcd2529Blocks

/-! # Choosing a pair that determines a line -/

namespace MarbleWalk.Blocks
open Finset
open scoped Classical
noncomputable section

def badSet (N k h : ℕ) (D α : ℝ) (w : Path) :=
  (range (k-1)).filter fun j => ¬Good N h D α (start N j) w

def hitSet (N k h : ℕ) (D α : ℝ) (a b : ℕ) (w : Path) :=
  (free k a b).filter fun j => hit N h D α a b j w

theorem beads_eq {N k : ℕ} {w : Path} (hw : SAW (N*k) w) :
    beads N k w = (range k).image fun i => mark N i w := by
  ext p
  rw [beads,List.mem_toFinset,List.mem_iff_getElem,mem_image]
  have eq (i : ℕ) (hi : i < k) :
      (marks N k w)[i]'(by simpa) = mark N i w := by
    rw [marks_index hi hw.1,mark,site_eq]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [marks_length] at hi
    exact ⟨i,mem_range.mpr hi,(eq i hi).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,by simpa using mem_range.mp hi,eq i (mem_range.mp hi)⟩

private theorem anchors (T : Finset ℕ) (h : 2 ≤ T.card) :
    ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ (0 ∈ T → a = 0) := by
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp h
  by_cases ht : 0 ∈ T
  · by_cases he : u = 0
    · exact ⟨u,hu,v,hv,ne,fun _ => he⟩
    · exact ⟨0,ht,u,hu,Ne.symm he,fun _ => rfl⟩
  · exact ⟨u,hu,v,hv,ne,fun e => (ht e).elim⟩

/-- Choose the endpoint as one anchor if the maximizing line contains it.
Every other mark outside the pair is a centre of one of our disjoint blocks. -/
theorem witness {N k : ℕ} (hN : 0 < N) {w : Path} (hw : SAW (N*k) w)
    (hm : 2 ≤ maximum N k w) (h : ℕ) (D α : ℝ) :
    ∃ a ∈ range k, ∃ b ∈ range k, maximum N k w ≤
      2 + (badSet N k h D α w).card + (hitSet N k h D α a b w).card := by
  obtain ⟨l,hl⟩ := (score_spec (beads N k w)).2
  let T := (range k).filter fun j => l.On (mark N j w)
  have hT : maximum N k w ≤ T.card := by
    have e : l.trace (beads N k w) ⊆ T.image (fun i => mark N i w) := by
      intro p hp
      obtain ⟨hp,hpl⟩ := Line.mem_trace.mp hp
      rw [beads_eq hw] at hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hpl⟩,rfl⟩
    rw [maximum,← hl]
    exact (card_le_card e).trans card_image_le
  obtain ⟨a,ha,b,hb,ne,start0⟩ := anchors T (hm.trans hT)
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  refine ⟨a,ha,b,hb,?_⟩
  have hne : mark N a w ≠ mark N b w := by
    have inside {i} (hi : i ∈ range k) : N*i < w.length := by
      rw [hw.1]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_left N (mem_range.mp hi).le)
    exact fun e => ne (Nat.eq_of_mul_eq_mul_left hN (site_inj hw.2.2 (inside ha) (inside hb) e))
  let U := badSet N k h D α w ∪ hitSet N k h D α a b w
  have cov : T ⊆ insert a (insert b (U.image Nat.succ)) := by
    intro j hj
    rw [mem_insert,mem_insert]
    by_cases ja : j = a
    · exact Or.inl ja
    by_cases jb : j = b
    · exact Or.inr (Or.inl jb)
    cases j with
    | zero => exact (ja (start0 hj).symm).elim
    | succ i =>
      obtain ⟨hi,hi'⟩ := mem_filter.mp hj
      have hitL : (line N a b w).On (mark N (i+1) w) :=
        (exists_line (mark N a w) (mark N b w)).choose_spec _
          (Line.aligned_of_on hne ha' hb' hi')
      have hle : i ∈ range (k-1) := mem_range.mpr (by have := mem_range.mp hi; omega)
      refine Or.inr (Or.inr (mem_image.mpr ⟨i,?_,rfl⟩))
      by_cases good : Good N h D α (start N i) w
      · exact mem_union_right _ (mem_filter.mpr
          ⟨mem_filter.mpr ⟨hle,Ne.symm ja,Ne.symm jb⟩,good,hitL⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hle,good⟩)
  have e := (card_le_card cov).trans (card_insert_le _ _)
  have e' := card_insert_le b (U.image Nat.succ)
  have e'' : (U.image Nat.succ).card ≤
      (badSet N k h D α w).card + (hitSet N k h D α a b w).card :=
    card_image_le.trans (card_union_le _ _)
  omega

end
end MarbleWalk.Blocks
