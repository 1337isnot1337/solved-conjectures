import Conjectures.Asides.Xkcd2529FrequentCuts

/-! # Disjoint zigzags of a bridge -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

abbrev Interval := ℕ × ℕ

/-- The central section runs downhill from a last maximum to a last minimum.
Trivial sections are counted separately as renewal times. -/
structure Zig (w : Path) (p : Interval) : Prop where
  lt : p.1 < p.2
  le : p.2 ≤ len w
  peak : ∀ k ≤ p.1, y w k ≤ y w p.1
  down : ∀ k, p.1 < k → k ≤ p.2 → y w k < y w p.1
  valley : ∀ k, p.1 ≤ k → k ≤ len w → y w p.2 ≤ y w k
  up : ∀ k, p.2 < k → k ≤ len w → y w p.2 < y w k

def zig (w : Path) :=
  (range (len w+1) ×ˢ range (len w+1)).filter (Zig w)
def span (w : Path) (p : Interval) := (y w p.1 - y w p.2).toNat

variable {w : Path} {p q : Interval} {S : Finset Interval}

theorem mem_zig : p ∈ zig w ↔ Zig w p := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => ?_⟩
  have := h.lt
  have := h.le
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,h⟩

theorem Zig.span_eq (h : Zig w p) : (span w p:ℤ) = y w p.1 - y w p.2 := by
  have := h.down _ h.lt le_rfl
  rw [span,Int.toNat_of_nonneg (by omega)]

theorem Zig.sep (h : Zig w p) (g : Zig w q) (ne : p ≠ q) : p.2 < q.1 ∨ q.2 < p.1 := by
  rcases lt_trichotomy p.1 q.1 with hi|hi|hi
  · exact Or.inl (lt_of_not_ge fun e => (h.down _ hi e).not_ge (g.peak _ hi.le))
  · exfalso
    rcases lt_trichotomy p.2 q.2 with hj|hj|hj
    · exact (h.up _ hj g.le).not_ge (g.valley _ (hi ▸ h.lt.le) h.le)
    · exact ne (Prod.ext hi hj)
    · exact (g.up _ hj h.le).not_ge (h.valley _ (hi.symm ▸ g.lt.le) g.le)
  · exact Or.inr (lt_of_not_ge fun e => (g.down _ hi e).not_ge (h.peak _ hi.le))

theorem zig_length (w : Path) : ∑ p ∈ zig w, (p.2 - p.1) ≤ len w := by
  let f := fun p : Interval => Ico p.1 p.2
  have disj : (↑(zig w) : Set Interval).PairwiseDisjoint f := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro k hk hk'
    have h := (mem_zig.mp hp).sep (mem_zig.mp hq) ne
    have := mem_Ico.mp hk
    have := mem_Ico.mp hk'
    omega
  have sub : (zig w).biUnion f ⊆ range (len w) := by
    intro i hi
    obtain ⟨p,hp,hi⟩ := mem_biUnion.mp hi
    exact mem_range.mpr ((mem_Ico.mp hi).2.trans_le (mem_zig.mp hp).le)
  have h := card_le_card sub
  rw [card_biUnion disj,card_range] at h
  simpa only [f,Nat.card_Ico] using h

theorem zig_card (w : Path) : (zig w).card ≤ len w := by
  calc
    _ = ∑ _ ∈ zig w, 1 := by simp
    _ ≤ ∑ p ∈ zig w, (p.2 - p.1) := sum_le_sum fun p hp => by have := (mem_zig.mp hp).lt; omega
    _ ≤ _ := zig_length w

theorem Valid.step_y (hw : Valid w) {i : ℕ} (hi : i < len w) : y w (i+1) ≤ y w i + 1 := by
  let j := len w - (i+1)
  have he : j+1 = len w-i := by unfold j; omega
  have hj : j+1 < w.length := by rw [he]; exact hw.index _
  have e := hw.walk.chain.getElem j hj
  rw [y,y,pos,pos,site_eq (hw.index (i+1)),site_eq (hw.index i)]
  have e' : Adj w[len w-(i+1)] w[len w-i] := by simpa only [he] using e
  unfold Adj at e'
  omega

end
end MarbleWalk.Bridges
