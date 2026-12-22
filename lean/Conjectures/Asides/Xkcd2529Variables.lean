import Conjectures.Asides.Xkcd2529Offsets
import Conjectures.Asides.Xkcd2529Coords

/-! # The finite variable sets in the transfer matrix -/

namespace MarbleWalk.Polynomial
open Finset

/-- The diamond of possible vertices in an n-step walk. -/
def vertices (n : ℕ) : Finset Point :=
  let I := Icc (-(n:ℤ)) (n:ℤ)
  (I ×ˢ I).filter fun p => taxicab p ≤ n

@[simp] theorem mem_vertices {n : ℕ} {p : Point} : p ∈ vertices n ↔ taxicab p ≤ n := by
  simp only [vertices,mem_filter,mem_product,mem_Icc]
  unfold taxicab
  omega

/-- Represent a line by its intersection with the diamond. Taking a finset
image gives a single variable even when several pairs specify the same line. -/
def axes (n : ℕ) : Finset (Finset Point) :=
  let V := vertices n
  ((V ×ˢ V).filter fun r => r.1 ≠ r.2).image fun r => hits V r.1 r.2

theorem mem_axes {n : ℕ} {p q : Point} (hp : p ∈ vertices n) (hq : q ∈ vertices n)
    (e : p ≠ q) : hits (vertices n) p q ∈ axes n :=
  mem_image.mpr ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,e⟩,rfl⟩

theorem covered {n : ℕ} (hn : 0 < n) {p : Point} (hp : p ∈ vertices n) :
    ∃ l ∈ axes n, p ∈ l := by
  have e : ∃ q ∈ vertices n, p ≠ q := by
    by_cases h : p = origin
    · refine ⟨(1,0),mem_vertices.mpr (show 1 ≤ n from hn),?_⟩
      subst p
      decide
    · exact ⟨origin,mem_vertices.mpr (Nat.zero_le _),h⟩
  obtain ⟨q,hq,ne⟩ := e
  exact ⟨_,mem_axes hp hq ne,mem_filter.mpr ⟨hp,by simp [aligned,ne]⟩⟩

theorem exponent_le {n : ℕ} (s : Finset Point) {l : Finset Point} (hl : l ∈ axes n) :
    (l ∩ s).card ≤ score s := by
  obtain ⟨⟨p,q⟩,_,rfl⟩ := mem_image.mp hl
  obtain ⟨L,H⟩ := exists_line p q
  apply le_trans _ (L.trace_le_score s)
  apply card_le_card
  intro r hr
  obtain ⟨hr,h⟩ := mem_inter.mp hr
  exact Line.mem_trace.mpr ⟨h,H r (mem_filter.mp hr).2⟩

theorem cap_iff {n m : ℕ} (hn : 0 < n) {s : Finset Point} (hs : s ⊆ vertices n) :
    (∀ l ∈ axes n, (l ∩ s).card ≤ m) ↔ score s ≤ m := by
  refine ⟨fun h => ?_,fun h _ hl => (exponent_le s hl).trans h⟩
  obtain ⟨L,e⟩ := (score_spec s).2
  rw [← e]
  by_cases ha : 1 < (L.trace s).card
  · obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp ha
    obtain ⟨hp,hpl⟩ := Line.mem_trace.mp hp
    obtain ⟨hq,hql⟩ := Line.mem_trace.mp hq
    apply le_trans _ (h _ (mem_axes (hs hp) (hs hq) hne))
    apply card_le_card
    intro r hr
    obtain ⟨hr,hrl⟩ := Line.mem_trace.mp hr
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hs hr,Line.aligned_of_on hne hpl hql hrl⟩,hr⟩
  · by_cases hL : (L.trace s).Nonempty
    · obtain ⟨p,hp⟩ := hL
      have hps := (Line.mem_trace.mp hp).1
      obtain ⟨l,hl,hpl⟩ := covered hn (hs hps)
      have h₁ := card_pos.mpr (show (l ∩ s).Nonempty from ⟨p,mem_inter.mpr ⟨hpl,hps⟩⟩)
      have := h l hl
      omega
    · simp [not_nonempty_iff_eq_empty.mp hL]

theorem marks_in {N k n : ℕ} {w : Path} (hN : 0 < N) (hw : SAW (N*k) w)
    (hk : N*k ≤ n) : beads N k w ⊆ vertices n :=
  fun p hp => mem_vertices.mpr ((hw.diamond p (beads_subset hN hw hp)).trans hk)

end MarbleWalk.Polynomial
