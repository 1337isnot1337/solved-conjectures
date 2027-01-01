import HookPathGaps

/-!
# Rows longer than the largest gap

Counting distinct hook lengths in a last interval of columns avoids
needing an explicit list of all the skipped lengths.
-/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells

variable {a t : Shape} {G : Finset ℕ} {p L i u : ℕ}

theorem bounded_gaps (sem : Closed G) (bound : ∀ j ∈ G, j ≤ p) :
    G ⊆ Icc 1 p := by
  intro j h
  exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (by rintro rfl; exact sem.zero h),bound _ h⟩

theorem suffix_density (shape : t.Pairwise (· ≥ ·)) (sem : Closed G)
    (mem : p ∈ G) (h : t.sum ≤ p) : t.sum ≤ 2*tally G t := by
  have s : Icc 1 t.sum ∩ G ⊆ before G t.sum := by
    intro x hx
    have b := mem_inter.mp hx
    exact mem_filter.mpr ⟨b.2,(mem_Icc.mp b.1).2⟩
  have l := (card_le_card s).trans (lower shape sem)
  have count := card_sdiff_add_card_inter (Icc 1 t.sum) G
  have small := gap_density sem mem h
  rw [Nat.card_Icc] at count
  omega

theorem many_gaps (sem : Closed G) (mem : p ∈ G) : p ≤ 2*G.card := by
  have count := card_sdiff_add_card_inter (Icc 1 p) G
  have small := gap_density sem mem le_rfl
  have l : (Icc 1 p ∩ G).card ≤ G.card := card_le_card inter_subset_right
  rw [Nat.card_Icc] at count
  omega

/-- Given at most i+u rows reaching past column L-p+i+u, the last
p-i-u columns contain at least |G|-i-u gap hooks. -/
theorem top_count (sem : Closed G) (bound : ∀ j ∈ G, j ≤ p)
    (wide : p ≤ L) (cap : height t (L-p+i+u) ≤ i+u) :
    G.card ≤ (first G L t).card + i+u := by
  let S := Ico (L-p+i+u) L
  let R := S \ first G L t
  have h : R.card ≤ (Icc 1 p \ G).card := by
    apply card_le_card_of_injOn (topLength L t)
    · intro j hj
      obtain ⟨high,no⟩ := mem_sdiff.mp hj
      obtain ⟨lo,hi⟩ := mem_Ico.mp high
      have v := heights_down t lo
      exact mem_sdiff.mpr ⟨mem_Icc.mpr (by unfold topLength; omega),
        fun b => no (mem_filter.mpr ⟨mem_range.mpr hi,b⟩)⟩
    intro b hb c hc e
    have a := (mem_Ico.mp (mem_sdiff.mp hb).1).2
    have z := (mem_Ico.mp (mem_sdiff.mp hc).1).2
    rcases lt_trichotomy b c with lt|eq|gt
    · exact ((top_decreases L t lt z.le).ne e.symm).elim
    · exact eq
    exact ((top_decreases L t gt a.le).ne e).elim
  have s := card_le_card (inter_subset_right (s₁ := S) (s₂ := first G L t))
  have x := card_sdiff_add_card_inter S (first G L t)
  have y := card_sdiff_add_card_eq_card (bounded_gaps sem bound)
  unfold R S at h
  unfold S at x s
  rw [Nat.card_Ico] at x
  rw [Nat.card_Icc] at y
  omega

theorem height_prefix (a t : Shape) (b : ℕ) :
    height (a ++ t) b ≤ a.length + height t b := by
  induction a with
  | nil => simp
  | cons x a ih =>
    rw [List.cons_append,rise,List.length_cons]
    split <;> omega

theorem row_count (sem : Closed G) (bound : ∀ j ∈ G, j ≤ p)
    (wide : p ≤ L) (cap : height t (L-p+a.length+u) ≤ u) :
    G.card ≤ (first G L (a ++ t)).card + a.length+u :=
  top_count sem bound wide ((height_prefix _ _ _).trans (Nat.add_le_add_left cap _))

theorem row_column (a t : Shape) (sem : Closed G) (bound : ∀ j ∈ G, j ≤ p)
    (wide : p ≤ L) :
    G.card ≤ (first G L (a ++ t)).card + a.length+height t a.length :=
  row_count sem bound wide (heights_down t (by omega))

end HookAudit.Gaps
