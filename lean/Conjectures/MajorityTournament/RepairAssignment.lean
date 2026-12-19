module

public import Conjectures.MajorityTournament.RepairCounts

/-!
# Valid assignments and possible obstructions

The staying test is exact. The moving test uses the degree together with
the two exterior counts at the old and proposed colours. A row may also
use a known upper bound on the full old count of the proposed colour.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament.Repair
open Finset
open scoped Classical

variable {α : Type*} {V : Finset α} {G : α → α → Prop} {c g : α → Color}
  {f : ℕ → α} {z : ℕ} {b : Board} {a : ℕ} {d : Option Color}

theorem Sound.row_ok (hb : Sound V G c f z b) (ht : Tournament V G)
    (ha : Applies b f c a g) {x : Row} (hx : x ∈ b.cells)
    (h : (rowMask b a x).testBit z = true) : ValidAt V G g (vertex f x) := by
  have hscore := hb.tier x hx
  unfold slack at hscore
  rw [hb.old x hx] at hscore
  have he := hb.exact_count ha (vertex f x) (paint a x)
  unfold ValidAt
  rw [ha.row x hx]
  unfold rowMask at h
  simp only [beq_iff_eq] at h
  split at h
  · rename_i hs
    split at h
    · simp at h
    rename_i htier
    have hk := hb.fit_ok ht hx h
    rw [← hs] at hscore
    omega
  rename_i hne
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h|h
  · have hk := hb.fit_ok ht hx h
    have hi := hb.alternative ha (vertex f x) (Ne.symm hne)
    omega
  split at h
  · rename_i hs
    have hk := hb.fit_ok ht hx h
    have hi := hb.sure x hx _ hs
    omega
  split at h
  · rename_i hs
    have hk := hb.fit_ok ht hx h
    have hi := hb.near x hx hs _ hne
    omega
  simp at h

theorem within_bound (h : within b a d = true) (j : Color) :
    tally b.cells (enters a j) ≤ capacity d j := by
  have hcol : ∀ i : Color, i ∈ ([0,1,2] : List Color) := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h j (hcol j))

/-- A successful proposal or reply changes at most four original colours. -/
def WithinFour (V : Finset α) (G : α → α → Prop) (c : α → Color) : Prop :=
  ∃ g : α → Color, Valid V G g ∧ (V.filter fun x => g x ≠ c x).card ≤ 4

private theorem capacity_bound (d : Option Color) :
    capacity d 0 + capacity d 1 + capacity d 2 ≤ 4 := by
  cases d with
  | none => decide
  | some j => revert j; decide

/-- Every changed vertex enters exactly one colour. The three entrant
lists have a combined capacity of at most four, including a double. -/
theorem Sound.changes (hb : Sound V G c f z b) (ha : Applies b f c a g)
    (hw : within b a d = true) : (V.filter fun x => g x ≠ c x).card ≤ 4 := by
  let arrivals (j : Color) := ((b.cells.filter (enters a j)).map (vertex f)).toFinset
  have bound (j) : (arrivals j).card ≤ capacity d j := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map]
    exact within_bound hw j
  have cover : (V.filter fun x => g x ≠ c x) ⊆ arrivals 0 ∪ arrivals 1 ∪ arrivals 2 := by
    intro v hv
    have hn := (mem_filter.mp hv).2
    have hs : v ∈ shown b f := by
      by_contra he
      exact hn (ha.away v he)
    obtain ⟨x,hx,rfl⟩ := mem_shown.mp hs
    rw [ha.row x hx,hb.old x hx] at hn
    have he : vertex f x ∈ arrivals (paint a x) :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,List.mem_filter.mpr
        ⟨hx,by simp [enters,Ne.symm hn]⟩,rfl⟩)
    have cases : ∀ i : Color, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rw [mem_union,mem_union]
    rcases cases (paint a x) with h|h|h
    · exact .inl (.inl (h ▸ he))
    · exact .inl (.inr (h ▸ he))
    exact .inr (h ▸ he)
  refine (card_le_card cover).trans ((card_union_le _ _).trans ?_)
  exact (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (bound 0) (bound 1)))
    (bound 2)).trans (capacity_bound d)

structure Blocker (V : Finset α) (G : α → α → Prop) (c : α → Color)
    (f : ℕ → α) (b : Board) (a : ℕ) (j : Color) (w : α) : Prop where
  mem : w ∈ V
  out : w ∉ shown b f
  old : c w = j
  one : slack V G c w = 1
  win : ∀ y ∈ b.cells, enters a j y = true → G w (vertex f y)
  lose : ∀ y ∈ b.cells, exits a j y = true → ¬ G w (vertex f y)

theorem Sound.assignment_ok (hb : Sound V G c f z b) (ht : Tournament V G)
    (h : (assignment b a d).testBit z = true) :
    WithinFour V G c ∨ ∃ j w, d = some j ∧ Blocker V G c f b a j w := by
  unfold assignment at h
  split at h
  case isFalse => simp at h
  rename_i hw
  obtain ⟨g,ha⟩ := hb.apply_exists a
  by_cases hg : Valid V G g
  · exact .inl ⟨g,hg,hb.changes ha hw⟩
  unfold Valid at hg
  push Not at hg
  obtain ⟨w,hv,hbad⟩ := hg
  have hout : w ∉ shown b f := by
    intro hshown
    obtain ⟨x,hx,rfl⟩ := mem_shown.mp hshown
    exact hbad (hb.row_ok ht ha hx ((bit_allMask hb.top).mp h _ hx))
  unfold ValidAt at hbad
  rw [ha.away w hout] at hbad
  have hslack := hb.outside w hv hout
  unfold slack at hslack
  have he := hb.exact_count ha w (c w)
  obtain ⟨hle,heq⟩ := entrant_bound b.cells (sees G f w) a (c w)
  have hecap := within_bound hw (c w)
  dsimp only [count] at he
  unfold capacity at hecap
  split at hecap
  case isFalse => omega
  rename_i hd
  have hh := heq (by omega)
  refine .inr ⟨c w,w,(beq_iff_eq.mp hd).symm,hv,hout,rfl,?_,?_,?_⟩
  · unfold slack
    omega
  · exact fun y hy e => of_decide_eq_true ((hh y hy).1 e)
  exact fun y hy e => of_decide_eq_false ((hh y hy).2 e)

theorem Sound.single_ok (hb : Sound V G c f z b) (ht : Tournament V G)
    (h : (assignment b a none).testBit z = true) : WithinFour V G c := by
  rcases hb.assignment_ok ht h with ok|⟨_,_,he,_⟩
  · exact ok
  cases he

end MajorityTournament.Repair
