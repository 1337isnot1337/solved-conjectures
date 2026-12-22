import Conjectures.Asides.Xkcd2529Join
import Conjectures.Asides.Xkcd2529Transfer

/-! # Bijection for the illustrated parameters

Cut at time eight, read both halves away from the cut, then cut each
half in two. The only extra tests are intersections between pieces.
-/

namespace MarbleWalk.Example

abbrev Pair := Path × Path
abbrev Quad := Pair × Pair

def blocks := walks 4
def pairs := blocks ×ˢ blocks
def grid := pairs ×ˢ pairs

theorem blocks_length : blocks.length = 100 := by decide +kernel

theorem pairs_length : pairs.length = 10000 := by
  rw [pairs, List.length_product, blocks_length]

theorem grid_nodup : grid.Nodup := by
  have h : pairs.Nodup := (walks_nodup 4).product (walks_nodup 4)
  exact h.product h

theorem mem_pairs {a b : Path} : (a,b) ∈ pairs ↔ SAW 4 a ∧ SAW 4 b := by
  exact List.mem_product.trans (and_congr mem_walks mem_walks)

def leg (l : Pair) := join l.1 l.2

def inside (l : Pair) : Prop := ∀ p ∈ shift (tip l.1) l.2.dropLast, p ∉ l.1

def apart (l r : Pair) : Prop := ∀ p ∈ (leg l).dropLast, p ∉ (leg r).dropLast

def fits (q : Quad) : Prop := inside q.1 ∧ inside q.2 ∧ apart q.1 q.2

def assemble (q : Quad) := join (turn (leg q.1)) (leg q.2)

theorem leg_ok {l : Pair} (hl : l ∈ pairs) : SAW 8 (leg l) ↔ inside l :=
  join_saw_iff (mem_pairs.mp hl).1 (mem_pairs.mp hl).2

theorem assemble_ok {l r : Pair} (hl : SAW 8 (leg l)) (hr : SAW 8 (leg r)) :
    SAW 16 (assemble (l,r)) ↔ apart l r := by
  change SAW (8+8) (join (turn (leg l)) (leg r)) ↔ _
  rw [join_saw_iff hl.turn_saw hr, hl.turn_tip]
  have h (p : Point) : -tip (leg l) + p ∈ turn (leg l) ↔ p ∈ leg l := by
    simp [turn, shift_mem]
  constructor
  · intro e p hp hpr
    have hp' : p ∈ leg l := by
      rw [← hl.recover]
      exact List.mem_append_left _ hp
    exact e _ (shift_mem.mpr ⟨p, hpr, rfl⟩) ((h p).mpr hp')
  · intro e x hx hxl
    obtain ⟨p, hp, rfl⟩ := shift_mem.mp hx
    have hp' := (h p).mp hxl
    rw [← hl.recover, List.mem_append, List.mem_singleton] at hp'
    rcases hp' with h' | rfl
    · exact e p h' hp
    · exact hr.no_origin hp

theorem leg_unique {l r : Pair} (hl : l ∈ pairs) (hr : r ∈ pairs)
    (e : leg l = leg r) : l = r :=
  Prod.ext_iff.mpr (join_injective (mem_pairs.mp hl).2 (mem_pairs.mp hr).2 e)

theorem legs {w : Path} (hw : SAW 8 w) : ∃ l ∈ pairs, inside l ∧ leg l = w := by
  obtain ⟨a,b,ha,hb,rfl⟩ := cut (n := 4) (m := 4) hw
  have h := mem_pairs.mpr ⟨ha,hb⟩
  exact ⟨(a,b), h, (leg_ok h).mp hw, rfl⟩

noncomputable def admissible : Finset Quad := by
  classical
  exact grid.toFinset.filter fits

theorem mem_admissible {q : Quad} :
    q ∈ admissible ↔ q.1 ∈ pairs ∧ q.2 ∈ pairs ∧ fits q := by
  classical
  rw [admissible, Finset.mem_filter, List.mem_toFinset]
  exact (and_congr_left' List.mem_product).trans and_assoc

theorem assemble_saw {q : Quad} (hq : q ∈ admissible) : SAW 16 (assemble q) := by
  obtain ⟨hl,hr,il,ir,e⟩ := mem_admissible.mp hq
  exact (assemble_ok ((leg_ok hl).mpr il) ((leg_ok hr).mpr ir)).mpr e

theorem assemble_injective {q q' : Quad} (hq : q ∈ admissible) (hq' : q' ∈ admissible)
    (e : assemble q = assemble q') : q = q' := by
  obtain ⟨hl,hr,il,ir,_⟩ := mem_admissible.mp hq
  obtain ⟨hl',hr',il',ir',_⟩ := mem_admissible.mp hq'
  obtain ⟨h₁,h₂⟩ := join_injective ((leg_ok hr).mpr ir) ((leg_ok hr').mpr ir') e
  refine Prod.ext (leg_unique hl hl' ?_) (leg_unique hr hr' h₂)
  rw [← ((leg_ok hl).mpr il).turn_turn, h₁, ((leg_ok hl').mpr il').turn_turn]

theorem assemble_surjective {w : Path} (hw : SAW 16 w) :
    ∃ q ∈ admissible, assemble q = w := by
  obtain ⟨a,b,ha,hb,rfl⟩ := cut (n := 8) (m := 8) hw
  obtain ⟨l,hl,il,el⟩ := legs ha.turn_saw
  obtain ⟨r,hr,ir,er⟩ := legs hb
  have e : assemble (l,r) = join a b := by simp [assemble, el, er, ha.turn_turn]
  refine ⟨(l,r), mem_admissible.mpr ⟨hl,hr,il,ir,?_⟩, e⟩
  rw [← assemble_ok ((leg_ok hl).mpr il) ((leg_ok hr).mpr ir), e]
  exact hw

theorem sum_assemble (f : Path → ℕ) :
    ∑ q ∈ admissible, f (assemble q) = ∑ w ∈ space 16, f w :=
  Finset.sum_bij (fun q _ => assemble q) (fun _ h => mem_space.mpr (assemble_saw h))
    (fun _ h _ h' e => assemble_injective h h' e)
    (fun _ h => by obtain ⟨q,hq,e⟩ := assemble_surjective (mem_space.mp h); exact ⟨q,hq,e⟩) (fun _ _ => rfl)

private theorem card_of_sum_one {α β : Type} {s : Finset α} {t : Finset β}
    (e : ∑ _ ∈ s, (1 : ℕ) = ∑ _ ∈ t, 1) : s.card = t.card := by simpa using e

theorem card_eq : admissible.card = (space 16).card :=
  card_of_sum_one (sum_assemble fun _ => 1)

theorem space_bound : (space 16).card ≤ 100000000 := by
  rw [← card_eq]
  classical
  rw [admissible]
  apply le_trans (Finset.card_filter_le _ _)
  rw [List.toFinset_card_of_nodup grid_nodup, grid, List.length_product, pairs_length]

end MarbleWalk.Example
