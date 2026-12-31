import GPSplitLow
import GPSplitLeaf
import GPSplitHigh

/-!
# A bridge between two traceable sides

When a contact can start a spanning path on each side, reverse the
first path and concatenate. Otherwise the low-score reduction applies
on one side. On the opposite side a single contact supplies every
required score. Two or more contacts suffice for score four.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {A B : Finset V} {a b : V}

/-- If all paths spanning A start at noncontacts, a single contact in B suffices
for every score starting at four. For score four the contact count is unrestricted. -/
theorem split_hard (cut : SplitCut U A B a b) (path : HasPath U A)
    (other : HasPath U B) (hard : ∀ r, PathOrder U A r → ∀ x ∈ A, r x = 0 → ¬ U x b)
    (t : ℕ) (lo : 4 ≤ t) (hi : t ≤ cap U univ) (right : (∀ y ∈ B, U y a → y = b) ∨ t = 4) :
    ∃ D, Orients U D ∧ score D = t := by
  by_cases high : cap U B + 2 ≤ t
  · exact split_high cut path t high hi
  have witness : ∃ E, Orients U E ∧ max (scoreOn E B) (sinkScore U E B a + 1) = t - 1 := by
    by_cases leaf : ∀ y ∈ B, U y a → y = b
    · exact split_leaf cut other leaf (t-1) (by omega) (by omega)
    obtain ⟨E,e,two,pair⟩ := split_four_pair cut other leaf
    have := right.resolve_left leaf
    exact ⟨E,e,by omega⟩
  obtain ⟨E,e,total⟩ := witness
  by_contra missing
  have miss : Bip.Missing U t := fun D o eq => missing ⟨D,o,eq⟩
  obtain ⟨low,top⟩ := split_reduce cut path other hard t lo (by omega) miss e
  have := sinkScore_le U E (disjoint_left.mp cut.dis cut.ha)
  omega

private theorem split_cases (cut : SplitCut U A B a b) (path : HasPath U A)
    (other : HasPath U B) (t : ℕ) (lo : 4 ≤ t) (hi : t ≤ cap U univ)
    (left : (∀ x ∈ A, U x b → x = a) ∨ t = 4) (right : (∀ y ∈ B, U y a → y = b) ∨ t = 4) :
    ∃ D, Orients U D ∧ score D = t := by
  by_cases ha : ∀ r, PathOrder U A r → ∀ x ∈ A, r x = 0 → ¬ U x b
  · exact split_hard cut path other ha t lo hi right
  by_cases hb : ∀ s, PathOrder U B s → ∀ y ∈ B, s y = 0 → ¬ U y a
  · exact split_hard cut.swap other path hb t lo hi left
  push Not at ha hb
  obtain ⟨r,ord,x,hx,rx,xb⟩ := ha
  obtain ⟨s,ord',y,hy,sy,ya⟩ := hb
  have link (u) (hu : u ∈ A) (last : A.card - 1 - r u + 1 = A.card)
      (v) (hv : v ∈ B) (first : s v = 0) : U u v := by
    have := ord.lt u hu
    rw [ord.inj u hu x hx (by omega),ord'.inj v hv y hy (first.trans sy.symm)]
    exact (cut.cross x hx y hy).mpr ⟨xb,ya⟩
  obtain ⟨f,p,_⟩ := concatenate (turn_segment cut.sym ord) ord' cut.dis link
  rw [cut.cover] at p
  have size := capacity_le_card U (univ : Finset V)
  rw [card_univ] at size
  exact (traceable_spectrum U cut.sym cut.loopless ⟨f,p⟩ (by omega) t).mpr ⟨by omega,hi⟩

/-- A single crossing edge suffices for all scores from four to the capacity. -/
theorem split_bridge (cut : SplitCut U A B a b) (path : HasPath U A) (other : HasPath U B)
    (left : ∀ x ∈ A, U x b → x = a) (right : ∀ y ∈ B, U y a → y = b) (t : ℕ)
    (lo : 4 ≤ t) (hi : t ≤ cap U univ) : ∃ D, Orients U D ∧ score D = t :=
  split_cases cut path other t lo hi (.inl left) (.inl right)

/-- Score four is available for any nonempty split between two traceable sides
when the capacity is at least four. -/
theorem split_four (cut : SplitCut U A B a b) (path : HasPath U A) (other : HasPath U B)
    (hi : 4 ≤ cap U univ) : ∃ D, Orients U D ∧ score D = 4 :=
  split_cases cut path other 4 le_rfl hi (.inr rfl) (.inr rfl)

end GPInterval.Rank.Pair.Top

/-!
## A split of two traceable graphs

A directed split in a score-two orientation forces a spanning path
through the cut. In particular this applies to a single crossing edge,
regardless of its direction. This accounts for the lower endpoint in
the interval theorem for a bridge.
-/

namespace GPInterval.Rank
open Finset Pair.Top

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V} {A B : Finset V} {a b : V}

omit [Fintype V] in
private theorem sink_single (U D : Arcs V) (ha : a ∈ A) (b : V) :
    1 ≤ sinkScore U D A b := by
  have g : General (sideWithSink U D A b) (insert b {a}) := by
    intro x hx y hy z hz xy yz xz _
    simp only [mem_insert,mem_singleton] at hx hy hz
    grind
  simpa using sinkScore_bound U D A b {a} (singleton_subset_iff.mpr ha) g

/-- A score-two orientation with all split edges pointing the same way
forces both sides to have a spanning path ending at a contact. -/
theorem directed_split_two_path (cut : SplitCut U A B a b) (o : Orients U D)
    (into : ∀ x ∈ A, ∀ y ∈ B, U x y → D x y) (two : score D ≤ 2) :
    HasPath U univ := by
  have total := split_score cut o into
  have := sink_single U D cut.ha b
  have := sink_single U (Bip.rev D) cut.hb a
  obtain ⟨r,left,x,hx,rx,xb⟩ := split_start cut o (by omega) (by omega)
  obtain ⟨s,right,y,hy,sy,ya⟩ :=
    split_start cut.swap (Bip.orients_rev cut.sym o) (by omega) (by omega)
  have link (u) (hu : u ∈ A) (last : A.card - 1 - r u + 1 = A.card)
      (v) (hv : v ∈ B) (first : s v = 0) : U u v := by
    have := left.lt u hu
    rw [left.inj u hu x hx (by omega),right.inj v hv y hy (first.trans sy.symm)]
    exact (cut.cross x hx y hy).mpr ⟨xb,ya⟩
  obtain ⟨f,p,_⟩ := Pair.concatenate (Pair.turn_segment cut.sym left) right cut.dis link
  rw [cut.cover] at p
  exact ⟨f,p⟩

private theorem split_single (sym : ∀ x y, U x y ↔ U y x)
    (loopless : ∀ x, ¬ U x x) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (ha : a ∈ A) (hb : b ∈ B) (ab : U a b)
    (only : ∀ x ∈ A, ∀ y ∈ B, U x y → x = a ∧ y = b) :
    SplitCut U A B a b := by
  refine ⟨sym,loopless,cover,dis,ha,hb,ab,?_⟩
  intro x hx y hy
  constructor
  · intro xy
    obtain ⟨rfl,rfl⟩ := only x hx y hy xy
    exact ⟨ab,(sym _ _).mp ab⟩
  rintro ⟨xb,ya⟩
  rwa [(only x hx b hb xb).1,(only a ha y hy ((sym _ _).mp ya)).2]

/-- Any graph with a bridge and a score-two orientation has a spanning
path. No path assumption on the two sides is needed here. -/
theorem bridge_two_path (sym : ∀ x y, U x y ↔ U y x)
    (loopless : ∀ x, ¬ U x x) (cover : A ∪ B = univ) (dis : Disjoint A B)
    (ha : a ∈ A) (hb : b ∈ B) (ab : U a b)
    (only : ∀ x ∈ A, ∀ y ∈ B, U x y → x = a ∧ y = b)
    (o : Orients U D) (two : score D ≤ 2) : HasPath U univ := by
  have cut := split_single sym loopless cover dis ha hb ab only
  rcases (o a b).2.2 ab with arc | arc
  · apply directed_split_two_path cut o _ two
    intro x hx y hy edge
    obtain ⟨rfl,rfl⟩ := only x hx y hy edge
    exact arc
  apply directed_split_two_path cut.swap o _ two
  intro y hy x hx edge
  obtain ⟨rfl,rfl⟩ := only x hx y hy ((sym _ _).mp edge)
  exact arc

/-- All scores from four to the capacity occur if a bridge separates
two traceable parts, even when no spanning path uses that bridge. -/
theorem bridge_parts_band (U : Arcs V) (sym : ∀ x y, U x y ↔ U y x)
    (loopless : ∀ x, ¬ U x x) (A B : Finset V) (cover : A ∪ B = univ)
    (dis : Disjoint A B) (a b : V) (ha : a ∈ A) (hb : b ∈ B) (ab : U a b)
    (only : ∀ x ∈ A, ∀ y ∈ B, U x y → x = a ∧ y = b)
    (path : HasPath U A) (other : HasPath U B)
    (t : ℕ) (lo : 4 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t :=
  split_bridge (split_single sym loopless cover dis ha hb ab only) path other
    (fun x hx xb => (only x hx b hb xb).1)
    (fun y hy ya => (only a ha y hy ((sym _ _).mp ya)).2) t lo hi

/-- The orientation scores form an interval if deleting a bridge leaves
two graphs with spanning paths. -/
theorem bridge_parts_interval (U : Arcs V) (sym : ∀ x y, U x y ↔ U y x)
    (loopless : ∀ x, ¬ U x x) (A B : Finset V) (cover : A ∪ B = univ)
    (dis : Disjoint A B) (a b : V) (ha : a ∈ A) (hb : b ∈ B) (ab : U a b)
    (only : ∀ x ∈ A, ∀ y ∈ B, U x y → x = a ∧ y = b)
    (path : HasPath U A) (other : HasPath U B) : Interval U := by
  intro D E o e t lo hi
  by_cases small : score D ≤ 2
  · have all := bridge_two_path sym loopless cover dis ha hb ab only o small
    exact traceable_interval U sym loopless all D E o e t lo hi
  by_cases eq : score D = t
  · exact ⟨D,o,eq⟩
  obtain ⟨S,g,size⟩ := score_max E
  exact bridge_parts_band U sym loopless A B cover dis a b ha hb ab only path other t
    (by omega) ((hi.trans_eq size.symm).trans (cap_upper U E e univ S (subset_univ _) g))

end GPInterval.Rank
