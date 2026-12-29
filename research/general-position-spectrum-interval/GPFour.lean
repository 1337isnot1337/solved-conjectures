import GPFourAway
import GPSingleOuter

/-!
# All scores from four across a split

A single internal contact gives either a compatible triple or a pair
unable to reach the contact, while the ordinary score is at most three.
With multiple contacts we always get the compatible triple.
The split formula now fills the low scores.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {A B : Finset V} {a b : V}

/-- The single contact case of the orientation lemma. -/
theorem single_good (cut : SplitCut U A B a b) (path : HasPath U A)
    (only : ∀ v ∈ A, U v b → v = a) (size : 4 ≤ A.card)
    (hard : ∀ r, PathOrder U A r → ∀ v ∈ A, r v = 0 → ¬ U v b) : SingleGood U A b := by
  by_contra gap
  have h := single_gap cut only size hard gap
  obtain ⟨r,ord⟩ := path
  rcases h.extreme ord with e | e
  · exact h.outer (turn_segment h.sym ord) (by omega)
  exact h.outer ord e

private theorem hard_score (cut : SplitCut U A B a b) (path : HasPath U A) (other : HasPath U B)
    (hard : ∀ r, PathOrder U A r → ∀ x ∈ A, r x = 0 → ¬ U x b)
    (good : 4 ≤ A.card → SingleGood U A b)
    (t : ℕ) (lo : 4 ≤ t) (hi : t ≤ cap U univ) : ∃ D, Orients U D ∧ score D = t := by
  by_cases four : t = 4
  · subst t
    exact split_four cut path other hi
  by_cases high : cap U B + 2 ≤ t
  · exact split_high cut path t high hi
  by_cases enough : cap U A + 2 ≤ t
  · exact split_high cut.swap other t enough hi
  have count := capacity_le_card U A
  have out := disjoint_left.mp cut.dis cut.ha
  have off := disjoint_right.mp cut.dis cut.hb
  obtain ⟨E,e,size⟩ := module_induced cut.sym cut.loopless other (t-2) (by omega) (by omega)
  have re := awayScore_le U E out
  have se := sinkScore_le U E out
  by_cases full : sinkScore U E B a = t - 2
  · obtain ⟨D,d,two,pair⟩ := split_pair cut path hard
    have := awayScore_le U D off
    obtain ⟨F,f,total⟩ := split_glue cut d e
    exact ⟨F,f,by omega⟩
  by_cases small : sinkScore U E B a ≤ t - 4
  · obtain ⟨D,d,bound,two⟩ := four_away cut path hard
    have := sinkScore_le U D off
    obtain ⟨F,f,total⟩ := split_glue cut d e
    exact ⟨F,f,by omega⟩
  -- Exactly t - 3 can be selected with the sink on B.
  obtain ⟨D,d,three,pair⟩ := good (by omega)
  have := sinkScore_le U D off
  have := awayScore_le U D off
  by_cases low : awayScore U D A b ≤ 2
  · obtain ⟨F,f,total⟩ := split_glue cut d e
    exact ⟨F,f,by omega⟩
  obtain ⟨G,g,less⟩ := module_induced cut.sym cut.loopless other (t-3) (by omega) (by omega)
  have := sinkScore_le U G out
  have := awayScore_le U G out
  obtain ⟨F,f,total⟩ := split_glue cut d g
  exact ⟨F,f,by omega⟩

/-- Two or more contacts on A suffice whenever none can start a
Hamilton path of A. The contact set on B can have any positive size. -/
theorem four_hard (cut : SplitCut U A B a b) (path : HasPath U A) (other : HasPath U B)
    (hard : ∀ r, PathOrder U A r → ∀ x ∈ A, r x = 0 → ¬ U x b)
    (left : ¬ ∀ x ∈ A, U x b → x = a) (t : ℕ) (lo : 4 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t := by
  refine hard_score cut path other hard ?_ t lo hi
  intro _
  obtain ⟨D,o,two,triple⟩ := four_triple cut path hard left
  exact ⟨D,o,two.le,.inl triple.ge⟩

private theorem any_hard (cut : SplitCut U A B a b) (path : HasPath U A) (other : HasPath U B)
    (hard : ∀ r, PathOrder U A r → ∀ x ∈ A, r x = 0 → ¬ U x b)
    (t : ℕ) (lo : 4 ≤ t) (hi : t ≤ cap U univ) : ∃ D, Orients U D ∧ score D = t := by
  by_cases one : ∀ x ∈ A, U x b → x = a
  · exact hard_score cut path other hard (fun size => single_good cut path one size hard) t lo hi
  exact four_hard cut path other hard one t lo hi

private theorem either_side (cut : SplitCut U A B a b)
    (t : ℕ) (lo : 4 ≤ t) (hi : t ≤ cap U univ)
    (left : (∀ r, PathOrder U A r → ∀ x ∈ A, r x = 0 → ¬ U x b) →
      ∃ D, Orients U D ∧ score D = t)
    (right : (∀ s, PathOrder U B s → ∀ y ∈ B, s y = 0 → ¬ U y a) →
      ∃ D, Orients U D ∧ score D = t) : ∃ D, Orients U D ∧ score D = t := by
  by_cases ha : ∀ r, PathOrder U A r → ∀ x ∈ A, r x = 0 → ¬ U x b
  · exact left ha
  by_cases hb : ∀ s, PathOrder U B s → ∀ y ∈ B, s y = 0 → ¬ U y a
  · exact right hb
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

/-- With at least two contacts on each traceable side, every score
from four to the capacity of the entire graph is attained. -/
theorem split_multiple (cut : SplitCut U A B a b) (path : HasPath U A) (other : HasPath U B)
    (left : ¬ ∀ x ∈ A, U x b → x = a) (right : ¬ ∀ y ∈ B, U y a → y = b)
    (t : ℕ) (lo : 4 ≤ t) (hi : t ≤ cap U univ) : ∃ D, Orients U D ∧ score D = t := by
  exact either_side cut t lo hi (fun ha => four_hard cut path other ha left t lo hi)
    (fun hb => four_hard cut.swap other path hb right t lo hi)

/-- From four onwards every score is attained across a nonempty split
whose sides both have Hamilton paths. -/
theorem split_band (cut : SplitCut U A B a b) (path : HasPath U A) (other : HasPath U B)
    (t : ℕ) (lo : 4 ≤ t) (hi : t ≤ cap U univ) : ∃ D, Orients U D ∧ score D = t :=
  either_side cut t lo hi (fun ha => any_hard cut path other ha t lo hi)
    (fun hb => any_hard cut.swap other path hb t lo hi)

end GPInterval.Rank.Pair.Top

namespace GPInterval.Rank
open Finset Pair.Top

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The crossing edges form a nonempty complete bipartite graph
on the specified contact sets. Each induced part has a Hamilton path. -/
theorem split_parts_band (U : Arcs V) (sym : ∀ x y, U x y ↔ U y x)
    (loopless : ∀ x, ¬ U x x) (A B Z C : Finset V) (cover : A ∪ B = univ)
    (dis : Disjoint A B) (za : Z ⊆ A) (cb : C ⊆ B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ x ∈ Z ∧ y ∈ C)
    (path : HasPath U A) (other : HasPath U B) (left : Z.Nonempty) (right : C.Nonempty)
    (t : ℕ) (lo : 4 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t := by
  obtain ⟨a,ha⟩ := left
  obtain ⟨b,hb⟩ := right
  have edge := (cross a (za ha) b (cb hb)).mpr ⟨ha,hb⟩
  have cut : SplitCut U A B a b := by
    refine ⟨sym,loopless,cover,dis,za ha,cb hb,edge,?_⟩
    intro u hu v hv
    rw [cross u hu v hv,cross u hu b (cb hb),sym v a,cross a (za ha) v hv]
    simp [ha,hb]
  exact split_band cut path other t lo hi

/-- Suppose both parts have Hamilton paths, and the edges between
them form a complete bipartite graph on Z and C with at least two
vertices on either side. Every score from four to the maximum occurs. -/
theorem split_multiple_band (U : Arcs V) (sym : ∀ x y, U x y ↔ U y x)
    (loopless : ∀ x, ¬ U x x) (A B Z C : Finset V) (cover : A ∪ B = univ)
    (dis : Disjoint A B) (za : Z ⊆ A) (cb : C ⊆ B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ x ∈ Z ∧ y ∈ C)
    (path : HasPath U A) (other : HasPath U B) (left : 2 ≤ Z.card) (right : 2 ≤ C.card)
    (t : ℕ) (lo : 4 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t := by
  exact split_parts_band U sym loopless A B Z C cover dis za cb cross path other
    (card_pos.mp (by omega)) (card_pos.mp (by omega)) t lo hi

end GPInterval.Rank
