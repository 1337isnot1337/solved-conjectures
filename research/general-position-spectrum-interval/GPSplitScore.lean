import GPSplitDefs

/-!
# Projecting a general position set across a split

If both selections can reach their respective sinks, the shortest routes
from the two sides can be combined through a crossing edge. Otherwise
there is no directed route between the two selections.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U D : Arcs V} {A B S T : Finset V} {a b x y z : V}

private theorem split_turn_between (bt : Between D x y z) : Between (Bip.rev D) z y x := by
  obtain ⟨m, n, l, r, short⟩ := bt
  exact ⟨n, m, split_turn r, split_turn l, fun k hk w => short k (by omega) (split_turn w)⟩

variable [Fintype V] [DecidableEq V] (cut : SplitCut U A B a b)
    (o : Orients U D) (into : ∀ x ∈ A, ∀ y ∈ B, U x y → D x y)
include cut

private theorem split_apart (hx : x ∈ A) (hy : y ∈ B) : x ≠ y :=
  fun e => disjoint_left.mp cut.dis hx (e.symm ▸ hy)

private theorem sink_member {n : ℕ} (hx : x ∈ insert b S) (xy : x ≠ y)
    (w : Walk (sideWithSink U D A b) n x y) : x ∈ S := by
  cases n with
  | zero => exact (xy w).elim
  | succ n =>
    obtain ⟨_, e, _⟩ := w
    have ha : x ∈ A := e.elim (fun h => h.2.1) (fun h => h.1)
    exact (mem_insert.mp hx).resolve_left (split_apart cut ha cut.hb)

include o into

private theorem split_internal (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) :
    Between D x y z ↔ Between (restricted D A) x y z := by
  simp only [Between, split_inside cut o into hx hy, split_inside cut o into hy hz,
    split_inside cut o into hx hz]

private theorem split_sink_internal (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) :
    Between D x y z ↔ Between (sideWithSink U D A b) x y z := by
  rw [split_internal cut o into hx hy hz]
  simp only [Between, split_sink_inside cut D hx hy, split_sink_inside cut D hy hz,
    split_sink_inside cut D hx hz]

/-- For a mixed triple with middle vertex in A, a shortest route to b
can be continued towards z using a shortest reversed route from z to a. -/
private theorem split_mixed (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ B) :
    Between D x y z ↔ Between (sideWithSink U D A b) x y b ∧
      ∃ j, Walk (sideWithSink U (Bip.rev D) B a) j z a := by
  classical
  have same (m : ℕ) : Walk D m x y ↔ Walk (sideWithSink U D A b) m x y :=
    (split_inside cut o into hx hy).trans (split_sink_inside cut D hx hy).symm
  constructor
  · rintro ⟨m, n, l, r, short⟩
    obtain ⟨i, j, p, q, eq⟩ := split_walk cut o into hy hz r
    refine ⟨⟨m, i, (same m).mp l, p, ?_⟩, j, q⟩
    intro k hk w
    have pos : k ≠ 0 := by rintro rfl; exact split_apart cut hx cut.hb w
    exact short _ (by omega : k + j - 1 < m + n) (split_lift cut into hx hz w q)
  rintro ⟨⟨m, i, l, p, short⟩, reachable⟩
  let j := Nat.find reachable
  have q : Walk (sideWithSink U (Bip.rev D) B a) j z a := Nat.find_spec reachable
  refine ⟨m, i + j - 1, (same m).mpr l, split_lift cut into hy hz p q, ?_⟩
  intro k hk w
  obtain ⟨u, v, s, t, eq⟩ := split_walk cut o into hx hz w
  have least : j ≤ v := Nat.find_min' reachable t
  have pos : i ≠ 0 := by rintro rfl; exact split_apart cut hy cut.hb p
  exact short u (by omega) s

/-- A general position set restricts to A. If one selected vertex
on the other side reaches its sink, b can also be selected on this side. -/
private theorem split_project_left (sa : S ⊆ A) (tb : T ⊆ B) (g : General D (S ∪ T)) :
    General (restricted D A) S ∧
      (Away U (Bip.rev D) B a T ∨ General (sideWithSink U D A b) (insert b S)) := by
  have part {x y : V} (sx : x ∈ S) (sy : y ∈ S) :=
    g x (mem_union_left T sx) y (mem_union_left T sy)
  constructor
  · exact fun x sx y sy z sz xy yz xz bt => part sx sy z (mem_union_left T sz) xy yz xz
      ((split_internal cut o into (sa sx) (sa sy) (sa sz)).mpr bt)
  refine or_iff_not_imp_left.mpr fun no => ?_
  unfold Away at no
  push Not at no
  obtain ⟨z, tz, j, q⟩ := no
  rintro x hx y hy v hv xy yv xv ⟨m, n, l, r, short⟩
  have sx := sink_member cut hx xy l
  have sy := sink_member cut hy yv r
  rcases mem_insert.mp hv with rfl | sv
  · apply part sx sy z (mem_union_right S tz) xy
      (split_apart cut (sa sy) (tb tz)) (split_apart cut (sa sx) (tb tz))
    exact (split_mixed cut o into (sa sx) (sa sy) (tb tz)).mpr ⟨⟨m, n, l, r, short⟩, j, q⟩
  exact part sx sy v (mem_union_left T sv) xy yv xv
    ((split_sink_internal cut o into (sa sx) (sa sy) (sa sv)).mpr ⟨m, n, l, r, short⟩)

/-- Exclude every forbidden triple whose middle vertex is in S. -/
private theorem split_no_middle (sa : S ⊆ A) (tb : T ⊆ B)
    (ok : (General (restricted D A) S ∧
      (Away U D A b S ∨ Away U (Bip.rev D) B a T)) ∨
      General (sideWithSink U D A b) (insert b S))
    (hx : x ∈ S ∪ T) (sy : y ∈ S) (hz : z ∈ S ∪ T)
    (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) : ¬ Between D x y z := by
  intro bt
  have sx : x ∈ S := by
    refine (mem_union.mp hx).resolve_right fun tx => ?_
    obtain ⟨_, _, l, _, _⟩ := bt
    exact split_block cut o into (tb tx) (sa sy) l
  rcases mem_union.mp hz with sz | tz
  · rcases ok with ⟨g, _⟩ | g
    · exact g x sx y sy z sz xy yz xz ((split_internal cut o into (sa sx) (sa sy) (sa sz)).mp bt)
    exact g x (mem_insert_of_mem sx) y (mem_insert_of_mem sy) z (mem_insert_of_mem sz)
      xy yz xz ((split_sink_internal cut o into (sa sx) (sa sy) (sa sz)).mp bt)
  obtain ⟨via, j, q⟩ := (split_mixed cut o into (sa sx) (sa sy) (tb tz)).mp bt
  rcases ok with ⟨_, no | no⟩ | g
  · obtain ⟨_, n, _, r, _⟩ := via
    exact no y sy n r
  · exact no z tz j q
  exact g x (mem_insert_of_mem sx) y (mem_insert_of_mem sy) b (mem_insert_self _ _)
    xy (split_apart cut (sa sy) cut.hb) (split_apart cut (sa sx) cut.hb) via

/-- Selections across the split are in general position if and only if
they are separately in general position and at least one side cannot
reach its sink, or both can include their respective sinks. -/
theorem split_projection (sa : S ⊆ A) (tb : T ⊆ B) :
    General D (S ∪ T) ↔
      (General (restricted D A) S ∧ General (restricted (Bip.rev D) B) T ∧
        (Away U D A b S ∨ Away U (Bip.rev D) B a T)) ∨
      (General (sideWithSink U D A b) (insert b S) ∧
        General (sideWithSink U (Bip.rev D) B a) (insert a T)) := by
  have rev := Bip.orients_rev cut.sym o
  have out := split_rev cut into
  constructor
  · intro g
    have gr := Bip.general_rev g
    rw [union_comm] at gr
    obtain ⟨left, p⟩ := split_project_left cut o into sa tb g
    obtain ⟨right, q⟩ := split_project_left cut.swap rev out tb sa gr
    rcases p with no | p
    · exact .inl ⟨left, right, .inr no⟩
    rcases q with no | q
    · exact .inl ⟨left, right, .inl no⟩
    exact .inr ⟨p, q⟩
  intro ok x hx y hy z hz xy yz xz bt
  rcases mem_union.mp hy with sy | ty
  · apply split_no_middle cut o into sa tb _ hx sy hz xy yz xz bt
    exact ok.imp (fun h => ⟨h.1, h.2.2⟩) And.left
  rw [union_comm] at hx hz
  apply split_no_middle cut.swap rev out tb sa _ hz ty hx yz.symm xy.symm xz.symm
    (split_turn_between bt)
  exact ok.imp (fun h => ⟨h.2.1, h.2.2.symm⟩) And.right

end GPInterval.Rank.Pair.Top

/-! ## Exact scores across a uniformly directed split

Reverse the arcs on B to treat the source representing A as a sink.
Either all selected vertices on one side fail to reach its sink, or
each selection must remain in general position with its sink added.
The two conditions can overlap. Combining the respective maximizers
gives general position sets of all three sizes.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
  {U D E : Arcs V} {A B : Finset V} {a b : V}

/-- When all crossing arcs point into B, the projection criterion gives
an exact formula for the score, including selections missing one side. -/
theorem split_score (cut : SplitCut U A B a b) (o : Orients U D)
    (into : ∀ x ∈ A, ∀ y ∈ B, U x y → D x y) :
    score D = max (max (scoreOn D A + awayScore U (Bip.rev D) B a)
        (awayScore U D A b + scoreOn (Bip.rev D) B))
      (sinkScore U D A b + sinkScore U (Bip.rev D) B a) := by
  apply le_antisymm
  · obtain ⟨M, g, size⟩ := score_max D
    have eq : (M ∩ A) ∪ (M ∩ B) = M := by
      rw [← inter_union_distrib_left, cut.cover, inter_univ]
    have sa : M ∩ A ⊆ A := inter_subset_right
    have tb : M ∩ B ⊆ B := inter_subset_right
    have proj := (split_projection cut o into sa tb).mp (by rwa [eq])
    rw [← size, ← eq, card_union_of_disjoint (cut.dis.mono sa tb)]
    rcases proj with ⟨gs, gt, away | away⟩ | ⟨gs, gt⟩
    · exact le_max_of_le_left (le_max_of_le_right (Nat.add_le_add
        (awayScore_bound U D A b _ sa gs away) (scoreOn_bound _ _ _ tb gt)))
    · exact le_max_of_le_left (le_max_of_le_left (Nat.add_le_add
        (scoreOn_bound _ _ _ sa gs) (awayScore_bound U _ B a _ tb gt away)))
    exact le_max_of_le_right (Nat.add_le_add
      (sinkScore_bound U D A b _ sa gs) (sinkScore_bound U _ B a _ tb gt))
  refine max_le (max_le ?_ ?_) ?_
  · obtain ⟨S, sa, gs, cs⟩ := scoreOn_max D A
    obtain ⟨T, tb, gt, away, ct⟩ := awayScore_max U (Bip.rev D) B a
    have bound := score_bound D _ ((split_projection cut o into sa tb).mpr
      (.inl ⟨gs, gt, .inr away⟩))
    rwa [card_union_of_disjoint (cut.dis.mono sa tb), cs, ct] at bound
  · obtain ⟨S, sa, gs, away, cs⟩ := awayScore_max U D A b
    obtain ⟨T, tb, gt, ct⟩ := scoreOn_max (Bip.rev D) B
    have bound := score_bound D _ ((split_projection cut o into sa tb).mpr
      (.inl ⟨gs, gt, .inl away⟩))
    rwa [card_union_of_disjoint (cut.dis.mono sa tb), cs, ct] at bound
  obtain ⟨S, sa, gs, cs⟩ := sinkScore_max U D A b
  obtain ⟨T, tb, gt, ct⟩ := sinkScore_max U (Bip.rev D) B a
  have bound := score_bound D _ ((split_projection cut o into sa tb).mpr (.inr ⟨gs, gt⟩))
  rwa [card_union_of_disjoint (cut.dis.mono sa tb), cs, ct] at bound

omit [Fintype V] [DecidableEq V] in
private theorem same_inside (eq : ∀ x ∈ A, ∀ y ∈ A, D x y ↔ E x y) :
    restricted D A = restricted E A := by
  funext x y
  exact propext ⟨fun h => ⟨(eq x h.2.1 y h.2.2).mp h.1, h.2⟩,
    fun h => ⟨(eq x h.2.1 y h.2.2).mpr h.1, h.2⟩⟩

/-- Keep D on A, reverse E on B and direct all crossing edges into B.
Only the two prescribed internal orientations enter the score. -/
theorem split_glue (cut : SplitCut U A B a b) (o : Orients U D) (e : Orients U E) :
    ∃ F, Orients U F ∧ score F = max (max (scoreOn D A + awayScore U E B a)
      (awayScore U D A b + scoreOn E B)) (sinkScore U D A b + sinkScore U E B a) := by
  obtain ⟨F, f, piece, off⟩ := add_source cut.sym o (Bip.orients_rev cut.sym e) A
  have out := disjoint_right.mp cut.dis
  have into (x) (hx : x ∈ A) (y) (hy : y ∈ B) (edge : U x y) : F x y :=
    ((f x y).2.2 edge).resolve_right fun h => out hy ((piece y x hx).mp h).1
  have left : restricted F A = restricted D A :=
    same_inside fun x hx y hy => (piece x y hy).trans (and_iff_right hx)
  have right : restricted (Bip.rev F) B = restricted E B :=
    same_inside fun _ hx _ hy => off _ _ (out hy) (out hx)
  refine ⟨F, f, ?_⟩
  rw [split_score cut f into]
  unfold scoreOn awayScore sinkScore Away sideWithSink
  rw [left, right]

end GPInterval.Rank.Pair.Top
