import Conjectures.CliqueFreePackingSharpBoardTest
import Conjectures.CliqueFreePackingBoardRadius

/-! The restored tests read the multipliers on the board and its
neighbors, and the proposal flags at distance at most two. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

private theorem score_eq {I : Type} {N : I → Finset I} {X : Finset I}
    {g g' : Gap.Probe I} (m : Stat) (x : I → ℝ) (a : Rates) (p : ℝ)
    (first : ∀ i ∈ X, g.first i = g'.first i ∧ g.used i = g'.used i)
    (second : ∀ i ∈ X, ∀ j ∈ N i, g.cell j = g'.cell j ∧ g.used j = g'.used j) :
    Gap.score m N x a X p g = Gap.score m N x a X p g' := by
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨e,u⟩ := first i hi
  have c : ∑ j ∈ N i, x j * g.cell j = ∑ j ∈ N i, x j * g'.cell j :=
    sum_congr rfl fun j hj => by rw [(second i hi j hj).1]
  have r : ∑ j ∈ N i, x j * g.rest a j = ∑ j ∈ N i, x j * g'.rest a j := by
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨s,t⟩ := second i hi j hj
    rw [Gap.Probe.rest,Gap.Probe.rest,s,t]
  simp only [Gap.Probe.values,e,u,c,r]

variable {B V A S : Type} [Fintype B] [Fintype V] {k : ℕ} {G : SimpleGraph V}
    {D : B → Board k V} {f : Weights B k V} {q : Cell B k V → ℝ}
    {M mark Z : Cell B k V → (A → S) → ℝ} {a : Rates} {b : B}
    {i : Cell B k V} {ω ω' : Cell B k V → Bool}

private theorem on_board (hi : i ∈ support D b) : i.1 ∈ closed G D b := by
  rw [(supported_iff.mp hi).1]
  exact closed_self _ _ _

theorem neighbor_near {j : Cell B k V} (hj : j ∈ trimmed G D i) : j.1 ∈ closed G D i.1 :=
  (board_neighbor_iff.mp (mem_trimmed.mp hj).2).1

namespace Location
variable (h : NearAgrees G D b ω ω')
include h

theorem flag_eq (hi : i.1 ∈ closed G D b) (q : Cell B k V → ℝ) :
    flag q (trimmed G D) i ω = flag q (trimmed G D) i ω' :=
  flag_reads q _ i fun j hj => h i.1 hi j (neighbor_near hj)

theorem kept_eq (hi : i.1 ∈ closed G D b) : kept G D ω i = kept G D ω' i := by
  apply Bool.eq_iff_iff.mpr
  rw [kept_iff,kept_iff,accepted,accepted,h i.1 hi i (closed_self G D i.1)]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun j => forall_congr' fun hj => by rw [h.rivals_eq hi j hj]

theorem retain_eq {s : B} (hs : s ∈ closed G D b) {X : Finset (Cell B k V)}
    (sub : X ⊆ support D s) (q : Cell B k V → ℝ) :
    retain q X (kept G D ω) = retain q X (kept G D ω') :=
  retain_reads q fun i hi => kept_eq h (by rw [(supported_iff.mp (sub hi)).1]; exact hs)

theorem row_eq (q : Cell B k V → ℝ) (f : Weights B k V) :
    rowFlag q D f b (kept G D ω) = rowFlag q D f b (kept G D ω') := by
  refine sum_congr rfl fun r _ => ?_
  rw [retain_eq h (closed_self _ _ _) (line_subset D b (.inl r)) q]

private theorem test_eq (hi : i.1 ∈ closed G D b) (q : Cell B k V → ℝ) (z : Fin k ⊕ V) :
    testRetained (trimmed G D) q D z i ω (kept G D ω) =
      testRetained (trimmed G D) q D z i ω' (kept G D ω') := by
  rw [testRetained,testRetained,flag_eq h hi,retain_eq h hi (opposite_subset D z i)]

private theorem cell_eq (hi : i.1 ∈ closed G D b) (q : Cell B k V → ℝ) :
    cellRetained (trimmed G D) q D i ω (kept G D ω) =
      cellRetained (trimmed G D) q D i ω' (kept G D ω') := by
  rw [cellRetained,cellRetained,flag_eq h hi,
    retain_eq h hi (X:=rowSet D i) (fun _ e => (resource_iff.mp e).1),
    retain_eq h hi (X:=colSet D i) (fun _ e => (resource_iff.mp e).1)]

omit h in
private theorem actual_eq {u v : Trial A (Cell B k V) S}
    (near : NearAgrees G D b u.2 v.2)
    (eq : ∀ i : Cell B k V, i.1 ∈ closed G D b → M i u.1 = M i v.1 ∧ mark i u.1 = mark i v.1)
    (z : Fin k ⊕ V) (m : Stat) :
    get m (actualTests G D f q M mark a b z u) = get m (actualTests G D f q M mark a b z v) := by
  rw [actualTests,actualTests,retained,retained,Gap.get_scores,Gap.get_scores]
  apply score_eq
  · intro i hi
    have hn := on_board (G:=G) (line_subset _ _ _ hi)
    obtain ⟨x,y⟩ := eq i hn
    simp only [Gap.make,x,y,test_eq near hn,and_self]
  intro i hi j hj
  have hn := neighbor_near hj
  rw [(supported_iff.mp (line_subset _ _ _ hi)).1] at hn
  obtain ⟨x,y⟩ := eq j hn
  simp only [Gap.make,x,y,cell_eq near hn,and_self]

omit h in
theorem transfer [Fintype S] [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq V]
    {u v : Trial A (Cell B k V) S} {π : S → ℝ}
    (near : NearAgrees G D b u.2 v.2)
    (eq : ∀ i : Cell B k V, i.1 ∈ closed G D b → M i u.1 = M i v.1 ∧ mark i u.1 = mark i v.1)
    (eqZ : ∀ i ∈ support D b, Z i u.1 = Z i v.1)
    (ok : Sharp.boardGood G D f q M mark Z π a b u) :
    Sharp.boardGood G D f q M mark Z π a b v := by
  constructor
  · intro z hz m
    rw [← actual_eq near eq z m]
    exact ok.lines z hz m
  · rw [rowsGood,← row_eq near]
    exact ok.rows
  intro X hx Y hy
  have er : rawBox (trimmed G D) f.w q Z (box (support D b) row col X Y) u =
      rawBox (trimmed G D) f.w q Z (box (support D b) row col X Y) v := by
    refine sum_congr rfl fun i hi => ?_
    have hs := box_sub _ _ _ _ _ hi
    rw [eqZ i hs,flag_eq near (on_board hs)]
  rw [← er]
  exact ok.boxes X hx Y hy

end Location
end
end CliqueFreePacking.Sharp
