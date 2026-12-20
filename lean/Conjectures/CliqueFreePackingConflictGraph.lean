import Conjectures.CliqueFreePackingAsymptotic

/-!
# The graph of active cells

Every edge projects to a cover edge. The projection is injective
on any clique. A vertex has at most one neighbor on each board,
and moving across an edge moves at most one step between boards.
-/

namespace CliqueFreePacking.Drift
open Finset Sampling
open scoped Classical
noncomputable section

variable {I B : Type} [Fintype I] {H : SimpleGraph I} {i j : I}

def neighbors (H : SimpleGraph I) (i : I) := univ.filter (H.Adj i)

theorem adjacent : j ∈ neighbors H i ↔ H.Adj i j :=
  mem_filter.trans (and_iff_right (mem_univ _))

def closedNeighbors (H : SimpleGraph I) (i : I) :=
  univ.filter fun j => i = j ∨ H.Adj i j

theorem closed_adjacent : j ∈ closedNeighbors H i ↔ i = j ∨ H.Adj i j :=
  mem_filter.trans (and_iff_right (mem_univ _))

def PartMatching (H : SimpleGraph I) (part : I → B) :=
  ∀ i j k, H.Adj i j → H.Adj i k → part j = part k → j = k

omit [Fintype I] in
theorem NoClique.pullback {V : Type} {G : SimpleGraph V} {r : ℕ}
    (free : NoClique G r) (f : I → V) (map : ∀ i j, H.Adj i j → G.Adj (f i) (f j)) :
    NoClique H r := by
  intro S card clique
  have inj : Set.InjOn f ↑S := by
    intro i hi j hj e
    exact Classical.byContradiction fun ne => (map i j (clique hi hj ne)).ne e
  refine free (S.image f) ((card_image_of_injOn inj).trans card) ?_
  intro a ha b hb ne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  exact map i j (clique hi hj (fun e => ne (congrArg f e)))

variable {V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V}

abbrev Active (D : B → Board k V) := {i : Cell B k V // i ∈ support D i.1}

def conflictGraph (G : SimpleGraph V) (D : B → Board k V) : SimpleGraph (Active D) where
  Adj i j := j.val ∈ boardNeighbors G D i.val
  symm := ⟨fun i _ h => reverse_neighbor i.property h⟩
  loopless := ⟨fun _ h => (board_neighbor_iff.mp h).2.1 rfl⟩

def owner (D : B → Board k V) (i : Active D) := i.val.1

theorem conflict_free {r : ℕ} (free : NoClique G r) (D : B → Board k V) :
    NoClique (conflictGraph G D) r :=
  free.pullback (fun i => col i.val) (fun _ _ h => (board_neighbor_iff.mp h).2.2.2.2.2.2)

theorem conflict_matching (matching : CoverMatching G D) :
    PartMatching (conflictGraph G D) (owner D) := by
  intro i j j' hj hj' he
  have hs : j'.val ∈ support D j.val.1 := by
    rw [show j.val.1 = j'.val.1 from he]
    exact j'.property
  exact Subtype.ext (matching.unique (closed G D) j.val.1 j.val j.property j'.val hs i.val
    (reverse_neighbor i.property hj) (reverse_neighbor i.property hj'))

variable [DecidableEq B] [DecidableEq V]

theorem project_reach {n : ℕ} {i j : Active D}
    (h : j ∈ reach (closedNeighbors (conflictGraph G D)) n i) :
    owner D j ∈ reach (closed G D) n (owner D i) := by
  induction n generalizing i with
  | zero =>
    simp only [reach,mem_singleton] at h ⊢
    exact congrArg _ h
  | succ n ih =>
    obtain ⟨v,hv,e⟩ := reach_next.mp h
    refine reach_next.mpr ⟨owner D v,?_,ih e⟩
    rcases closed_adjacent.mp hv with rfl|adj
    · exact closed_self _ _ _
    exact (board_neighbor_iff.mp adj).1

theorem sum_neighbors (G : SimpleGraph V) {i : Active D}
    {f : Active D → ℝ} {g : Cell B k V → ℝ} (same : ∀ j, f j = g j.val) :
    ∑ j ∈ neighbors (conflictGraph G D) i, f j =
      ∑ j ∈ boardNeighbors G D i.val, g j := by
  refine sum_bij (fun j _ => j.val) (fun _ hj => adjacent.mp hj)
    (fun _ _ _ _ e => Subtype.ext e) ?_ (fun j _ => same j)
  exact fun j hj => ⟨⟨j,neighbor_mem hj⟩,adjacent.mpr hj,rfl⟩

theorem load_active (G : SimpleGraph V) (x : Cell B k V → ℝ) (i : Active D) :
    load (neighbors (conflictGraph G D)) (fun j => x j.val) i =
      load (boardNeighbors G D) x i.val :=
  sum_neighbors G fun _ => rfl

omit [DecidableEq B] [DecidableEq V] in
private theorem common_sum {I : Type} (N : I → Finset I) (x : I → ℝ) (i j : I) :
    common N x i j = ∑ a ∈ N i, if a ∈ N j then x a else 0 := by
  rw [common,← sum_filter,filter_mem_eq_inter]

theorem common_active (G : SimpleGraph V) (x : Cell B k V → ℝ) (i j : Active D) :
    common (neighbors (conflictGraph G D)) (fun a => x a.val) i j =
      common (boardNeighbors G D) x i.val j.val := by
  rw [common_sum,common_sum]
  refine sum_neighbors G fun a => ?_
  have eq : a ∈ neighbors (conflictGraph G D) j ↔ a.val ∈ boardNeighbors G D j.val :=
    adjacent
  split_ifs <;> tauto

theorem triangles_active (G : SimpleGraph V) (x : Cell B k V → ℝ) (i : Active D) :
    triangles (neighbors (conflictGraph G D)) (fun a => x a.val) i =
      triangles (boardNeighbors G D) x i.val := by
  unfold triangles
  refine congrArg (x i.val * ·) (sum_neighbors G fun j => ?_)
  rw [common_active]

end
end CliqueFreePacking.Drift
