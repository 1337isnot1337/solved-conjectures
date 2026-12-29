import GPModule
import GPSplitScore
import GPSplitCapacity
import GPSplitEnds
import GPSplitGain
import GPSplitTail

/-!
# High scores across a split

The part A is traceable. Compare the capacity of B with the maximum
compatible with the representative of A. A loss of at most one permits
the selected sink argument on A. For larger losses split the path at
its last contact and use an optimal, unrestricted orientation on B.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {A B : Finset V} {a b : V}

/-- For a suitable end clique, d compatible vertices in A suffice. If
B already attains its boundary capacity away from the cut, the same
witness shows that the ordinary score d is available on A. -/
private theorem split_compatible (cut : SplitCut U A B a b) (path : HasPath U A)
    (d : ℕ) (lo : 2 ≤ d)
    (ends : ∀ r, PathOrder U A r → Clique U (before A r (d-1)) ∧
      ∀ x ∈ before A r (d-1), ¬ U b x) :
    ∃ F, Orients U F ∧ score F = d + boundaryCap U B a := by
  obtain ⟨r,ord⟩ := path
  have path : HasPath U A := ⟨r,ord⟩
  have bound : d ≤ A.card := by
    have := ord.lt a cut.ha
    have stop : ¬ r a < d - 1 := fun early =>
      (ends r ord).2 _ (mem_filter.mpr ⟨cut.ha,early⟩) ((cut.sym _ _).mp cut.ab)
    omega
  have ba := disjoint_right.mp cut.dis cut.hb
  obtain ⟨D,o,small,num⟩ := outer_sink cut.sym cut.loopless ba ⟨a,cut.ha,cut.ab⟩ path
    (d+1) (by omega) (by omega) (by simpa [show d+1-2 = d-1 by omega] using ends)
  obtain ⟨E,e,top,select,off⟩ := boundary_realize cut
  have le := (boundary_bounds cut).1
  by_cases eq : cap U (splitShadow U B a) = boundaryCap U B a
  · have hi : d ≤ cap U A := by
      obtain ⟨G,g,part,_⟩ := add_source cut.sym o o A
      obtain ⟨T,sub,gen,size⟩ := part.realize
      have := cap_upper U G g A T sub gen
      have := sinkScore_le U D ba
      omega
    obtain ⟨D',o',size⟩ := module_induced cut.sym cut.loopless path d lo hi
    obtain ⟨F,f,total⟩ := split_glue cut o' e
    have := off eq
    have := sinkScore_le U D' ba
    have := awayScore_le U D' ba
    exact ⟨F,f,by omega⟩
  obtain ⟨F,f,total⟩ := split_glue cut o e
  have := (boundary_score cut e).2
  have := awayScore_le U D ba
  exact ⟨F,f,by omega⟩

/-- Every score from two above the capacity of B occurs, without
a connectivity or traceability requirement on B. -/
theorem split_high (cut : SplitCut U A B a b) (path : HasPath U A) (t : ℕ)
    (lo : cap U B + 2 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t := by
  by_contra missing
  have miss : Bip.Missing U t := fun D o eq => missing ⟨D,o,eq⟩
  have ends := split_ends cut t lo hi miss
  have le := (boundary_bounds cut).2
  by_cases full : boundaryCap U B a = cap U B
  · obtain ⟨F,f,total⟩ := split_compatible cut path (t-cap U B) (by omega) ends
    exact miss F f (by omega)
  have more := split_gain cut t lo hi miss (boundary_cluster cut (by omega)) ends
  by_cases one : boundaryCap U B a + 1 = cap U B
  · obtain ⟨F,f,total⟩ := split_compatible cut path (t-cap U B+1) (by omega)
      (by simpa using more)
    exact miss F f (by omega)
  obtain ⟨E,e,best⟩ := module_capacity cut.sym cut.loopless B
  have budget := capacity_sum e A B
  rw [cut.cover] at budget
  have := capacity_le_card U A
  obtain ⟨D,o,bound,away⟩ := split_tail cut path (t-cap U B) (by omega) (by omega) more
  obtain ⟨F,f,total⟩ := split_glue cut o e
  have := (boundary_score cut e).1
  have := awayScore_le U E (disjoint_left.mp cut.dis cut.ha)
  have := sinkScore_le U D (disjoint_right.mp cut.dis cut.hb)
  exact miss F f (by omega)

end GPInterval.Rank.Pair.Top

namespace GPInterval.Rank
open Finset Pair.Top

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The crossing edges of the partition are complete bipartite on the
indicated subsets. They are allowed to be empty. -/
theorem split_upper_band (U : Arcs V) (sym : ∀ x y, U x y ↔ U y x)
    (loopless : ∀ x, ¬ U x x) (A B Z C : Finset V) (cover : A ∪ B = univ)
    (dis : Disjoint A B) (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ x ∈ Z ∧ y ∈ C)
    (path : HasPath U A) (bn : B.Nonempty) (t : ℕ)
    (lo : cap U B + 2 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t := by
  by_cases edge : ∃ a ∈ A, ∃ b ∈ B, U a b
  · obtain ⟨a,ha,b,hb,ab⟩ := edge
    obtain ⟨az,bc⟩ := (cross a ha b hb).mp ab
    apply split_high (a := a) (b := b) _ path t lo hi
    refine ⟨sym,loopless,cover,dis,ha,hb,ab,?_⟩
    intro x hx y hy
    rw [cross x hx y hy,cross x hx b hb,sym y a,cross a ha y hy]
    simp [az,bc]
  apply module_upper_band U sym loopless A B cover dis _ path bn t lo hi
  intro x hx y hy z hz
  exact ⟨fun xy => (edge ⟨x,hx,y,hy,xy⟩).elim,fun xz => (edge ⟨x,hx,z,hz,xz⟩).elim⟩

end GPInterval.Rank
