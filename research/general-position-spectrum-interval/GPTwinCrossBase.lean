import GPCrossBase
import GPTwinProfile
import GPTwinRotation

/-!
# A minimum crossing around a separated block

If the successor of a lies inside the block its only possible
neighbour on the opposite side is the attachment q. The bound on the
outside capacity excludes that possibility in the shorter case.
-/

namespace GPInterval.Rank.Pair.Gap
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}
  {X : Finset V} {p q a b y : V} {t : ℕ}

theorem cross_separate (path : GapPath U t r X p q) (e : Admissible U t r p q a b)
    (first : NoEarlier U t (r a + reverseRank r b)) :
    (∀ c ∈ front r (r a), ∀ d ∈ insert b (front (reverseRank r) (reverseRank r b)), ¬ U c d) ∧
    (∀ d ∈ front (reverseRank r) (reverseRank r b), ¬ U a d) := by
  apply separate_of_first (path.lt b) e.close
  exact fun _ _ lc rd edge close =>
    first path ⟨lc.trans e.ax, e.xb.trans rd, edge, close⟩

/-- If a completes a clique, a second possible last vertex before y
would allow a rotation moving a to the start. -/
theorem cross_full (m : MissingDegree U t) (path : GapPath U t r X p q)
    (e : Admissible U t r p q a b) (first : NoEarlier U t (r a + reverseRank r b))
    (eq : r a + reverseRank r b + 3 = t)
    (cl : Clique U (insert a (front r (r a)))) (ay : r a + 1 = r y) :
    ∀ c ∈ front r (r a), ¬ U c y := by
  intro c hc cy
  have ca := mem_front.mp hc
  have := e.ax
  have := e.xb
  have := path.pq
  rw [← path.step a] at cl
  obtain ⟨s, alt, zero, fixed⟩ := turn_complete m path ay (by omega) cl c ca cy
  have back : reverseRank s b = reverseRank r b := by
    unfold reverseRank
    rw [fixed b (by omega)]
  have shorter := first alt (alt.short m.sym (a := a) (b := b)
    (by omega) (by rw [fixed q (by omega), fixed b (by omega)]; omega) e.edge (by omega))
  omega

/-- A crossing from y would force a complete prefix if y is still
on the left. If y has entered the block then a = p and b = q,
leaving strictly fewer than t vertices outside the block. -/
theorem cross_partial (m : MissingDegree U t) (path : GapPath U t r X p q)
    (e : Admissible U t r p q a b) (eq : r a + reverseRank r b + 3 = t)
    (inc : ¬ Clique U (insert a (front r (r a)))) (ay : r a + 1 = r y) :
    ∀ d ∈ insert b (front (reverseRank r) (reverseRank r b)), ¬ U y d := by
  intro d hd edge
  have far : reverseRank r d ≤ reverseRank r b := by
    rcases mem_insert.mp hd with rfl | h
    · exact le_rfl
    exact (mem_front.mp h).le
  have := path.lt b
  have bd : r b ≤ r d := by unfold reverseRank at far; omega
  have := e.ax
  have := e.xb
  have := path.pq
  by_cases left : r y ≤ r p
  · rw [← path.step a, ay] at inc
    exact inc (profile m path (path.short m.sym left (by omega) edge (by omega))).1
  have inside := (path.inside y).mpr (by omega)
  rcases path.ear.adj y inside d edge with h | h | h
  · have := (path.inside d).mp h
    omega
  · subst d
    omega
  subst d
  have := path.size
  unfold reverseRank at eq
  omega

end GPInterval.Rank.Pair.Gap
