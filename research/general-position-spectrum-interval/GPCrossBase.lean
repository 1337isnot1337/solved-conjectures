import GPFrontRotation
import GPDegreeProfile

/-!
# The first admissible crossing

A minimum of the two exterior lengths excludes every earlier crossing.
At the smaller of the two possible sums, the next vertex on the left
misses either the right block or the whole preceding left clique.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] {U : Arcs V} {r : V → ℕ} {p x q a b y : V} {t : ℕ}

omit [Fintype V] in
private theorem cap_subset (U : Arcs V) {A B : Finset V} (sub : A ⊆ B) : cap U A ≤ cap U B := by
  classical
  unfold cap
  refine Finset.sup_le fun S h => ?_
  obtain ⟨inside, D, o, tr⟩ := mem_filter.mp h
  exact trans_bound o ((mem_powerset.mp inside).trans sub) tr

private theorem front_mono (U : Arcs V) (r : V → ℕ) {i j : ℕ} (le : i ≤ j) :
    cap U (front r i) ≤ cap U (front r j) :=
  cap_subset U (fun _ hu => mem_front.mpr ((mem_front.mp hu).trans_le le))

variable [DecidableEq V]

/-- Every earlier edge into the opposite prefix also satisfies the
capacity bound. Minimality therefore excludes all such edges. -/
theorem separate_of_first (lt : r b < Fintype.card V)
    (close : cap U (front r (r a)) + cap U (front (reverseRank r) (reverseRank r b)) + 2 ≤ t)
    (first : ∀ ⦃c d⦄, r c ≤ r a → r b ≤ r d → U c d →
      cap U (front r (r c)) + cap U (front (reverseRank r) (reverseRank r d)) + 2 ≤ t →
      r a + reverseRank r b ≤ r c + reverseRank r d) :
    (∀ c ∈ front r (r a), ∀ d ∈ insert b (front (reverseRank r) (reverseRank r b)), ¬ U c d) ∧
    (∀ d ∈ front (reverseRank r) (reverseRank r b), ¬ U a d) := by
  have least {c d : V} (lc : r c ≤ r a) (rd : reverseRank r d ≤ reverseRank r b)
      (edge : U c d) : r a + reverseRank r b ≤ r c + reverseRank r d := by
    have right : r b ≤ r d := by unfold reverseRank at rd; omega
    exact first lc right edge ((Nat.add_le_add_right
      (Nat.add_le_add (front_mono U r lc) (front_mono U (reverseRank r) rd)) _).trans close)
  constructor
  · intro c hc d hd edge
    have h := mem_front.mp hc
    have k : reverseRank r d ≤ reverseRank r b := by
      rcases mem_insert.mp hd with rfl | hd
      · exact le_rfl
      exact (mem_front.mp hd).le
    have := least h.le k edge
    omega
  intro d hd edge
  have h := mem_front.mp hd
  have := least le_rfl h.le edge
  omega

theorem cross_separate (path : DegreePath U r p x q) (e : Admissible U t r x a b)
    (first : NoEarlier U t (r a + reverseRank r b)) :
    (∀ c ∈ front r (r a), ∀ d ∈ insert b (front (reverseRank r) (reverseRank r b)), ¬ U c d) ∧
    (∀ d ∈ front (reverseRank r) (reverseRank r b), ¬ U a d) := by
  apply separate_of_first (path.lt b) e.close
  exact fun _ _ lc rd edge close =>
    first path ⟨lc.trans_lt e.ax, e.xb.trans_le rd, edge, close⟩

theorem cross_full (m : MissingDegree U t) (path : DegreePath U r p x q)
    (e : Admissible U t r x a b) (first : NoEarlier U t (r a + reverseRank r b))
    (eq : r a + reverseRank r b + 3 = t)
    (cl : Clique U (insert a (front r (r a)))) (ay : r a + 1 = r y) (yx : r y ≤ r x) :
    ∀ c ∈ front r (r a), ¬ U c y := by
  intro c hc cy
  have := mem_front.mp hc
  rw [← path.step a] at cl
  obtain ⟨s, alt, zero, fixed⟩ := turn_complete m path ay yx cl c this cy
  have := e.xb
  have := fixed x yx
  have back : reverseRank s b = reverseRank r b := by
    unfold reverseRank
    rw [fixed b (by omega)]
  have shorter := first alt (alt.short m.sym (a := a) (b := b)
    (by omega) (by rw [fixed b (by omega)]; omega) e.edge (by omega))
  omega

theorem cross_partial (m : MissingDegree U t) (path : DegreePath U r p x q)
    (e : Admissible U t r x a b) (eq : r a + reverseRank r b + 3 = t)
    (inc : ¬ Clique U (insert a (front r (r a)))) (ay : r a + 1 = r y) (yx : r y ≤ r x) :
    ∀ d ∈ insert b (front (reverseRank r) (reverseRank r b)), ¬ U y d := by
  intro d hd edge
  have far : reverseRank r d ≤ reverseRank r b := by
    rcases mem_insert.mp hd with rfl | h
    · exact le_rfl
    exact (mem_front.mp h).le
  have := e.xb
  have := path.lt b
  have bd : r b ≤ r d := by unfold reverseRank at far; omega
  rcases lt_or_eq_of_le yx with left | last
  · rw [← path.step a, ay] at inc
    exact inc (profile m path (path.short m.sym left (by omega) edge (by omega))).1
  have same := path.ord.inj _ (mem_univ _) _ (mem_univ _) last
  have := path.xq
  have := path.px
  have := m.size
  subst y
  rcases (path.adj d).mp edge with h | h <;> subst d <;> unfold reverseRank at eq <;> omega

end GPInterval.Rank.Pair
