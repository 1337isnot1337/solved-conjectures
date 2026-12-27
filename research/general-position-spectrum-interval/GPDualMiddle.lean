import GPDual
import GPDualForce
import GPDualCrossing

/-!
# The full spectrum for a separated middle block

Assume the segment X between its two attachments is nonempty
and that at least one vertex remains outside X and the attachments.
The exterior capacity bound in the lower range is removed by choosing
a suffix of X at the target capacity.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {X W B : Finset V} {p q : V} {r : V → ℕ} {t : ℕ}

/-- If the terminal suffix contains a three-vertex induced path, each
side loses a vertex. If the suffix is a clique mixed at q and q
increases anchored capacity, put q on the suffix side. -/
private theorem terminal_cases (m : MissingDegree U t)
    (dis : Disjoint W B) (sep : ∀ x ∈ W, ∀ y ∈ B, ¬ U x y) (qw : q ∉ W) (qb : q ∉ B)
    (left : ContainsP3 U W) (path : HasPath U B) (adj : ∃ b ∈ B, U b q)
    (outside : HasPath U (univ \ insert q (W ∪ B)))
    (size : t = cap U (insert q (W ∪ B))) :
    Clique U B ∧ (anchoredCap U q (insert q W) ≤ cap U W ∨ ∀ b ∈ B, U b q) := by
  rcases clique_or_path m.sym path with cl | right
  · refine ⟨cl, or_iff_not_imp_left.mpr ?_⟩
    intro high b hb
    by_contra miss
    obtain ⟨a, ha, aq⟩ := adj
    have ab : a ≠ b := fun h => miss (h ▸ aq)
    have p3 : ContainsP3 U (insert q B) :=
      ⟨b, mem_insert_of_mem hb, a, mem_insert_of_mem ha, q, mem_insert_self _ _,
        cl b hb a ha ab.symm, aq, fun e => qb (e ▸ hb), miss⟩
    have dis' : Disjoint W (insert q B) := by
      exact disjoint_right.mpr fun v hv =>
        (mem_insert.mp hv).elim (fun e => e.symm ▸ qw) (fun h => disjoint_right.mp dis h)
    have bound := dual_floor m.sym m.loopless dis sep qw qb cl
    have small := capacity_le_card U (insert q B)
    rw [card_insert_of_notMem qb] at small
    have eq : W ∪ insert q B = insert q (W ∪ B) := by ext v; simp
    apply m.miss
    exact dual_mixed m.sym m.loopless dis' left p3 (by rw [eq]; exact outside)
      (by omega) (by rw [eq, ← size])
  obtain ⟨_, o⟩ := simple_orientation U m.sym m.loopless
  obtain ⟨S, sub, ⟨_, oe, tr, _⟩, card⟩ := anchored_max o q (insert q (W ∪ B))
  have bound := card.symm.trans_le (trans_bound oe sub tr)
  exact (m.miss (dual_score m.sym m.loopless dis sep qw qb left right outside
    (bound.trans_eq size.symm) size.le)).elim

/-- The opposite side W is separated from X by the same pair. -/
private theorem opposite_boundary (sym : ∀ u v, U u v ↔ U v u)
    (bd : Gap.Boundary U X p q) (eq : W = ((univ \ X).erase p).erase q) :
    Gap.Boundary U W p q := by
  refine ⟨?_, by simp [eq], by simp [eq], bd.pq⟩
  intro w hw v edge
  simp only [eq, mem_erase, mem_sdiff, mem_univ, true_and] at hw ⊢
  have vx : v ∉ X := fun h => (bd.adj v h w ((sym _ _).mp edge)).elim
    hw.2.2 (fun k => k.elim hw.2.1 hw.1)
  tauto

/-- A missing high score leaves a clique suffix with either no
anchored gain on the opposite side or complete adjacency to q. -/
private theorem high_score (m : MissingDegree U t) (ord : PathOrder U univ r)
    (bd : Gap.Boundary U X p q) (pq : r p + 1 < r q)
    (inside : ∀ z, z ∈ X ↔ r p < r z ∧ r z < r q) (outside : 3 ≤ (univ \ X).card)
    (hi : cap U (univ \ X) < t) (eq : W = ((univ \ X).erase p).erase q) :
    False := by
  have nw : W.Nonempty := by
    rw [← card_pos, eq, card_erase_eq_ite, card_erase_eq_ite]
    split <;> split <;> omega
  have other := opposite_boundary m.sym bd eq
  have left := boundary_p3 m ⟨r, ord⟩ other nw
  obtain ⟨s, B, path, sub, suffix, part, adj, out, size⟩ := dual_crossing m ord pq inside eq hi
  have dis : Disjoint W B := disjoint_left.mpr fun v hv h =>
    (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase (eq ▸ hv)))).2 (sub h)
  have sep (w) (hw : w ∈ W) (b) (hb : b ∈ B) (edge : U w b) : False := by
    rcases other.adj _ hw _ edge with h | h | h
    · exact disjoint_left.mp dis h hb
    · exact bd.px (h ▸ sub hb)
    exact bd.qx (h ▸ sub hb)
  obtain ⟨cl, cases⟩ := terminal_cases m dis sep other.qx (fun h => bd.qx (sub h))
    left part adj out size
  exact dual_force m bd eq left hi path sub suffix cl adj size cases

end GPInterval.Rank.Pair

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every score from two to the transitive capacity occurs if an
interior block of a spanning path has outside neighbours only at its
two path attachments and there is a vertex beyond those attachments. -/
theorem separated_middle_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) {r : V → ℕ} (ord : PathOrder U univ r)
    (X : Finset V) (p q : V) (pq : r p + 1 < r q)
    (inside : ∀ z, z ∈ X ↔ r p < r z ∧ r z < r q)
    (adj : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    (outside : 3 ≤ (univ \ X).card) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  have bd : Pair.Gap.Boundary U X p q :=
    ⟨adj, fun h => lt_irrefl _ ((inside p).mp h).1, fun h => lt_irrefl _ ((inside q).mp h).2,
      fun h => by subst q; omega⟩
  have size : 2 ≤ Fintype.card V := (card_pair bd.pq).symm.trans_le (card_le_univ _)
  have path : HasPath U univ := ⟨r, ord⟩
  have basic := Track.traceable_no_consecutive U sym loopless path size
  constructor
  · rintro ⟨D, o, rfl⟩
    exact basic.1 D o
  rintro ⟨lo, hi⟩
  rcases eq_or_lt_of_le hi with rfl | lt
  · exact basic.2.2.1
  rcases le_or_gt t (cap U (univ \ X)) with low | high
  · exact separated_middle U sym loopless ord X p q pq inside adj t lo low
  by_cases low : t ≤ 4
  · have bound : cap U univ ≤ Fintype.card V := by simpa using Pair.capacity_le_card U univ
    exact traceable_through_four U sym loopless path t lo (le_min low (hi.trans bound))
  by_contra missing
  have m : Pair.MissingDegree U t := ⟨sym, loopless, by omega, lt, missing⟩
  exact Pair.high_score m ord bd pq inside outside high rfl

/-- The block may be supplied with its own traversal between the two
attachments. The spanning path of the graph can be arbitrary. -/
theorem traceable_block_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (X : Finset V) (p q : V) (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X)
    (ne : X.Nonempty) (adj : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    {s : V → ℕ} (ord : PathOrder U X s)
    (left : ∀ z ∈ X, s z = 0 → U p z) (right : ∀ z ∈ X, s z + 1 = X.card → U z q)
    (outside : 3 ≤ (univ \ X).card) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  obtain ⟨_, all, gap, block⟩ := Pair.place_middle sym path pq px qx adj ord left right ne
  exact separated_middle_spectrum U sym loopless all X p q gap block adj outside t

theorem traceable_block_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (X : Finset V) (p q : V) (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X)
    (ne : X.Nonempty) (adj : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    {s : V → ℕ} (ord : PathOrder U X s)
    (left : ∀ z ∈ X, s z = 0 → U p z) (right : ∀ z ∈ X, s z + 1 = X.card → U z q)
    (outside : 3 ≤ (univ \ X).card) : Interval U := by
  intro D E od oe t lo hi
  have spec := traceable_block_spectrum U sym loopless path X p q pq px qx ne adj ord left right outside
  exact (spec t).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
    hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩

end GPInterval.Rank
