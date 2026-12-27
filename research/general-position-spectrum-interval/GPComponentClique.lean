import GPComponentCliquePath
import GPComponentForce
import GPComponentTriple
import GPMiddleOutside
import GPMiddleReposition
import GPMiddle
import GPTwinSmall

/-!
# A clique component after deleting two vertices

Place the clique between the two attachments on a spanning path.
The separated middle theorem gives the scores up to the capacity
outside the clique. For higher targets compare this capacity with
that of the vertices left after also deleting the two attachments.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
  {X W : Finset V} {p q : V} {r : V → ℕ} {t : ℕ}

/-- Use the penultimate score and the deletion of two attachments. -/
private theorem component_bound (m : MissingDegree U t) (bd : Gap.Boundary U X p q)
    (eq : W = ((univ \ X).erase p).erase q) (p3 : ContainsP3 U (univ \ X)) :
    t ≤ cap U W + X.card := by
  obtain ⟨a, _, b, _, c, _, ab, bc, ac, absent⟩ := p3
  obtain ⟨E, oe, last⟩ := penultimate U m.sym m.loopless ab bc ac absent
  have miss : t ≠ cap U univ - 1 :=
    fun e => m.miss ⟨E, oe, last.trans e.symm⟩
  have total := cap_growth U E oe (univ \ X) univ (subset_univ _)
  rw [Finset.sdiff_sdiff_eq_self (subset_univ X)] at total
  have sub : W ⊆ univ \ X := by
    rw [eq]
    exact (erase_subset _ _).trans (erase_subset _ _)
  have few : (univ \ X) \ W ⊆ ({p,q} : Finset V) := by
    intro z hz
    obtain ⟨out, notW⟩ := mem_sdiff.mp hz
    rw [eq, mem_erase, mem_erase] at notW
    rw [mem_insert, mem_singleton]
    exact or_iff_not_imp_left.mpr fun zp => by_contra fun zq => notW ⟨zq, zp, out⟩
  have bound := (card_le_card few).trans_eq (card_pair bd.pq)
  have := cap_growth U E oe _ _ sub
  have := m.high
  omega

/-- If only the two attachments lie outside the clique, the whole
graph is transitively orientable. -/
private theorem component_outside (m : MissingDegree U t) (path : HasPath U univ)
    (bd : Gap.Boundary U X p q) (cl : Clique U X) : 3 ≤ (univ \ X).card := by
  by_contra small
  have sub : ({p,q} : Finset V) ⊆ univ \ X := by simp [Finset.insert_subset_iff, bd.px, bd.qx]
  have pair := eq_of_subset_of_card_le sub (by rw [card_pair bd.pq]; omega)
  have all : insert p (insert q X) = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases h : z ∈ X
    · exact mem_insert_of_mem (mem_insert_of_mem h)
    have hz : z ∈ ({p,q} : Finset V) := pair.symm ▸ mem_sdiff.mpr ⟨mem_univ _, h⟩
    simp only [mem_insert, mem_singleton] at hz
    simp only [mem_insert]
    exact hz.imp_right Or.inl
  have comp := clique_two m.sym m.loopless cl p q bd.px bd.qx bd.pq
  rw [all] at comp
  have size := (card_pair bd.pq).symm.trans_le (card_le_univ _)
  exact m.miss ((traceable_comparability_spectrum U m.sym m.loopless path comp size t).mpr
    ⟨(by decide : 2 ≤ 5).trans m.low, m.size.le⟩)

/-- Losing two units of capacity at the attachments permits a
tournament with score at least three. Its loss is used either across
an induced path outside or in a decomposition into three cliques. -/
private theorem component_upper (m : MissingDegree U t) (bd : Gap.Boundary U X p q)
    (ne : X.Nonempty) (cl : Clique U X) (ord : PathOrder U univ r)
    (pq : r p + 1 < r q) (inside : ∀ z, z ∈ X ↔ r p < r z ∧ r z < r q)
    (hi : cap U (univ \ X) < t) : False := by
  have path : HasPath U univ := ⟨r, ord⟩
  have out := component_outside m path bd cl
  have p3 := middle_outside_p3 m ord pq inside bd.adj out
  let W := ((univ \ X).erase p).erase q
  have eq : W = ((univ \ X).erase p).erase q := rfl
  by_cases near : cap U (univ \ X) ≤ cap U W + 1
  · exact component_force m cl bd eq p3 hi near
  have lo : cap U W + 3 ≤ t := by omega
  have top := component_bound m bd eq p3
  by_cases inner : ContainsP3 U W
  · rcases component_missed m path bd ne cl with hp | hq
    · exact component_force_loss m cl bd eq inner ⟨component_touches m path bd ne, hp⟩ lo top
    have rev : W = ((univ \ X).erase q).erase p := by rw [eq, erase_right_comm]
    exact component_force_loss m cl bd.rev rev inner ⟨component_touches m path bd.rev ne, hq⟩ lo top
  obtain ⟨C, F, split⟩ := component_split m cl ord pq inside bd.adj out eq inner
  have size : cap U W = C.card + F.card := by
    rw [eq, ← split.union]
    exact ComponentSplit.cap m.sym m.loopless split
  obtain ⟨D, o, scoreD⟩ := component_triple m.sym m.loopless split (t-cap U W)
    (by omega) (by omega)
  exact m.miss ⟨D, o, by omega⟩

end GPInterval.Rank.Pair

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V]

/-- The spectrum is the full interval when deleting two vertices
leaves a nonempty clique as a component. Edges from the clique to
the two attachments may be arbitrary. -/
theorem traceable_clique_component_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (X : Finset V) (p q : V) (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X) (ne : X.Nonempty)
    (adj : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    (cl : Pair.Clique U X) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  classical
  by_cases small : X.card ≤ 2
  · exact traceable_small_cut_spectrum U sym loopless path X p q pq px qx ne small adj t
  have size : 2 ≤ Fintype.card V := (card_pair pq).symm.trans_le (card_le_univ _)
  have basic := Track.traceable_no_consecutive U sym loopless path size
  constructor
  · rintro ⟨D, o, rfl⟩
    exact basic.1 D o
  rintro ⟨lo, hi⟩
  rcases eq_or_lt_of_le hi with rfl | lt
  · exact basic.2.2.1
  by_cases low : t ≤ 4
  · have bound : cap U univ ≤ Fintype.card V := by simpa using Pair.capacity_le_card U univ
    exact traceable_through_four U sym loopless path t lo (le_min low (hi.trans bound))
  by_contra missing
  have m : Pair.MissingDegree U t := ⟨sym, loopless, by omega, lt, missing⟩
  have bd : Pair.Gap.Boundary U X p q := ⟨adj, px, qx, pq⟩
  obtain ⟨_, ord, left, right⟩ := Pair.clique_bridge m path bd cl (by omega)
  obtain ⟨_, span, gap, inside⟩ := Pair.place_middle sym path pq px qx adj ord left right ne
  rcases le_or_gt t (cap U (univ \ X)) with below | above
  · exact missing (separated_middle U sym loopless span X p q gap inside adj t lo below)
  exact Pair.component_upper m bd ne cl span gap inside above

theorem traceable_clique_component_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (X : Finset V) (p q : V) (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X) (ne : X.Nonempty)
    (adj : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    (cl : Pair.Clique U X) : Interval U := by
  intro D E od oe t lo hi
  have spec := traceable_clique_component_spectrum U sym loopless path X p q pq px qx ne adj cl
  exact (spec t).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
    hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩

end GPInterval.Rank
