import WildRegularOne
import WildRegularGraph
import WildRegularRows
import WildRegularWeight

/-!
# A weight-six seven-set in a regular balanced split

For each specified point on the first team, a weight-six seven-set
exists with five other points from that team and two from the second.
-/

namespace WildFour.Factorization
open Finset

/-- Some pair of rows admits an independent triple of columns through
the prescribed column. Otherwise every row contributes at least two
ordered pairs to a fixed block of size four, and the identity contributes
four. This would need more than the sixteen available ordered pairs. -/
theorem LatinPairs.independent_three {X Y : Type*} [DecidableEq X] [Fintype X] [Fintype Y]
    (L : LatinPairs X Y) (size : Fintype.card X = 8) (rows : Fintype.card Y = 8) (a : X) :
    ∃ e f, e ≠ f ∧ ∃ I : Finset X, I.card = 3 ∧ a ∈ I ∧ Avoids (L.P e f) (L.M e f) I := by
  by_contra none
  have sq (e f) (h : e ≠ f) : ∀ x, L.P e f (L.P e f x) = L.M e f x := by
    have der (x) : L.P e f x ≠ x := fun eq => h ((L.inj e x) ((L.self e x).trans eq.symm))
    exact (regular_graph size _ _ der (L.invol e f h) (L.free e f h) a).resolve_left
      (fun t => none ⟨e, f, h, t⟩)
  have cycles (e f) (h : e ≠ f) : Fours (L.P e f) := by
    constructor
    · intro x
      rw [sq e f h, sq e f h, L.invol e f h x]
    intro x
    rw [sq e f h]
    exact L.free e f h x
  obtain ⟨e, _⟩ := card_pos.mp (show 0 < (univ : Finset Y).card by rw [card_univ, rows]; decide)
  obtain ⟨f, fe⟩ := Fintype.exists_ne_of_one_lt_card (by omega) e
  have hp := cycles e f fe.symm
  obtain ⟨U, four, closed⟩ := regular_block hp a
  let k (g : Y) := (U.filter fun x => L.P e g x ∈ U).card
  have iden : k e = 4 := by simp [k, L.self, four]
  have lower (g : Y) (_ : g ∈ univ) : 2 ≤ k g := by
    by_cases ge : g = e
    · rw [ge, iden]; decide
    by_cases gf : g = f
    · simp [k, gf, closed, four]
    have ge : g ≠ e := ge
    have gf : g ≠ f := gf
    refine regular_two size hp (cycles e g ge.symm) (cycles f g gf.symm) ?_ ?_ ?_
      (L.comp e f g) four closed
    · intro x
      rw [sq e f fe.symm, sq e g ge.symm]
      exact L.distinct e f g fe ge gf.symm x
    · intro x
      rw [sq e f fe.symm, sq f g gf.symm, L.swap e f fe.symm]
      exact L.distinct f e g fe.symm gf ge.symm x
    intro x
    rw [sq e g ge.symm, sq f g gf.symm, L.swap e g ge.symm, L.swap f g gf.symm]
    exact L.distinct g e f ge.symm gf.symm fe.symm x
  have total := sum_lt_sum lower ⟨e, mem_univ e, by omega⟩
  have bound (x : X) (_ : x ∈ U) :
      (∑ g, if L.P e g x ∈ U then 1 else 0) ≤ U.card := by
    rw [← card_filter]
    exact card_le_card_of_injOn _ (fun _ h => (mem_filter.mp h).2) (L.inj e x).injOn
  unfold k at total
  simp_rw [card_filter] at total
  rw [sum_const, nsmul_eq_mul, card_univ, rows, sum_comm] at total
  have high := sum_le_sum bound
  rw [sum_const, nsmul_eq_mul, four] at high
  exact (Nat.not_lt_of_le high) total

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
    (F : Factorization V C) {O : Finset V}

/-- The seven-set has exactly five ordinary vertices, avoiding any
one ordinary vertex specified in advance. -/
theorem regular_six (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (size : O.card = 8) (reg : (F.mixedTeam O).card = 0) {a : V} (ha : a ∈ O) :
    ∃ B : Finset V, B.card = 7 ∧ (F.collisions B).card = 6 ∧ (B \ O).card = 2 ∧ a ∉ B := by
  obtain ⟨L, corr⟩ := F.regular_rows nv nc size reg
  have cols : Fintype.card ↥O = 8 := by rw [Fintype.card_coe, size]
  have rows : Fintype.card ↥(Oᶜ) = 8 := by rw [Fintype.card_coe, card_compl, nv, size]
  obtain ⟨e, f, ne, I, three, hit, avoid⟩ := L.independent_three cols rows ⟨a, ha⟩
  let X := O \ I.image Subtype.val
  have sub : X ⊆ O := sdiff_subset
  have inc : I.image Subtype.val ⊆ O := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact y.property
  have five : X.card = 5 := by
    unfold X
    rw [card_sdiff_of_subset inc, card_image_of_injective _ Subtype.val_injective, three, size]
  have he := mem_compl.mp e.property
  have hf := mem_compl.mp f.property
  have ef : e.val ≠ f.val := fun h => ne (Subtype.ext h)
  refine ⟨insert e.val (insert f.val X), ?_,
    F.regular_weight nv nc size reg ne (corr e f ne) three avoid, ?_, ?_⟩
  · have miss : e.val ∉ insert f.val X :=
      fun h => he (sub ((mem_insert.mp h).resolve_left ef))
    rw [card_insert_of_notMem miss, card_insert_of_notMem (fun h => hf (sub h)), five]
  · rw [insert_sdiff_of_notMem _ he, insert_sdiff_of_notMem _ hf,
      sdiff_eq_empty_iff_subset.mpr sub]
    exact card_pair ef
  intro h
  rcases mem_insert.mp h with eq | h
  · exact he (eq ▸ ha)
  rcases mem_insert.mp h with eq | h
  · exact hf (eq ▸ ha)
  exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨⟨a, ha⟩, hit, rfl⟩)

end WildFour.Factorization
