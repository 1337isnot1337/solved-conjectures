import WildRedrawLoss

/-!
# Mixed pairs of colours at the root

For one redrawn colour d, send a retained partner a on a root square
to the root mate of a, an endpoint of an unchanged edge of d.
For a root hexagon use the old colour of that edge instead.
-/

namespace WildFour.Factorization.Rooted.Design.Redraw
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  (G : Factorization V C) (z : V) (S : Finset C)

def squarePartners (d : C) :=
  (univ \ S).filter fun a => G.mate d (G.mate a z) = G.mate a (G.mate d z)

def hexPartners (d : C) :=
  (univ \ S).filter fun a =>
    G.mate d (G.mate a (G.mate d z)) = G.mate a (G.mate d (G.mate a z))

variable {F G : Factorization V C} {z : V} {S : Finset C} (h : FromSteiner F G z S)
include h

/-- In the old system all colour pairs give a square at z. -/
theorem FromSteiner.comm (a d : C) : F.mate d (F.mate a z) = F.mate a (F.mate d z) := by
  by_cases e : d = a
  · rw [e]
  let P : Finset V := {F.mate d z, F.mate a z}
  have hp : P ∈ (pool z).powersetCard 2 := mem_powersetCard.mpr
    ⟨by simp [P,pool,insert_subset_iff,F.ne],card_pair ((F.colour_mate_inj z).ne e)⟩
  obtain ⟨T,eq⟩ := card_eq_one.mp ((steiner_iff F z h.size).mp h.old P hp)
  have t : T ∈ through F z P := by rw [eq]; simp
  obtain ⟨ht,sub⟩ := mem_filter.mp t
  refine (square_iff F z e).mpr ⟨T,⟨ht,h.full ht (sub (mem_insert_self ..)),
    h.full ht (sub (by simp [P]))⟩,?_⟩
  rintro X ⟨hx,b,c⟩
  have q := (mem_filter.mp hx).1
  have x : X ∈ through F z P := mem_filter.mpr ⟨hx,insert_subset (mate_mem F z q b)
    (singleton_subset_iff.mpr (mate_mem F z q c))⟩
  rwa [eq,mem_singleton] at x

theorem FromSteiner.square_bound {d : C} (hd : d ∈ S) :
    (squarePartners G z S d).card ≤ (kept F G z d).card := by
  refine card_le_card_of_injOn (fun a => F.mate a z) ?_ (F.colour_mate_inj z).injOn
  intro a ha
  obtain ⟨ua,eq⟩ := mem_filter.mp ha
  have out := (mem_sdiff.mp ua).2
  have ne : a ≠ d := fun e => out (e.symm ▸ hd)
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨(F.colour_mate_inj z).ne ne,
    mem_erase.mpr ⟨F.ne _ _,mem_univ _⟩⟩,?_⟩
  rw [h.keep a out,h.names d] at eq
  exact eq.trans (h.comm a d).symm

theorem FromSteiner.mixed_squares :
    (∑ d ∈ S, (squarePartners G z S d).card) ≤ 2 * unchanged F G z S := by
  rw [← endpoints F G z S h.names]
  exact sum_le_sum fun _ hd => h.square_bound hd

/-- The old colour c on the redrawn edge at a belongs to S and
differs from d. Its root mate is the vertex opposite the root. -/
theorem FromSteiner.hex_opposite {d a : C} (hd : d ∈ S) (ha : a ∈ hexPartners G z S d) :
    let c := F.colour (F.mate a z) (G.mate d (F.mate a z))
    c ∈ S.erase d ∧ G.mate d (G.mate a (G.mate d z)) = F.mate c z := by
  obtain ⟨ua,eq⟩ := mem_filter.mp ha
  have out := (mem_sdiff.mp ua).2
  let c := F.colour (F.mate a z) (G.mate d (F.mate a z))
  have edge : F.mate c (F.mate a z) = G.mate d (F.mate a z) :=
    (F.edge c _ _ (G.ne d _).symm).mp rfl
  have middle : G.mate d (G.mate a (G.mate d z)) = F.mate c z := by
    rw [eq,h.keep a out,← edge,h.comm a c,F.invol]
  refine ⟨mem_erase.mpr ⟨?_,?_⟩,middle⟩
  · intro e
    change c = d at e
    rw [e,← h.names d] at middle
    have atRoot := G.mate_inj d middle
    have ne : d ≠ a := fun e => out (e ▸ hd)
    exact (G.colour_mate_inj z).ne ne ((G.invol a (G.mate d z)).symm.trans
      (congrArg (G.mate a) atRoot))
  · by_contra no
    change c ∉ S at no
    rw [← h.keep c no] at edge
    exact no ((G.colour_mate_inj _ edge).symm ▸ hd)

/-- For a fixed redrawn matching, the opposite point recovers the
retained colour by following the three-step path back to the root. -/
theorem FromSteiner.hex_bound {d : C} (hd : d ∈ S) :
    (hexPartners G z S d).card ≤ S.card - 1 := by
  rw [← card_erase_of_mem hd]
  refine card_le_card_of_injOn (fun a => F.colour (F.mate a z) (G.mate d (F.mate a z)))
    (fun _ ha => (h.hex_opposite hd ha).1) ?_
  intro a ha b hb e
  exact G.colour_mate_inj (G.mate d z) (G.mate_inj d (((h.hex_opposite hd ha).2.trans
    (congrArg (fun c => F.mate c z) e)).trans (h.hex_opposite hd hb).2.symm))

theorem FromSteiner.mixed_hexagons :
    (∑ d ∈ S, (hexPartners G z S d).card) ≤ S.card * (S.card - 1) :=
  (sum_le_sum (s := S) fun _ hd => h.hex_bound hd).trans_eq (sum_const_nat fun _ _ => rfl)

end WildFour.Factorization.Rooted.Design.Redraw
