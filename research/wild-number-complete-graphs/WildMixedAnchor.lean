import WildMixedData

/-!
# A passing quartet from the local test

If no quartet works, actual colours give a simultaneous set of disjoint
blocking resources for both red neighbours. A regular coincidence uses
one edge at each of the two red points. The other possible obstruction
uses two blue incidences of the same exceptional matching.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C]
  {F : Factorization V C} {R : Finset V} {z a b c : V} {test : PriceTest}

omit [DecidableEq C] in
theorem row_plain (ha : a ∈ R) (hb : b ∉ R) :
    (F.mixedRow R z).plain a b ↔ F.colour a b ∉ F.mixedTeam R := by
  have ne : a ≠ b := fun e => hb (e ▸ ha)
  constructor
  · intro plain hi
    have edge := colour_edge (F := F) ne
    exact plain _ ((row_red ha).mpr ⟨hi, edge.symm ▸ hb⟩) edge
  · intro reg i hi e
    exact reg (((F.edge i a b ne).mpr e).symm ▸ ((row_red ha).mp hi).1)

/-- Both edges from the first red point in the triple to the chosen
blue points have regular crossing colours. -/
structure MixedAnchor (F : Factorization V C) (R : Finset V) (z a b c : V) : Prop
    extends F.TeamQuartet R z a b c where
  ac : F.colour a c ∈ F.acrossTeam R

/-- Applying the local exclusion to the actual marked blue points
gives a quartet in an order that passes the price test. -/
theorem MiddleTeams.anchor (h : F.MiddleTeams R) (nv : Fintype.card V = 16)
    (hz : z ∈ R) (select : MixedRow.Selection V C test) :
    ∃ a b c, F.MixedAnchor R z a b c ∧
      (F.mixedRow R z).passes test (F.colour z a) b c := by
  by_contra fail
  have valid := h.valid nv hz
  apply select (F.mixedRow R z) valid valid.sizes
  intro f hf
  obtain ⟨mixed, ha⟩ := (row_choice hz).mp hf
  let a := F.mate f z
  let reg (b c : V) := b ∉ R ∧ c ∉ R ∧ F.colour z b = F.colour a c
  refine ⟨reg, (fun i b c => F.mate i b = c), ?_, ?_, ?_, ?_, ?_⟩
  · intro b c c' u v
    exact F.colour_inj (fun e => u.2.1 (e ▸ ha)) (fun e => v.2.1 (e ▸ ha))
      (u.2.2.symm.trans v.2.2)
  · intro b b' c u v
    exact F.colour_inj (fun e => u.1 (e ▸ hz)) (fun e => v.1 (e ▸ hz))
      (u.2.2.trans v.2.2.symm)
  · rintro i b _ rfl
    exact F.invol i b
  · exact fun _ _ _ _ e e' => e.symm.trans e'
  intro b hb c hc ne pb pc pass
  have blue : b ∉ R := mem_compl.mp hb
  have last : c ∉ R := mem_compl.mp hc
  have ab : F.colour a b ∈ F.acrossTeam R :=
    across_colour h.size ha blue ((row_plain ha blue).mp pb)
  have ac : F.colour a c ∈ F.acrossTeam R :=
    across_colour h.size ha last ((row_plain ha last).mp pc)
  by_cases exc : F.colour b c ∈ F.mixedTeam R
  · refine Or.inr (Or.inr ⟨_, exc, ?_, ?_, colour_edge ne⟩)
    · intro e
      have wrong := ((row_blue blue).mp e).2
      rw [colour_edge ne] at wrong
      exact last wrong
    · intro e
      have wrong := ((row_blue last).mp e).2
      rw [F.symm b c, colour_edge ne.symm] at wrong
      exact blue wrong
  by_cases other : F.colour z b = F.colour a c
  · refine Or.inl ⟨(row_plain hz blue).mpr ?_, blue, last, other⟩
    exact fun e => mixed_ne_across e ac other
  by_cases diag : F.colour z c = F.colour a b
  · refine Or.inr (Or.inl ⟨(row_plain hz last).mpr ?_, last, blue, diag⟩)
    exact fun e => mixed_ne_across e ab diag
  obtain ⟨_, same, swap⟩ := F.team_swap nv h.size
  have bc : F.colour b c ∈ F.insideTeam R := by
    rw [← same]
    exact inside_colour (mem_compl.mpr blue) (mem_compl.mpr last) ne (by rw [swap]; exact exc)
  have za : F.colour z a = f := F.mate_colour f z
  exact (fail ⟨a, b, c, ⟨⟨hz, ha, blue, last, (F.ne f z).symm, ne, za.symm ▸ mixed,
    bc, ab, diag, other⟩, ac⟩, by rw [za]; exact pass⟩).elim

end WildFour.Factorization
