import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-! # The misère domination game on a finite simple graph

The state is the finite set `U` of still-undominated vertices.  A move chooses a vertex `v`
whose closed neighbourhood meets `U` (so it dominates at least one new vertex); the new state
is `U \ N[v]`.  The game ends when no move is available, and under the misère convention the
player who made the last move loses, i.e. a player who has no move wins. -/

namespace MisereDominationGame

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- Closed neighbourhood `N[v]` of a vertex. -/
noncomputable def closedNbhd (G : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun w => w = v ∨ G.Adj v w)

theorem mem_closedNbhd (G : SimpleGraph V) (v w : V) :
    w ∈ closedNbhd G v ↔ w = v ∨ G.Adj v w := by
  classical
  simp [closedNbhd]

omit [Fintype V] in
theorem card_sdiff_lt {N U : Finset V} (h : (N ∩ U).Nonempty) : (U \ N).card < U.card := by
  apply Finset.card_lt_card
  refine ⟨Finset.sdiff_subset, fun hs => ?_⟩
  obtain ⟨x, hx⟩ := h
  rw [Finset.mem_inter] at hx
  have := hs hx.2
  simp [hx.1] at this

/-- `MoverWins G U`: in the misère domination game on `G` with undominated set `U`, the player
about to move has a winning strategy (the player making the last move loses). -/
noncomputable def MoverWins (G : SimpleGraph V) (U : Finset V) : Prop :=
  (∀ v, ¬ (closedNbhd G v ∩ U).Nonempty) ∨
  ∃ v, ∃ _ : (closedNbhd G v ∩ U).Nonempty, ¬ MoverWins G (U \ closedNbhd G v)
termination_by U.card
decreasing_by exact card_sdiff_lt (by assumption)

theorem moverWins_eq (G : SimpleGraph V) (U : Finset V) : MoverWins G U ↔
    ((∀ v, ¬ (closedNbhd G v ∩ U).Nonempty) ∨
      ∃ v, (closedNbhd G v ∩ U).Nonempty ∧ ¬ MoverWins G (U \ closedNbhd G v)) := by
  rw [MoverWins]
  simp only [exists_prop]

/-- A vertex in `U` always has a legal move at it. -/
theorem legal_self (G : SimpleGraph V) {U : Finset V} {u : V} (hu : u ∈ U) :
    (closedNbhd G u ∩ U).Nonempty :=
  ⟨u, Finset.mem_inter.2 ⟨(mem_closedNbhd G u u).2 (Or.inl rfl), hu⟩⟩

/-- Transfer principle: a predicate `Φ` (meaning "the player to move loses") on an invariant
family `R` of states that satisfies the misère recursion computes the outcome. -/
theorem bisim (G : SimpleGraph V) (R Φ : Finset V → Prop)
    (h1 : ∀ U, R U → Φ U → ∀ v, (closedNbhd G v ∩ U).Nonempty →
      R (U \ closedNbhd G v) ∧ ¬ Φ (U \ closedNbhd G v))
    (h2 : ∀ U, R U → Φ U → ∃ v, (closedNbhd G v ∩ U).Nonempty)
    (h3 : ∀ U, R U → ¬ Φ U → (∃ v, (closedNbhd G v ∩ U).Nonempty) →
      ∃ v, (closedNbhd G v ∩ U).Nonempty ∧ R (U \ closedNbhd G v) ∧ Φ (U \ closedNbhd G v)) :
    ∀ U, R U → (MoverWins G U ↔ ¬ Φ U) := by
  intro U
  induction hc : U.card using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    intro hR
    subst hc
    rw [moverWins_eq]
    by_cases hΦ : Φ U
    · simp only [hΦ, not_true_eq_false, iff_false, not_or, not_forall, not_not, not_exists,
        not_and]
      refine ⟨h2 U hR hΦ, fun v hv => ?_⟩
      obtain ⟨hR', hΦ'⟩ := h1 U hR hΦ v hv
      exact (ih _ (card_sdiff_lt hv) _ rfl hR').2 hΦ'
    · simp only [hΦ, not_false_eq_true, iff_true]
      by_cases hex : ∃ v, (closedNbhd G v ∩ U).Nonempty
      · obtain ⟨v, hv, hR', hΦ'⟩ := h3 U hR hΦ hex
        refine Or.inr ⟨v, hv, fun hw => ?_⟩
        exact ((ih _ (card_sdiff_lt hv) _ rfl hR').1 hw) hΦ'
      · exact Or.inl (fun v hv => hex ⟨v, hv⟩)

/-- Outcomes are invariant under an isomorphism of graphs (given as an equivalence carrying
closed neighbourhoods to closed neighbourhoods). -/
theorem moverWins_map {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph V)
    (G' : SimpleGraph W) (e : V ≃ W)
    (he : ∀ v, (closedNbhd G v).map e.toEmbedding = closedNbhd G' (e v)) :
    ∀ U : Finset V, MoverWins G U ↔ MoverWins G' (U.map e.toEmbedding) := by
  intro U
  induction hc : U.card using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    subst hc
    have hleg : ∀ v, (closedNbhd G' (e v) ∩ U.map e.toEmbedding).Nonempty ↔
        (closedNbhd G v ∩ U).Nonempty := by
      intro v; rw [← he, ← Finset.map_inter, Finset.map_nonempty]
    have hsd : ∀ v, U.map e.toEmbedding \ closedNbhd G' (e v) =
        (U \ closedNbhd G v).map e.toEmbedding := by
      intro v; rw [← he, Finset.map_sdiff]
    rw [moverWins_eq, moverWins_eq]
    constructor
    · rintro (h | ⟨v, hv, hw⟩)
      · left; intro w hw
        have := (hleg (e.symm w)).1; simp only [Equiv.apply_symm_apply] at this
        exact h _ (this hw)
      · right; refine ⟨e v, (hleg v).2 hv, ?_⟩
        rw [hsd, ← ih _ (card_sdiff_lt hv) _ rfl]; exact hw
    · rintro (h | ⟨w, hv, hw⟩)
      · left; intro v hv; exact h (e v) ((hleg v).2 hv)
      · right
        obtain ⟨v, rfl⟩ := e.surjective w
        refine ⟨v, (hleg v).1 hv, ?_⟩
        rw [hsd, ← ih _ (card_sdiff_lt ((hleg v).1 hv)) _ rfl] at hw; exact hw

/-- Two graphs whose closed neighbourhoods agree inside `U₀` have the same outcomes on all
subsets of `U₀`. -/
theorem moverWins_congr (G G' : SimpleGraph V) (U₀ : Finset V)
    (h : ∀ v, closedNbhd G v ∩ U₀ = closedNbhd G' v ∩ U₀) :
    ∀ U ⊆ U₀, (MoverWins G U ↔ MoverWins G' U) := by
  intro U
  induction hc : U.card using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    intro hU
    subst hc
    have hN : ∀ v, closedNbhd G v ∩ U = closedNbhd G' v ∩ U := by
      intro v
      rw [← Finset.inter_eq_right.2 hU, ← Finset.inter_assoc, h, Finset.inter_assoc]
    have hS : ∀ v, U \ closedNbhd G v = U \ closedNbhd G' v := by
      intro v; ext x
      have := congrArg (x ∈ ·) (hN v)
      simp only [Finset.mem_inter, eq_iff_iff] at this
      simp only [Finset.mem_sdiff]; tauto
    rw [moverWins_eq, moverWins_eq]
    simp only [hN, hS]
    constructor
    · rintro (h | ⟨v, hv, hw⟩)
      · exact Or.inl h
      · refine Or.inr ⟨v, hv, ?_⟩
        rwa [← ih _ (card_sdiff_lt hv) _ rfl ((Finset.sdiff_subset).trans hU)]
    · rintro (h | ⟨v, hv, hw⟩)
      · exact Or.inl h
      · refine Or.inr ⟨v, hv, ?_⟩
        rwa [ih _ (card_sdiff_lt hv) _ rfl ((Finset.sdiff_subset).trans hU)]

end MisereDominationGame
