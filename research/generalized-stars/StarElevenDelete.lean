import StarElevenBase

/-!
# Deletion for families of four-sets

Trim the host to the triples of the current family at each step.
Only families on six or more points without a removable set need a
separate upper bound.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {E H : Finset (Finset A)}
    {V : Finset A}

/-- Passing to the triples used by a subfamily preserves the degree cap. -/
theorem trim (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 11)
    (sub : E ⊆ cliques H 2 4) (inside : ∀ F ∈ E, F ⊆ V) :
    Setup E (E.biUnion (powersetCard 3)) V := by
  refine ⟨fun F h => cliques_uniform H 2 4 F (sub h), inside, rfl, ?_⟩
  intro P hp
  refine le_trans (card_le_card ?_) (degree P hp)
  intro T ht
  obtain ⟨mem, pt⟩ := mem_filter.mp ht
  obtain ⟨F, hf, tf⟩ := mem_biUnion.mp mem
  exact mem_filter.mpr ⟨(mem_filter.mp (sub hf)).2 tf, pt⟩

/-- Removing six points takes exactly fifteen units off the target. -/
theorem delete_bound (s : Setup E H V)
    (stopped : ∀ {D G : Finset (Finset A)} {W : Finset A}, Setup D G W →
      6 ≤ W.card → ¬ Removable D W → D.card ≤ rounded W.card 6 4) :
    E.card ≤ rounded V.card 6 4 := by
  induction V using Finset.strongInductionOn generalizing E H with
  | _ V ih =>
    by_cases size : 6 ≤ V.card
    · by_cases step : Removable E V
      · obtain ⟨C, sub, six, few⟩ := step
        let D := E.filter fun T => Disjoint T C
        have less : D ⊆ E := filter_subset _ _
        have inside (F) (hf : F ∈ D) : F ⊆ V \ C :=
          subset_sdiff.mpr ⟨s.inside F (less hf), (mem_filter.mp hf).2⟩
        have strict : V \ C ⊂ V := by
          obtain ⟨x, hx⟩ := card_pos.mp (show 0 < C.card by omega)
          exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (sub hx))).2 hx⟩
        have bound := ih _ strict (trim s.degree (less.trans s.sub) inside)
        have drop := rounded_step (n := (V \ C).card) (r := 4) (k := 6) six.le
          (by decide) (by decide)
        rw [card_sdiff_add_card_eq_card sub, six, show Nat.choose 6 4 = 15 by decide] at drop
        have parts := card_filter_add_card_filter_not (s := E) (fun F => Disjoint F C)
        rw [← parts, Nat.add_comm]
        exact (Nat.add_le_add few bound).trans drop
      exact stopped s size step
    have inc : E ⊆ V.powersetCard 4 := fun F hf =>
      mem_powersetCard.mpr ⟨s.inside F hf, s.uniform F hf⟩
    have bound := card_le_card inc
    rw [card_powersetCard] at bound
    simpa only [rounded, Nat.div_eq_of_lt (Nat.lt_of_not_ge size), Nat.zero_mul,
      Nat.mod_eq_of_lt (Nat.lt_of_not_ge size), zero_add] using bound

end Stars.Eleven
