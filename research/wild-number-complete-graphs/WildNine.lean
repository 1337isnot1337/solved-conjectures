import WildNineSix
import WildNineParity
import WildNineOneSeven
import WildRegular

/-!
# Conditional reduction to nine winning deletions

Take eight proposed vertices. If all eight lose, local results force
lower bounds on seven-sets with up to two exceptions. The parity
argument then forces a balanced split with no mixed colour. Such a
split contains a seven-set of weight six with two exceptions.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
  (F : Factorization V C)

variable {O : Finset V}

omit [Fintype C] in
private theorem no_three (losing : ∀ x ∈ O, ¬ F.Winning x) {S : Finset V}
    (few : (S \ O).card ≤ 2) (three : ∃ D ⊆ S, D.card = 3 ∧ ∀ x ∈ D, F.Winning x) :
    False := by
  obtain ⟨D, sub, size, wins⟩ := three
  have inc : D ⊆ S \ O := fun x hx => mem_sdiff.mpr
    ⟨sub hx, fun h => losing x h (wins x hx)⟩
  have := card_le_card inc
  omega

variable [DecidableEq C]

/-- Three winners in a rich six-set or in a seven-set of weight six
would include a proposed vertex. The earlier seven-set tests give the
stronger bound of eight inside O. -/
private theorem initial_weights (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (rainbow : F.RainbowFour F.Winning)
    (tests : F.SevenTests F.Winning) (six : F.SixCandidateTest 5)
    (losing : ∀ x ∈ O, ¬ F.Winning x) :
    (∀ S : Finset V, S.card = 6 → (S \ O).card ≤ 2 →
      2 ≤ (F.missing S).card ∧ 2 ≤ (F.collisions S).card) ∧
    (∀ S ⊆ O, S.card = 7 → 8 ≤ (F.collisions S).card) ∧
    (∀ S : Finset V, S.card = 7 → (S \ O).card ≤ 2 → 7 ≤ (F.collisions S).card) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S sz few
    have missing : 2 ≤ (F.missing S).card := by
      by_contra small
      exact F.no_three losing few (rich S sz (by omega))
    refine ⟨missing, ?_⟩
    by_cases core : F.Core S
    · rw [F.collisions_eq_doubles core.2.1, core.2.2]
    exact le_trans (by decide) (F.six_without_core nc sz missing core)
  · intro S sub sz
    by_contra small
    obtain ⟨x, hx, win⟩ := F.winner_of_seven nc (F.rich_six_of_three rich) tests sz (by omega)
    exact losing x (sub hx) win
  intro S sz few
  have lower := F.seven_minimum nc sz
  by_contra small
  exact F.no_three losing few (F.many_at_weight_six nv nc rich rainbow six sz (by omega))

/-- Under the stated local inputs, any eight vertices contain a winner. -/
theorem winner_of_eight (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (rainbow : F.RainbowFour F.Winning)
    (tests : F.SevenTests F.Winning) (six : F.SixCandidateTest 5)
    (one : F.OneSevenTest) (size : O.card = 8) :
    ∃ x ∈ O, F.Winning x := by
  by_contra none
  have losing (x) (hx : x ∈ O) (win : F.Winning x) := none ⟨x, hx, win⟩
  obtain ⟨small, ordinary, low⟩ := F.initial_weights nv nc rich rainbow tests six losing
  have single := F.one_seven nv nc one size losing small ordinary low
  have strong (S : Finset V) (sz : S.card = 7) (few : (S \ O).card ≤ 1) :
      8 ≤ (F.collisions S).card := by
    rcases Nat.eq_zero_or_pos (S \ O).card with eq | pos
    · exact ordinary S (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp eq)) sz
    exact single S sz (by omega)
  have split := F.nine_regular nv nc size strong fun S sz eq => low S sz (by omega)
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < O.card by omega)
  obtain ⟨B, sz, wt, two, _⟩ := F.regular_six nv nc size split hx
  have := low B sz two.le
  omega

/-- Nine distinct winning deletions. The ten wild edges may be chosen
separately for each deleted vertex. -/
theorem nine_winning_deletions (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (rainbow : F.RainbowFour F.Winning)
    (tests : F.SevenTests F.Winning) (six : F.SixCandidateTest 5)
    (one : F.OneSevenTest) :
    ∃ D : Finset V, D.card = 9 ∧ ∀ x ∈ D, F.Winning x := by
  classical
  let winners := univ.filter F.Winning
  have many : 9 ≤ winners.card := by
    by_contra few
    have enough : 8 ≤ winnersᶜ.card := by rw [card_compl, nv]; omega
    obtain ⟨O, sub, size⟩ := exists_subset_card_eq enough
    obtain ⟨x, hx, win⟩ := F.winner_of_eight nv nc rich rainbow tests six one size
    exact mem_compl.mp (sub hx) (mem_filter.mpr ⟨mem_univ _, win⟩)
  obtain ⟨D, sub, size⟩ := exists_subset_card_eq many
  exact ⟨D, size, fun _ h => (mem_filter.mp (sub h)).2⟩

end WildFour.Factorization
