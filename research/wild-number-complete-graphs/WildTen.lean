import WildNine
import WildTenOneSeven
import WildTenTwoSeven
import WildTenHigh
import WildTenEmpty
import WildTenDummy

/-!
# Conditional reduction to ten winning deletions

Suppose all seven prescribed vertices lose. The one-exception test
improves the lower bound for seven-sets with a single outside vertex.
The two-exception test and averaging then constrain all ordinary
five-sets and their extensions. The high-weight test leaves only
colours with zero or three edges among the seven vertices. In this
case there must be four exterior rows using only missing colours,
which the dummy-column argument excludes.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
    (F : Factorization V C) {O : Finset V}

/-- Under the stated local tests, every seven prescribed vertices
include a winning deletion, regardless of their collision count. -/
theorem winner_of_seven_prescribed (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (rainbow : F.RainbowFour F.Winning)
    (tests : F.SevenTests F.Winning) (six : F.SixCandidateTest 5)
    (one : F.TenOneSevenTest) (two : F.TenTwoSevenTest) (high : F.TenHighTest)
    (size : O.card = 7) : ∃ x ∈ O, F.Winning x := by
  by_contra none
  have losing (x) (hx : x ∈ O) (win : F.Winning x) := none ⟨x, hx, win⟩
  obtain ⟨small, ordinary, low⟩ := F.initial_weights nv nc rich rainbow tests six losing
  have single := F.ten_one_seven nv nc one size losing small ordinary low
  have bounds : F.TenBounds O := by
    refine ⟨size, losing, small, ?_, low⟩
    intro S sz few
    rcases Nat.eq_zero_or_pos (S \ O).card with eq | pos
    · exact ordinary S (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp eq)) sz
    exact single S sz (by omega)
  have strong := F.ten_average nv nc rainbow two bounds
  have full := F.ten_high nv nc high strong
  obtain ⟨Z, four, empty⟩ := F.ten_empty_rows nv nc strong full
  exact F.ten_rows_impossible nv nc strong full four empty

/-- Ten distinct winning deletions under the same tests. Each deleted
vertex can have its own choice of ten wild edges. -/
theorem ten_winning_deletions (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (rainbow : F.RainbowFour F.Winning)
    (tests : F.SevenTests F.Winning) (six : F.SixCandidateTest 5)
    (one : F.TenOneSevenTest) (two : F.TenTwoSevenTest) (high : F.TenHighTest) :
    ∃ D : Finset V, D.card = 10 ∧ ∀ x ∈ D, F.Winning x := by
  classical
  let winners := univ.filter F.Winning
  have many : 10 ≤ winners.card := by
    by_contra few
    have enough : 7 ≤ winnersᶜ.card := by rw [card_compl, nv]; omega
    obtain ⟨O, sub, size⟩ := exists_subset_card_eq enough
    obtain ⟨x, hx, win⟩ :=
      F.winner_of_seven_prescribed nv nc rich rainbow tests six one two high size
    exact mem_compl.mp (sub hx) (mem_filter.mpr ⟨mem_univ _, win⟩)
  obtain ⟨D, sub, size⟩ := exists_subset_card_eq many
  exact ⟨D, size, fun _ h => (mem_filter.mp (sub h)).2⟩

end WildFour.Factorization
