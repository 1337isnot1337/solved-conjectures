import WildSevenCore
import WildSevenTests

/-!
# Conditional reduction to seven winning deletions

The same cut condition as in WildSix defines a winning deletion. The
older inputs are the three-winner guarantee for a rich six-set and the
three seven-set tests. TenTests records the three new external exclusions.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C]
  (F : Factorization V C)

/-- Under the stated inputs, any ten vertices contain a winning deletion. -/
theorem winner_of_ten (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (tests : F.SevenTests F.Winning) (checks : F.TenTests)
    {O : Finset V} (size : O.card = 10) : ∃ x ∈ O, F.Winning x := by
  by_contra none
  have start := F.ten_initial nc rich tests size (fun x hx win => none ⟨x, hx, win⟩)
  have six := F.ordinary_three nv nc checks start
  have one := F.one_exception_seven nv nc checks start six
  have tight := F.three_of_ten nv nc size six one
  have nine := F.ordinary_nine nv nc checks start six one
  have eq : F.TightEquality O := F.tight_extensions nv size nine one
  obtain ⟨B, sub, sz, wt, best⟩ := F.most_tight size eq tight
  have table : F.WeightTable O 9 18 33 := F.weight_table nc (by decide) nine one
  exact checks.nine O start six table eq B sub sz wt best
    (F.nine_pivots nv size table.eight sub sz wt)

/-- Seven distinct winning deletions. The ten wild edges may be
chosen separately for each deleted vertex. -/
theorem seven_winning_deletions (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (tests : F.SevenTests F.Winning) (checks : F.TenTests) :
    ∃ D : Finset V, D.card = 7 ∧ ∀ x ∈ D, F.Winning x := by
  classical
  let winners := univ.filter F.Winning
  have many : 7 ≤ winners.card := by
    by_contra few
    have enough : 10 ≤ winnersᶜ.card := by rw [card_compl, nv]; omega
    obtain ⟨O, sub, size⟩ := exists_subset_card_eq enough
    obtain ⟨x, hx, win⟩ := F.winner_of_ten nv nc rich tests checks size
    exact mem_compl.mp (sub hx) (mem_filter.mpr ⟨mem_univ _, win⟩)
  obtain ⟨D, sub, size⟩ := exists_subset_card_eq many
  exact ⟨D, size, fun _ h => (mem_filter.mp (sub h)).2⟩

end WildFour.Factorization
