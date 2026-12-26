import WildEightOne
import WildEightHeavy
import WildEightLight
import WildEightPivots
import WildEightCapacity

/-!
# Conditional reduction to eight winning deletions

Use the same cut condition as WildSix. The three new external inputs
concern a base with one exception, high weights on every six-subset,
and a minimum-weight seven-set with its exterior stars. The last input
covers both possible minimum weights.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C]
  (F : Factorization V C)

/-- The final finite exclusions for weights eight and nine.
The tie-break on the number of tight six-subsets and the two-unit
extension budget are required only at weight nine. -/
def NineSpokeTest : Prop :=
  ∀ O : Finset V, F.NineInitial O → F.OrdinaryThree O →
    ∀ w : ℕ, (w = 8 ∨ w = 9) → F.WeightTable O w (2*w) (if w = 8 then 30 else 33) →
    (w = 9 → F.NineCredits O) →
    ∀ B ⊆ O, B.card = 7 → (F.collisions B).card = w → F.NineBest O B w →
      F.NineSpokes O B w → F.NineCapacity B → False

/-- Conditional on the cited inputs, every nine vertices contain
at least one winning deletion. -/
theorem winner_of_nine (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (tests : F.SevenTests F.Winning)
    (one6 : F.NineOneCheck) (heavy : F.NineHeavyTest) (spokes : F.NineSpokeTest)
    {O : Finset V} (size : O.card = 9) : ∃ x ∈ O, F.Winning x := by
  by_contra none
  have start := F.nine_initial nc rich tests size (fun x hx win => none ⟨x, hx, win⟩)
  have six := F.nine_ordinary_three nv nc one6 start
  have one := F.nine_one_exception_seven nv nc one6 start six
  have tight := F.nine_tight nv nc heavy start.size six one
  obtain ⟨w, hw, table, credit, B, sub, sz, wt, best⟩ :=
    F.nine_light nv nc start.size six start.seven one tight
  exact spokes O start six w hw table credit B sub sz wt best
    (F.nine_spokes nv start.size table.eight sub sz wt) (F.nine_capacity nv sz)

/-- Eight distinct winning deletions. Each deleted vertex may use
its own ten wild edges. -/
theorem eight_winning_deletions (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (tests : F.SevenTests F.Winning)
    (one6 : F.NineOneCheck) (heavy : F.NineHeavyTest) (spokes : F.NineSpokeTest) :
    ∃ D : Finset V, D.card = 8 ∧ ∀ x ∈ D, F.Winning x := by
  classical
  let winners := univ.filter F.Winning
  have many : 8 ≤ winners.card := by
    by_contra few
    have enough : 9 ≤ winnersᶜ.card := by rw [card_compl, nv]; omega
    obtain ⟨O, sub, size⟩ := exists_subset_card_eq enough
    obtain ⟨x, hx, win⟩ := F.winner_of_nine nv nc rich tests one6 heavy spokes size
    exact mem_compl.mp (sub hx) (mem_filter.mpr ⟨mem_univ _, win⟩)
  obtain ⟨D, sub, size⟩ := exists_subset_card_eq many
  exact ⟨D, size, fun _ h => (mem_filter.mp (sub h)).2⟩

end WildFour.Factorization
