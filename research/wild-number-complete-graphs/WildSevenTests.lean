import WildSevenOne
import WildSevenPivots

/-!
# Three finite exclusions on a ten-set

The hypotheses are consequences of the written reductions and finite
searches. They are stated for actual vertex sets of a single factorization.
The enumeration, canonical forms, split tests and search code are external.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] (F : Factorization V C)

/-- The six-subsets of weight three. Applied to an ordinary base only. -/
def tightSix (B : Finset V) : Finset (Finset V) :=
  (B.powersetCard 6).filter fun S => (F.collisions S).card = 3

def MostTight (O B : Finset V) : Prop :=
  (F.tightSix B).Nonempty ∧
    ∀ A ⊆ O, A.card = 7 → (F.tightSix A).card ≤ (F.tightSix B).card

def TightEquality (O : Finset V) : Prop :=
  ∀ S ⊆ O, S.card = 6 → (F.collisions S).card = 3 →
    ∀ x ∉ S, (F.collisions (insert x S)).card = if x ∈ O then 9 else 7

def OrdinaryThree (O : Finset V) : Prop :=
  ∀ S ⊆ O, S.card = 6 → 3 ≤ (F.collisions S).card

variable {O : Finset V}

/-- Maximize over all ordinary seven-sets. There is at least one
tight six-subset in the maximizing base, so equality forces weight nine. -/
theorem most_tight (size : O.card = 10) (eq : F.TightEquality O)
    (existsTight : ∃ S ⊆ O, S.card = 6 ∧ (F.collisions S).card = 3) :
    ∃ B ⊆ O, B.card = 7 ∧ (F.collisions B).card = 9 ∧ F.MostTight O B := by
  obtain ⟨S, sub, sz, weight⟩ := existsTight
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (O \ S).card by
    rw [card_sdiff_of_subset sub, size, sz]; decide)
  obtain ⟨xo, out⟩ := mem_sdiff.mp hx
  have base : insert x S ∈ O.powersetCard 7 := mem_powersetCard.mpr
    ⟨insert_subset xo sub, by rw [card_insert_of_notMem out, sz]⟩
  have pos : 0 < (F.tightSix (insert x S)).card := card_pos.mpr
    ⟨S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_insert x S, sz⟩, weight⟩⟩
  obtain ⟨B, mem, best⟩ := exists_max_image (O.powersetCard 7) (fun U => (F.tightSix U).card)
    ⟨_, base⟩
  obtain ⟨bo, card⟩ := mem_powersetCard.mp mem
  have nonempty := card_pos.mp (lt_of_lt_of_le pos (best _ base))
  refine ⟨B, bo, card, ?_, nonempty, fun A ao sizeA =>
    best A (mem_powersetCard.mpr ⟨ao, sizeA⟩)⟩
  obtain ⟨T, hT⟩ := nonempty
  obtain ⟨ht, wt⟩ := mem_filter.mp hT
  obtain ⟨tb, st⟩ := mem_powersetCard.mp ht
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (B \ T).card by
    rw [card_sdiff_of_subset tb, card, st]; decide)
  obtain ⟨yb, yt⟩ := mem_sdiff.mp hy
  have ins : insert y T = B := eq_of_subset_of_card_le (insert_subset yb tb)
    (by rw [card_insert_of_notMem yt, card, st])
  have value := eq T (tb.trans bo) st wt y yt
  rwa [ins, ite_eq_left (bo yb)] at value

variable [Fintype V] [DecidableEq C]

/-- Each field excludes one configuration. The first field distinguishes
the initial case d = 2 from the subsequent search with the stronger global
six-set lower bound. The last field uses the maximum over all ordinary
seven-sets and equality for every tight six-set. -/
structure TenTests : Prop where
  one6 : ∀ O : Finset V, F.TenInitial O →
    ∀ S ⊆ O, S.card = 6 → ∀ p ∉ O, (F.collisions (insert p S)).card = 6 →
    ((F.collisions S).card = 2 ∨ (3 ≤ (F.collisions S).card ∧ F.OrdinaryThree O)) →
    F.OneBase O (insert p S) → False
  seven8 : ∀ O : Finset V, F.TenInitial O → F.OrdinaryThree O → F.WeightTable O 8 16 30 →
    ∀ B ⊆ O, B.card = 7 → (F.collisions B).card = 8 → F.EightPivots O B → False
  nine : ∀ O : Finset V, F.TenInitial O → F.OrdinaryThree O → F.WeightTable O 9 18 33 →
    F.TightEquality O → ∀ B ⊆ O, B.card = 7 → (F.collisions B).card = 9 →
    F.MostTight O B → F.NinePivots O B → False

private theorem exceptional_lower (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (checks : F.TenTests) (start : F.TenInitial O) {S : Finset V}
    (sub : S ⊆ O) (sz : S.card = 6)
    (phase : (F.collisions S).card = 2 ∨ (3 ≤ (F.collisions S).card ∧ F.OrdinaryThree O)) :
    ∀ x ∉ O, 7 ≤ (F.collisions (insert x S)).card := by
  intro x hx
  have size : (insert x S).card = 7 := by
    rw [card_insert_of_notMem (fun h => hx (sub h)), sz]
  have exc : (insert x S \ O).card = 1 := by
    rw [insert_sdiff_of_notMem _ hx, sdiff_eq_empty_iff_subset.mpr sub,
      insert_empty_eq, card_singleton]
  have lower := F.seven_minimum nc size
  by_contra small
  have weight : (F.collisions (insert x S)).card = 6 := by omega
  exact checks.one6 _ start _ sub sz x hx weight phase (F.one_base nv nc start size exc weight)

/-- First use only the d = 2 part of the first search. Four extensions
of weight at least eight and six of weight at least seven cannot have
total weight 72. -/
theorem ordinary_three (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (checks : F.TenTests) (start : F.TenInitial O) : F.OrdinaryThree O := by
  intro S sub sz
  have lower := (start.six _ sz (by rw [sdiff_eq_empty_iff_subset.mpr sub, card_empty]; decide)).2
  by_contra small
  have exc := F.exceptional_lower nv nc checks start sub sz (Or.inl (by omega))
  have := F.six_average nv start.size start.seven sub sz exc
  omega

/-- Now the stronger branch of the first search applies to all ordinary
six-sets. -/
theorem one_exception_seven (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (checks : F.TenTests) (start : F.TenInitial O) (six : F.OrdinaryThree O) :
    ∀ S ⊆ O, S.card = 6 → ∀ x ∉ O, 7 ≤ (F.collisions (insert x S)).card :=
  fun _ sub sz => F.exceptional_lower nv nc checks start sub sz (Or.inr ⟨six _ sub sz, six⟩)

theorem ordinary_nine (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (checks : F.TenTests) (start : F.TenInitial O) (six : F.OrdinaryThree O)
    (one : ∀ S ⊆ O, S.card = 6 → ∀ x ∉ O, 7 ≤ (F.collisions (insert x S)).card) :
    ∀ B ⊆ O, B.card = 7 → 9 ≤ (F.collisions B).card := by
  have table : F.WeightTable O 8 16 30 := F.weight_table nc (by decide) start.seven one
  intro B sub size
  have lo := start.seven B sub size
  by_contra small
  have wt : (F.collisions B).card = 8 := by omega
  exact checks.seven8 O start six table B sub size wt
    (F.eight_pivots nv start.size table.eight sub size wt)

end WildFour.Factorization
