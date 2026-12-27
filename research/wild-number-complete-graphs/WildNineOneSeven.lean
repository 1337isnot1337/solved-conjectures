import WildEightCapacity
import WildNineBounds

/-!
# A seven-set of weight seven with one exception

First choose an ordinary six-set of weight two if one exists. All its
extensions attain their respective lower bounds. Otherwise any six-set
of weight two with one exception has an ordinary extension of weight
seven. Maximize the number of ordinary deletions of weight two among
the eligible bases. In the remaining case every deletion has weight three.

The nine exterior centres have total extension weight 140. Their deficit
below sixteen pays for the centres above sixteen, with four units left over.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
    (F : Factorization V C) {O S B : Finset V}

/-- The two units of excess over seven are shared among all extensions.
For an ordinary six-set both units are spent on ordinary extensions. -/
def OneSevenCredits (O : Finset V) : Prop :=
  ∀ S : Finset V, S.card = 6 → (S \ O).card ≤ 1 → (F.collisions S).card = 2 →
    (∑ x ∈ Sᶜ, ((F.collisions (insert x S)).card - 7)) = 2 ∧
      (S ⊆ O → ∀ x ∉ S, (F.collisions (insert x S)).card = if x ∈ O then 8 else 7)

omit [Fintype C] in
theorem one_seven_roles (nv : Fintype.card V = 16) {n : ℕ} (size : O.card = n)
    (e : ℕ) (count : (S ∩ O).card = e) :
    (Sᶜ ∩ O).card = n - e ∧ (Sᶜ \ O).card = 16 - S.card - (n - e) := by
  have eq : Sᶜ ∩ O = O \ S := by ext x; simp [and_comm]
  rw [eq, card_sdiff, count, size, card_sdiff, inter_comm O, eq, card_sdiff,
    count, size, card_compl, nv]
  exact ⟨rfl, rfl⟩

private theorem one_seven_credits (nv : Fintype.card V = 16) (size : O.card = 8)
    (ordinary : ∀ A ⊆ O, A.card = 7 → 8 ≤ (F.collisions A).card)
    (low : ∀ A : Finset V, A.card = 7 → (A \ O).card ≤ 2 → 7 ≤ (F.collisions A).card) :
    F.OneSevenCredits O := by
  intro S sz few tight
  have minimum (x : V) (hx : x ∈ Sᶜ) : 7 ≤ (F.collisions (insert x S)).card := by
    apply low _ (by rw [card_insert_of_notMem (mem_compl.mp hx), sz])
    by_cases h : x ∈ O
    · rw [insert_sdiff_of_mem _ h]
      omega
    rw [insert_sdiff_of_notMem _ h]
    exact (card_insert_le _ _).trans (by omega)
  constructor
  · rw [sum_tsub_distrib _ minimum, F.extension_six_sum nv sz, tight, sum_const,
      nsmul_eq_mul, card_compl, nv, sz]
    decide
  intro sub x hx
  have bounds (y : V) (hy : y ∈ Sᶜ) :
      (if y ∈ O then 8 else 7) ≤ (F.collisions (insert y S)).card := by
    split
    · exact ordinary _ (insert_subset (by assumption) sub)
        (by rw [card_insert_of_notMem (mem_compl.mp hy), sz])
    exact minimum y hy
  obtain ⟨a, b⟩ := one_seven_roles nv size 6 (S := S) (by rw [inter_eq_left.mpr sub, sz])
  have total : (∑ y ∈ Sᶜ, if y ∈ O then 8 else 7) =
      ∑ y ∈ Sᶜ, (F.collisions (insert y S)).card := by
    rw [sum_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, a, b, F.extension_six_sum nv sz, tight, sz]
    decide
  exact ((sum_eq_sum_iff_of_le bounds).mp total x (mem_compl.mpr hx)).symm

/-- A tight deletion keeps the single exceptional vertex. -/
def oneSevenTight (O B : Finset V) : Finset V :=
  (B ∩ O).filter fun x => (F.collisions (B.erase x)).card = 2

/-- At stage zero only bases with an ordinary six-set of weight two
compete for the maximum. Later stages allow all bases of weight seven.
The parameter m records the global six-set bound available at this stage. -/
structure OneSevenPhase (O B : Finset V) (s m : ℕ) : Prop where
  shape : (s = 0 ∧ (F.collisions (B ∩ O)).card = 2) ∨
    (s = 1 ∧ (F.oneSevenTight O B).Nonempty) ∨
    (s = 2 ∧ ∀ x ∈ B, (F.collisions (B.erase x)).card = 3)
  prior : ∀ S : Finset V, S.card = 6 → (S \ O).card < m → 3 ≤ (F.collisions S).card
  best : ∀ A : Finset V, A.card = 7 → (A \ O).card = 1 → (F.collisions A).card = 7 →
    (s = 0 → (F.collisions (A ∩ O)).card = 2) →
    (F.oneSevenTight O A).card ≤ (F.oneSevenTight O B).card

/-- For eight ordinary vertices the global bound strengthens at each stage. -/
abbrev OneSevenStage (O B : Finset V) (s : ℕ) : Prop := F.OneSevenPhase O B s s

/-- Of the ten extensions, the three ordinary ones cannot all
have weight at least eight. -/
private theorem one_seven_small (nv : Fintype.card V = 16) (size : O.card = 8)
    (low : ∀ A : Finset V, A.card = 7 → (A \ O).card ≤ 2 → 7 ≤ (F.collisions A).card)
    (sz : S.card = 6) (exc : (S \ O).card = 1) (wt : (F.collisions S).card = 2) :
    ∃ A : Finset V, A.card = 7 ∧ (A \ O).card = 1 ∧ (F.collisions A).card = 7 ∧
      (F.oneSevenTight O A).Nonempty := by
  obtain ⟨a, b⟩ := one_seven_roles nv size 5 (S := S) (by
    have := card_sdiff_add_card_inter S O
    omega)
  have lt : (∑ x ∈ Sᶜ, (F.collisions (insert x S)).card) <
      ∑ x ∈ Sᶜ, if x ∈ O then 8 else 7 := by
    rw [sum_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, a, b, F.extension_six_sum nv sz, wt, sz]
    decide
  obtain ⟨x, hx, small⟩ := exists_lt_of_sum_lt lt
  have out := mem_compl.mp hx
  have card : (insert x S).card = 7 := by rw [card_insert_of_notMem out, sz]
  by_cases h : x ∈ O
  · rw [ite_eq_left h] at small
    have one : (insert x S \ O).card = 1 := by rw [insert_sdiff_of_mem _ h, exc]
    have := low _ card (by omega)
    exact ⟨insert x S, card, one, by omega, x,
      mem_filter.mpr ⟨mem_inter.mpr ⟨mem_insert_self _ _, h⟩, by rw [erase_insert out, wt]⟩⟩
  rw [ite_eq_right h] at small
  exact (not_lt_of_ge (low _ card (by
    rw [insert_sdiff_of_notMem _ h]
    exact (card_insert_le _ _).trans (by omega))) small).elim

/-- A weight-two ordinary six-set forces an exceptional extension
of weight seven, since otherwise all ten extensions have weight at least eight.
The first selection uses only the global bound on ordinary six-sets. -/
theorem one_seven_base (nv : Fintype.card V = 16)
    (six : ∀ S : Finset V, S.card = 6 → (S \ O).card ≤ 2 →
      2 ≤ (F.missing S).card ∧ 2 ≤ (F.collisions S).card)
    (ordinary : ∀ S ⊆ O, S.card = 7 → 8 ≤ (F.collisions S).card)
    (low : ∀ A : Finset V, A.card = 7 → (A \ O).card ≤ 2 → 7 ≤ (F.collisions A).card)
    (sz : B.card = 7) (exc : (B \ O).card = 1) (wt : (F.collisions B).card = 7) :
    ∃ A : Finset V, A.card = 7 ∧ (A \ O).card = 1 ∧ (F.collisions A).card = 7 ∧
      ∃ s, F.OneSevenPhase O A s (min s 1) := by
  classical
  let first := ∃ S ⊆ O, S.card = 6 ∧ (F.collisions S).card = 2
  let bases := (univ.powersetCard 7).filter fun A => (A \ O).card = 1 ∧
    (F.collisions A).card = 7 ∧ (first → (F.collisions (A ∩ O)).card = 2)
  have seed : bases.Nonempty := by
    by_cases h : first
    · obtain ⟨S, sub, card, tight⟩ := h
      have lt : (∑ x ∈ Sᶜ, (F.collisions (insert x S)).card) < ∑ _x ∈ Sᶜ, 8 := by
        rw [F.extension_six_sum nv card, tight, sum_const, nsmul_eq_mul, card_compl, nv, card]
        decide
      obtain ⟨x, hx, small⟩ := exists_lt_of_sum_lt lt
      have st : (insert x S).card = 7 := by rw [card_insert_of_notMem (mem_compl.mp hx), card]
      have ho : x ∉ O := fun h => small.not_ge (ordinary _ (insert_subset h sub) st)
      have et : (insert x S \ O).card = 1 := by
        rw [insert_sdiff_of_notMem _ ho, sdiff_eq_empty_iff_subset.mpr sub,
          insert_empty_eq, card_singleton]
      have := low _ st (by omega)
      refine ⟨insert x S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, st⟩,
        et, by omega, fun _ => ?_⟩⟩
      rw [insert_inter_of_notMem ho, inter_eq_left.mpr sub, tight]
    exact ⟨B, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, sz⟩, exc, wt,
      fun h' => (h h').elim⟩⟩
  obtain ⟨A, ha, best⟩ := exists_max_image bases (fun T => (F.oneSevenTight O T).card) seed
  obtain ⟨mem, one, seven, zero⟩ := mem_filter.mp ha
  have card := (mem_powersetCard.mp mem).2
  refine ⟨A, card, one, seven, ?_⟩
  have max (T : Finset V) (st : T.card = 7) (et : (T \ O).card = 1)
      (wt : (F.collisions T).card = 7) (z : first → (F.collisions (T ∩ O)).card = 2) :=
    best T (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, st⟩, et, wt, z⟩)
  by_cases h : first
  · exact ⟨0, Or.inl ⟨rfl, zero h⟩, fun _ _ e => by omega,
      fun T st et w z => max T st et w (fun _ => z rfl)⟩
  have allMax (T : Finset V) (st : T.card = 7) (et : (T \ O).card = 1)
      (w : (F.collisions T).card = 7) := max T st et w (fun h' => (h h').elim)
  have prior (T : Finset V) (st : T.card = 6) (e : (T \ O).card < 1) :
      3 ≤ (F.collisions T).card := by
    have := (six _ st (by omega)).2
    by_contra small
    exact h ⟨T, sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)), st, by omega⟩
  by_cases tight : (F.oneSevenTight O A).Nonempty
  · exact ⟨1, Or.inr (Or.inl ⟨rfl, tight⟩), prior, fun T st et w _ => allMax T st et w⟩
  refine ⟨2, Or.inr (Or.inr ⟨rfl, ?_⟩), prior, fun T st et w _ => allMax T st et w⟩
  have bound (x : V) (hx : x ∈ A) : 3 ≤ (F.collisions (A.erase x)).card := by
    have st : (A.erase x).card = 6 := by rw [card_erase_of_mem hx, card]
    by_cases xo : x ∈ O
    · have := card_le_card (sdiff_subset_sdiff_left O (erase_subset x A))
      have := (six _ st (by omega)).2
      by_contra small
      exact tight ⟨x, mem_filter.mpr ⟨mem_inter.mpr ⟨hx, xo⟩, by omega⟩⟩
    exact prior _ st (by
      rw [erase_sdiff_comm, card_erase_of_mem (mem_sdiff.mpr ⟨hx, xo⟩), one]
      decide)
  have sum : (∑ _x ∈ A, 3) = ∑ x ∈ A, (F.collisions (A.erase x)).card := by
    rw [sum_const, nsmul_eq_mul, card, F.erase_weight_sum, card, seven]
    decide
  exact fun x hx => ((sum_eq_sum_iff_of_le bound).mp sum x hx).symm

/-- At the last stage with eight ordinary vertices, even six-sets
outside the base with one exception must have weight at least three. -/
private theorem one_seven_strengthen (nv : Fintype.card V = 16) (size : O.card = 8)
    (six : ∀ S : Finset V, S.card = 6 → (S \ O).card ≤ 2 →
      2 ≤ (F.missing S).card ∧ 2 ≤ (F.collisions S).card)
    (low : ∀ S : Finset V, S.card = 7 → (S \ O).card ≤ 2 → 7 ≤ (F.collisions S).card)
    {s : ℕ} (stage : F.OneSevenPhase O B s (min s 1)) : F.OneSevenStage O B s := by
  refine ⟨stage.shape, ?_, stage.best⟩
  intro S sz few
  by_cases e0 : (S \ O).card < 1
  · exact stage.prior S sz (by omega)
  have last : s = 2 ∧ ∀ x ∈ B, (F.collisions (B.erase x)).card = 3 :=
    (stage.shape.resolve_left (fun h => by have := h.1; omega)).resolve_left
      (fun h => by have := h.1; omega)
  have := last.1
  have := (six _ sz (by omega)).2
  by_contra small
  obtain ⟨D, sd, ed, wd, pos⟩ := F.one_seven_small nv size low sz (by omega) (by omega)
  obtain ⟨x, hx⟩ := card_pos.mp ((card_pos.mpr pos).trans_le
    (stage.best D sd ed wd (fun _ => by omega)))
  obtain ⟨mem, eq⟩ := mem_filter.mp hx
  have := last.2 x (mem_inter.mp mem).1
  omega

/-- Low centres extend the weight-seven base to weight at most fifteen.
For the forced colour, exclude the remaining centres of an undesired role
and those spending a positive amount of a specified budget. Both filters
can be switched off by using the empty set and the zero function. -/
def OneSevenCover (B : Finset V) : Prop :=
  let w (x : V) := (F.collisions (insert x B)).card
  let P := Bᶜ.filter fun x => w x ≤ 15
  let Q := Bᶜ.filter fun x => w x = 16
  let d := ∑ x ∈ P, (16 - w x)
  4 ≤ d ∧ 13 ≤ P.card + d + Q.card ∧
    ∀ U ⊆ Bᶜ, P ⊆ U → ∀ i ∈ B, ∀ D : Finset C,
      (∀ c ∈ D, F.mate c i ∈ Bᶜ \ U) →
      ∀ wrong : Finset V, ∀ debit : V → ℕ, ∀ m : ℕ, (∑ x ∈ Bᶜ, debit x) ≤ m →
      d + (wrong \ U).card + (m - ∑ x ∈ U, debit x) < D.card + 4 →
      ∃ c ∈ D, F.mate c i ∈ Q ∧ F.mate c i ∉ wrong ∧ debit (F.mate c i) = 0

def OneSevenSpokes (O B : Finset V) : Prop :=
  (Bᶜ ∩ O).card = 2 ∧ (Bᶜ \ O).card = 7 ∧ F.OneSevenCover B

/-- The bound on unfilled colours is independent of the number of ordinary vertices. -/
theorem one_seven_cover (nv : Fintype.card V = 16) (sz : B.card = 7)
    (wt : (F.collisions B).card = 7) : F.OneSevenCover B := by
  let w (x : V) := (F.collisions (insert x B)).card
  let P := Bᶜ.filter fun x => w x ≤ 15
  let Q := Bᶜ.filter fun x => w x = 16
  let R := Bᶜ \ (P ∪ Q)
  let d := ∑ x ∈ P, (16 - w x)
  have step (x : V) (hx : x ∈ Bᶜ) :
      16 + (if x ∈ R then 1 else 0) ≤ w x + (if w x ≤ 15 then 16 - w x else 0) := by
    simp only [R, P, Q, mem_sdiff, mem_union, mem_filter, hx, true_and]
    split_ifs <;> omega
  have total := sum_le_sum step
  have inc : R ⊆ Bᶜ := sdiff_subset
  have sum : ∑ x ∈ Bᶜ, w x = 140 := by
    unfold w
    rw [F.extension_seven_sum nv sz, wt]
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, ← card_filter,
    filter_mem_eq_inter, inter_eq_right.mpr inc, sum, ← sum_filter, card_compl, nv, sz] at total
  have budget : 4 + R.card ≤ d := by
    change 9 * 16 + R.card ≤ 140 + d at total
    omega
  have cover : Bᶜ ⊆ R ∪ (P ∪ Q) := by
    intro x hx
    by_cases h : x ∈ P ∪ Q
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)
  have bound := (card_le_card cover).trans (card_union_le R (P ∪ Q))
  rw [card_compl, nv, sz] at bound
  have pair := card_union_le P Q
  change 4 ≤ d ∧ 13 ≤ P.card + d + Q.card ∧ _
  refine ⟨by omega, by omega, ?_⟩
  intro U sub pivots i _ D slots wrong debit m count many
  let positive := (Bᶜ \ U).filter fun x => 0 < debit x
  have spent : positive.card ≤ ∑ x ∈ Bᶜ \ U, debit x := by
    unfold positive
    rw [card_filter]
    exact sum_le_sum fun x _ => by split <;> omega
  have remain := sum_sdiff sub (f := debit)
  by_contra none
  have few : D.card ≤ (R ∪ ((wrong \ U) ∪ positive)).card := by
    apply card_le_card_of_injOn (fun c => F.mate c i) _ (F.colour_mate_inj i).injOn
    intro c hc
    obtain ⟨out, unused⟩ := mem_sdiff.mp (slots c hc)
    by_cases bad : F.mate c i ∈ wrong
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨bad, unused⟩))
    by_cases cost : debit (F.mate c i) = 0
    · have avoid : F.mate c i ∉ Q := fun h => none ⟨c, hc, h, bad, cost⟩
      exact mem_union_left _ (mem_sdiff.mpr ⟨out, fun h =>
        (mem_union.mp h).elim (fun p => unused (pivots p)) avoid⟩)
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr
      ⟨slots c hc, Nat.pos_of_ne_zero cost⟩))
  have := few.trans (card_union_le R ((wrong \ U) ∪ positive))
  have := card_union_le (wrong \ U) positive
  change d + (wrong \ U).card + (m - ∑ x ∈ U, debit x) < D.card + 4 at many
  omega

private theorem one_seven_spokes (nv : Fintype.card V = 16) (size : O.card = 8)
    (sz : B.card = 7) (exc : (B \ O).card = 1) (wt : (F.collisions B).card = 7) :
    F.OneSevenSpokes O B := by
  obtain ⟨a, b⟩ := one_seven_roles nv size 6 (S := B) (by
    have := card_sdiff_add_card_inter B O
    omega)
  rw [sz] at b
  exact ⟨a, b, F.one_seven_cover nv sz wt⟩

/-- Weight bounds used by single stars and pairs of stars. At weight
fourteen every deletion attains seven, provided there are at most
two exceptions. -/
structure OneSevenBounds (O : Finset V) : Prop where
  six : ∀ S : Finset V, S.card = 6 → (S \ O).card ≤ 2 → 2 ≤ (F.collisions S).card
  ordinary : ∀ S ⊆ O, S.card = 7 → 8 ≤ (F.collisions S).card
  low : ∀ S : Finset V, S.card = 7 → (S \ O).card ≤ 2 → 7 ≤ (F.collisions S).card
  minimum : ∀ S : Finset V, S.card = 7 → 6 ≤ (F.collisions S).card
  eight : ∀ S : Finset V, S.card = 8 → (S \ O).card ≤ 3 →
    16 - (S \ O).card ≤ (F.collisions S).card
  equality : ∀ S : Finset V, S.card = 8 → (S \ O).card ≤ 2 → (F.collisions S).card = 14 →
    ∀ x ∈ S, (F.collisions (S.erase x)).card = 7
  nine : ∀ S : Finset V, S.card = 9 →
    ((S \ O).card = 1 → 28 ≤ (F.collisions S).card) ∧
    ((S \ O).card = 2 → 26 ≤ (F.collisions S).card) ∧
    ((S \ O).card = 3 → 24 ≤ (F.collisions S).card)

omit [Fintype V] in
theorem one_seven_bounds (nc : Fintype.card C = 15)
    (six : ∀ S : Finset V, S.card = 6 → (S \ O).card ≤ 2 →
      2 ≤ (F.missing S).card ∧ 2 ≤ (F.collisions S).card)
    (ordinary : ∀ S ⊆ O, S.card = 7 → 8 ≤ (F.collisions S).card)
    (low : ∀ S : Finset V, S.card = 7 → (S \ O).card ≤ 2 → 7 ≤ (F.collisions S).card) :
    F.OneSevenBounds O := by
  obtain ⟨eight, nine⟩ := F.one_seven_rows nc ordinary low
  refine ⟨fun T st few => (six T st few).2, ordinary, low, fun _ st => F.seven_minimum nc st,
    eight, ?_, nine⟩
  intro T st few eq
  have bound (x : V) (hx : x ∈ T) : 7 ≤ (F.collisions (T.erase x)).card :=
    low _ (by rw [card_erase_of_mem hx, st])
      ((card_le_card (sdiff_subset_sdiff_left O (erase_subset x T))).trans few)
  have sum : (∑ _x ∈ T, 7) = ∑ x ∈ T, (F.collisions (T.erase x)).card := by
    rw [sum_const, nsmul_eq_mul, st, F.erase_weight_sum, st, eq]
    decide
  exact fun x hx => ((sum_eq_sum_iff_of_le bound).mp sum x hx).symm

variable [DecidableEq C]

/-- External exclusion of the three stages. This includes the enumeration
of bases and stars, local winning tests and compatibility of joining colours. -/
def OneSevenTest : Prop :=
  ∀ O : Finset V, O.card = 8 → (∀ x ∈ O, ¬ F.Winning x) →
    F.OneSevenBounds O → F.OneSevenCredits O →
    ∀ B : Finset V, B.card = 7 → (B \ O).card = 1 → (F.collisions B).card = 7 →
    ∀ s : ℕ, F.OneSevenStage O B s → F.OneSevenSpokes O B → F.NineCapacity B → False

/-- Conditional on the one-exception search, the lower bound increases
from seven to eight on all seven-sets with exactly one exception. -/
theorem one_seven (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (test : F.OneSevenTest) (size : O.card = 8) (losing : ∀ x ∈ O, ¬ F.Winning x)
    (six : ∀ S : Finset V, S.card = 6 → (S \ O).card ≤ 2 →
      2 ≤ (F.missing S).card ∧ 2 ≤ (F.collisions S).card)
    (ordinary : ∀ S ⊆ O, S.card = 7 → 8 ≤ (F.collisions S).card)
    (low : ∀ S : Finset V, S.card = 7 → (S \ O).card ≤ 2 → 7 ≤ (F.collisions S).card) :
    ∀ S : Finset V, S.card = 7 → (S \ O).card = 1 → 8 ≤ (F.collisions S).card := by
  intro S sz exc
  by_contra small
  have := low _ sz (by omega)
  have credits := F.one_seven_credits nv size ordinary low
  obtain ⟨B, card, one, wt, s, stage⟩ :=
    F.one_seven_base nv six ordinary low sz exc (by omega)
  refine test O size losing ?_ credits B card one wt s (F.one_seven_strengthen nv size six low stage)
    (F.one_seven_spokes nv size card one wt) (F.nine_capacity nv card)
  exact F.one_seven_bounds nc six ordinary low

end WildFour.Factorization
