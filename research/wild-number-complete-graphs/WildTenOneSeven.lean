import WildNineOneSeven

/-!
# A seven-set of weight seven with one exception among seven ordinary vertices

The base has one ordinary and eight exceptional exterior centres. When a
deletion leaves an ordinary six-set of weight two, the ordinary centre
costs at least eight. This leaves just one unit of excess. The other
weight-two deletions retain their two-unit budgets.

At the final stage all seven deletions of the chosen base have weight
three. The global lower bound of three applies only to ordinary six-sets.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
    (F : Factorization V C) {O B : Finset V}

/-- Total charge over the nine centres for each deletion of weight two. -/
def TenOneSevenCredits (O B : Finset V) : Prop :=
  ∀ i ∈ B, (F.collisions (B.erase i)).card = 2 →
    (∑ x ∈ Bᶜ, ((F.collisions (insert x (B.erase i))).card -
      (if i ∉ O ∧ x ∈ O then 8 else 7))) = if i ∈ O then 2 else 1

private theorem ten_one_credits (nv : Fintype.card V = 16) (bounds : F.OneSevenBounds O)
    (sz : B.card = 7) (exc : (B \ O).card = 1) (wt : (F.collisions B).card = 7)
    (a : (Bᶜ ∩ O).card = 1) (b : (Bᶜ \ O).card = 8) :
    F.TenOneSevenCredits O B := by
  intro i hi tight
  have six : (B.erase i).card = 6 := by rw [card_erase_of_mem hi, sz]
  have eq : (B.erase i)ᶜ = insert i Bᶜ := by ext y; simp [or_iff_not_imp_left]
  have total := F.extension_six_sum nv six
  rw [eq, sum_insert (by simpa using hi : i ∉ Bᶜ), insert_erase hi, wt, tight] at total
  have minimum (x : V) (hx : x ∈ Bᶜ) :
      (if i ∉ O ∧ x ∈ O then 8 else 7) ≤ (F.collisions (insert x (B.erase i))).card := by
    have card : (insert x (B.erase i)).card = 7 := by
      rw [card_insert_of_notMem (fun h => mem_compl.mp hx (mem_of_mem_erase h)), six]
    split
    · next h =>
      apply bounds.ordinary _ (insert_subset h.2 _) card
      apply sdiff_eq_empty_iff_subset.mp
      apply card_eq_zero.mp
      rw [erase_sdiff_comm, card_erase_of_mem (mem_sdiff.mpr ⟨hi, h.1⟩), exc]
    apply bounds.low _ card
    have := card_le_card (sdiff_subset_sdiff_left O (erase_subset i B))
    by_cases xo : x ∈ O
    · rw [insert_sdiff_of_mem _ xo]
      omega
    rw [insert_sdiff_of_notMem _ xo]
    exact (card_insert_le _ _).trans (by omega)
  rw [sum_tsub_distrib _ minimum]
  by_cases h : i ∈ O
  · simp only [h, not_true_eq_false, false_and, ite_false, ite_true, sum_const, nsmul_eq_mul,
      card_compl, nv, sz, Nat.cast_id]
    omega
  simp only [h, not_false_eq_true, true_and, ite_false]
  rw [sum_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, a, b, Nat.cast_id, Nat.cast_id]
  omega

variable [DecidableEq C]

/-- External exclusion by the one-exception search with seven ordinary
vertices. The global six-set bound in the final stage has the same
scope as in the middle stage. -/
def TenOneSevenTest : Prop :=
  ∀ O : Finset V, O.card = 7 → (∀ x ∈ O, ¬ F.Winning x) → F.OneSevenBounds O →
    ∀ B : Finset V, B.card = 7 → (B \ O).card = 1 → (F.collisions B).card = 7 →
    (Bᶜ ∩ O).card = 1 → (Bᶜ \ O).card = 8 → F.TenOneSevenCredits O B →
    ∀ s : ℕ, F.OneSevenPhase O B s (min s 1) → F.OneSevenCover B → F.NineCapacity B → False

/-- Conditional on the seven-ordinary search, a seven-set with one
exception must have weight at least eight. -/
theorem ten_one_seven (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (test : F.TenOneSevenTest) (size : O.card = 7) (losing : ∀ x ∈ O, ¬ F.Winning x)
    (six : ∀ S : Finset V, S.card = 6 → (S \ O).card ≤ 2 →
      2 ≤ (F.missing S).card ∧ 2 ≤ (F.collisions S).card)
    (ordinary : ∀ S ⊆ O, S.card = 7 → 8 ≤ (F.collisions S).card)
    (low : ∀ S : Finset V, S.card = 7 → (S \ O).card ≤ 2 → 7 ≤ (F.collisions S).card) :
    ∀ S : Finset V, S.card = 7 → (S \ O).card = 1 → 8 ≤ (F.collisions S).card := by
  intro S sz exc
  by_contra small
  have := low _ sz (by omega)
  obtain ⟨B, card, one, wt, s, stage⟩ := F.one_seven_base nv six ordinary low sz exc (by omega)
  obtain ⟨a, b⟩ := one_seven_roles nv size 6 (S := B) (by
    have := card_sdiff_add_card_inter B O
    omega)
  rw [card] at b
  have bounds := F.one_seven_bounds nc six ordinary low
  exact test O size losing bounds B card one wt a b
    (F.ten_one_credits nv bounds card one wt a b) s stage
    (F.one_seven_cover nv card wt) (F.nine_capacity nv card)

end WildFour.Factorization
