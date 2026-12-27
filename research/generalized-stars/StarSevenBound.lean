import StarSevenBlock
import StarSevenCubic

/-!
# The rounded bound for triples of vertex degree at most seven

Remove closed five-sets while a vertex belongs to at least four
four-cliques. On any remaining nonempty ground set, the strict
average bound on clique degree is enough from order five on.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A]
    {H E : Finset (Finset A)} {V : Finset A}

private theorem seven_light (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7)
    (sub : E ⊆ cliques H 2 4) (onV : ∀ F ∈ E, F ⊆ V)
    (large : 5 ≤ V.card) (light : ∀ x : A, linkDegree E {x} ≤ 3) :
    E.card ≤ rounded V.card 5 4 := by
  have low (P : Finset A) (hp : P ∈ V.powersetCard 1) : linkDegree E P ≤ 3 := by
    obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hp).2
    exact light x
  have nonempty := card_pos.mp (show 0 < V.card by omega)
  have bad := seven_not_cubic degree sub onV nonempty
  push Not at bad
  obtain ⟨x, hx, lt⟩ := bad
  have h := sum_lt_sum low ⟨{x}, mem_powersetCard.mpr
    ⟨singleton_subset_iff.mpr hx, card_singleton _⟩, lt_of_le_of_ne (light x) lt⟩
  have u : Uniform E 4 := fun F hf => cliques_uniform _ _ _ _ (sub hf)
  rw [sum_linkDegree_on u 1 V onV, sum_const, nsmul_eq_mul, Nat.cast_id, card_powersetCard,
    Nat.choose_one_right, Nat.choose_one_right] at h
  unfold rounded
  rw [show Nat.choose 5 4 = 5 by decide]
  by_cases rem : V.card % 5 = 4
  · rw [rem, Nat.choose_self]
    omega
  omega

/-- Any subfamily of the four-cliques on a prescribed set admits
the same bound in terms of that set's order. -/
theorem seven_bound_on (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7)
    (sub : E ⊆ cliques H 2 4) (onV : ∀ F ∈ E, F ⊆ V) :
    E.card ≤ rounded V.card 5 4 := by
  induction V using Finset.strongInductionOn generalizing E with
  | _ V ih =>
    have u : Uniform E 4 := fun F hf => cliques_uniform _ _ _ _ (sub hf)
    by_cases small : V.card < 5
    · have inc : E ⊆ V.powersetCard 4 :=
        fun F h => mem_powersetCard.mpr ⟨onV F h, u F h⟩
      have count := card_le_card inc
      rw [card_powersetCard] at count
      simpa [rounded, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small] using count
    by_cases light : ∀ x : A, linkDegree E {x} ≤ 3
    · exact seven_light degree sub onV (by omega) light
    obtain ⟨x, high⟩ := not_forall.mp light
    obtain ⟨X, inc, five, closed⟩ := seven_block degree sub onV (x := x) (by omega)
    let R := E.filter (fun T => Disjoint T X)
    have less : R ⊆ E := filter_subset _ _
    have inside (T) (ht : T ∈ R) : T ⊆ V \ X :=
      subset_sdiff.mpr ⟨onV T (less ht), (mem_filter.mp ht).2⟩
    have strict : V \ X ⊂ V := by
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < X.card by omega)
      exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (inc hy))).2 hy⟩
    have rem := ih _ strict (less.trans sub) inside
    have take : E.filter (fun T => ¬ Disjoint T X) ⊆ X.powersetCard 4 := by
      intro T ht
      obtain ⟨t, hit⟩ := mem_filter.mp ht
      exact mem_powersetCard.mpr ⟨closed T (sub t) hit, u _ t⟩
    have bound := card_le_card take
    rw [card_powersetCard] at bound
    have step := rounded_step (n := (V \ X).card) (r := 4) (k := 5) five.le
      (by decide) (by decide)
    rw [card_sdiff_add_card_eq_card inc] at step
    have parts := card_filter_add_card_filter_not (s := E) (fun T => Disjoint T X)
    unfold R at rem
    omega

end Stars
