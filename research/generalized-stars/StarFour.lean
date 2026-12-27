import StarFourLocal

/-!
# Four-cliques in triple systems of maximum vertex degree six

The general support hypothesis can fail for two four-cliques through
one vertex. Removing isolated five-sets yields the support bound
whenever the family attains the rounded maximum.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {V X : Finset A}

private theorem short_after_block (five : X.card = 5)
    (closed : ∀ T ∈ E, ¬ Disjoint T X → T ⊆ X)
    (short : ShortLinks (E.filter fun T => Disjoint T X) 1 4) : ShortLinks E 1 4 := by
  intro P hp
  obtain ⟨x, rfl⟩ := card_eq_one.mp hp
  by_cases hx : x ∈ X
  · have room : (X \ {x}).card = 4 := by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hx), five, card_singleton]
    refine (card_le_card ?_).trans_eq room
    intro y hy
    obtain ⟨mem, out⟩ := mem_sdiff.mp hy
    obtain ⟨T, ht, yt⟩ := mem_biUnion.mp mem
    obtain ⟨t, xt⟩ := mem_filter.mp ht
    exact mem_sdiff.mpr ⟨closed T t (not_disjoint_iff.mpr
      ⟨x, singleton_subset_iff.mp xt, hx⟩) yt, out⟩
  refine (card_le_card ?_).trans (short {x} hp)
  intro y hy
  obtain ⟨mem, out⟩ := mem_sdiff.mp hy
  obtain ⟨T, ht, yt⟩ := mem_biUnion.mp mem
  obtain ⟨t, xt⟩ := mem_filter.mp ht
  have away : Disjoint T X := by
    by_contra meet
    exact hx (closed T t meet (singleton_subset_iff.mp xt))
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr
    ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨t, away⟩, xt⟩, yt⟩, out⟩

private theorem four_light (u : Uniform E 4) (onV : ∀ F ∈ E, F ⊆ V)
    (large : 5 ≤ V.card) (light : ∀ x : A, linkDegree E {x} ≤ 2) :
    E.card < rounded V.card 5 4 := by
  have low (P : Finset A) (hp : P ∈ V.powersetCard 1) : linkDegree E P ≤ 2 := by
    obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hp).2
    exact light x
  have h := sum_le_sum low
  rw [sum_linkDegree_on u 1 V onV, sum_const, nsmul_eq_mul, Nat.cast_id, card_powersetCard,
    Nat.choose_one_right, Nat.choose_one_right] at h
  unfold rounded
  rw [show Nat.choose 5 4 = 5 by decide]
  omega

variable [Fintype A]

/-- For any subfamily, a failure of the four-neighbour bound makes
the rounded bound strict. -/
theorem triple_four_strict_or_short
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 6)
    (sub : E ⊆ cliques H 2 4) (onV : ∀ F ∈ E, F ⊆ V) :
    E.card < rounded V.card 5 4 ∨ ShortLinks E 1 4 := by
  induction V using Finset.strongInductionOn generalizing E with
  | _ V ih =>
    have u : Uniform E 4 := fun F hf => cliques_uniform _ _ _ _ (sub hf)
    by_cases large : 5 ≤ V.card
    · by_cases light : ∀ x : A, linkDegree E {x} ≤ 2
      · exact Or.inl (four_light u onV large light)
      obtain ⟨x, heavy⟩ := not_forall.mp light
      obtain ⟨X, xv, five, closed⟩ := triple_four_block degree sub onV
        (x := x) (by omega)
      let F := E.filter fun T => Disjoint T X
      have less : F ⊆ E := filter_subset _ _
      have inside (T) (ht : T ∈ F) : T ⊆ V \ X := fun _ h => mem_sdiff.mpr
        ⟨onV T (less ht) h, disjoint_left.mp (mem_filter.mp ht).2 h⟩
      have strict : V \ X ⊂ V := by
        obtain ⟨y, hy⟩ := card_pos.mp (show 0 < X.card by omega)
        exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (xv hy))).2 hy⟩
      rcases ih _ strict (less.trans sub) inside with small | short
      · left
        have inc : E.filter (fun T => ¬ Disjoint T X) ⊆ X.powersetCard 4 := by
          intro T ht
          obtain ⟨t, hit⟩ := mem_filter.mp ht
          exact mem_powersetCard.mpr ⟨closed T (sub t) hit, u _ t⟩
        have bound := card_le_card inc
        rw [card_powersetCard, five] at bound
        have step := rounded_step (n := (V \ X).card) (r := 4) (k := 5) five.le
          (by decide) (by decide)
        rw [card_sdiff_add_card_eq_card xv, five] at step
        have parts := card_filter_add_card_filter_not (s := E) (fun T => Disjoint T X)
        unfold F at small
        omega
      exact Or.inr (short_after_block five (fun T ht => closed T (sub ht)) short)
    right
    intro P _
    refine (card_le_card ?_).trans (show V.card ≤ 4 by omega)
    intro x hx
    obtain ⟨T, ht, xt⟩ := mem_biUnion.mp (mem_sdiff.mp hx).1
    exact onV T (mem_filter.mp ht).1 xt

/-- A degree cap of six suffices for the rounded count even when two
four-cliques at a point use more than four other vertices. -/
theorem triple_four_bound (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 6) :
    (cliques H 2 4).card ≤ rounded (Fintype.card A) 5 4 := by
  rcases triple_four_strict_or_short degree Subset.rfl (V := univ)
      (fun _ _ => subset_univ _) with small | short
  · simpa only [card_univ] using small.le
  simpa using short.rank_one (cliques_uniform H 2 4) (by decide) univ
    (fun _ _ => subset_univ _)

/-- Every maximizing host consists of complete five-sets and a complete
four-set when four vertices remain. For smaller remainders, any extra
host triples lie entirely on the remaining vertices. -/
theorem triple_four_iff (u : Uniform H 3) :
    ((∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 6) ∧
      (cliques H 2 4).card = rounded (Fintype.card A) 5 4) ↔
    ∃ B, RoundedBlocks univ B 0 4 4 ∧ B.biUnion (powersetCard 3) ⊆ H ∧
       ∀ T ∈ H, T ∉ B.biUnion (powersetCard 3) → powersetCard 1 T ⊆ B := by
  constructor
  · rintro ⟨degree, eq⟩
    have cap : ShortLinks (cliques H 2 4) 1 4 := by
      refine (triple_four_strict_or_short degree Subset.rfl (V := univ)
        (fun _ _ => subset_univ _)).resolve_left ?_
      rw [card_univ, eq]
      exact lt_irrefl _
    obtain ⟨B, d, sub⟩ := (rounded_cliques_of_short_iff (i := 0) cap
      (by decide) (by decide) (by decide) (by decide)).mp (by simpa using eq)
    exact ⟨B, d, sub, (d.host_iff (by decide) (by decide) (by decide)
      (by decide) u sub).mp degree⟩
  rintro ⟨B, d, sub, extra⟩
  have degree := (d.host_iff (by decide) (by decide) (by decide) (by decide) u sub).mpr extra
  refine ⟨degree, le_antisymm (triple_four_bound degree) ?_⟩
  have count : (B.biUnion (powersetCard 4)).card = rounded (Fintype.card A) 5 4 := by
    simpa using (d.attain (by decide) (by decide)).2.2.2
  rw [← count]
  exact card_le_card ((d.shadow_iff (j := 2) (by decide) (by decide) (by decide)).mpr sub)

/-- For n = 5a+b, 0 ≤ b < 5, the exact maximum is 5a + C(b,4). -/
theorem triple_four_isGreatest (A : Type*) [DecidableEq A] [Fintype A] :
    IsGreatest {m : ℕ | ∃ H : Finset (Finset A), Uniform H 3 ∧
      (∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 6) ∧ (cliques H 2 4).card = m}
      (rounded (Fintype.card A) 5 4) := by
  constructor
  · obtain ⟨B, d⟩ := exists_vertex_blocks (r := 4) (t := 4) (univ : Finset A)
      (by decide) (by decide)
    have u : Uniform (B.biUnion (powersetCard 3)) 3 := by
      intro T ht
      obtain ⟨_, _, h⟩ := mem_biUnion.mp ht
      exact (mem_powersetCard.mp h).2
    exact ⟨_, u, (triple_four_iff u).mpr ⟨B, d, Subset.rfl, fun _ h out => (out h).elim⟩⟩
  rintro _ ⟨H, _, degree, rfl⟩
  exact triple_four_bound degree

end Stars
