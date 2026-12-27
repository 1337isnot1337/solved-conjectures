import StarTenPeel

/-!
# Removing six vertices at a time at the ten-triple cap

Adapt the induction for the six-triple cap in StarFour. Crossing
cliques are allowed at the deletion step. Equality forces every
clique meeting the removed six-set to lie inside it.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {V X : Finset A}

/-- If each vertex belongs to at most six four-cliques, counting
incidences is strict as soon as six vertices are available. -/
private theorem ten_light (u : Uniform E 4) (onV : ∀ F ∈ E, F ⊆ V)
    (large : 6 ≤ V.card) (light : ∀ x : A, linkDegree E {x} ≤ 6) :
    E.card < rounded V.card 6 4 := by
  have low (P : Finset A) (hp : P ∈ V.powersetCard 1) : linkDegree E P ≤ 6 := by
    obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hp).2
    exact light x
  have inc := sum_le_sum low
  rw [sum_linkDegree_on u 1 V onV, sum_const, nsmul_eq_mul, Nat.cast_id, card_powersetCard,
    Nat.choose_one_right, Nat.choose_one_right] at inc
  have residues : ∀ b : Fin 6, 6 * b.val ≤ 20 + 4 * b.val.choose 4 := by decide
  have slack : 6 * (V.card % 6) ≤ 20 + 4 * (V.card % 6).choose 4 :=
    residues ⟨_, Nat.mod_lt _ (by decide)⟩
  unfold rounded
  rw [show Nat.choose 6 4 = 15 by decide]
  omega

/-- Restore a removed six-set once equality rules out every crossing. -/
private theorem ten_restore (six : X.card = 6)
    (closed : ∀ T ∈ E, ¬ Disjoint T X → T ⊆ X)
    (short : ShortLinks (E.filter fun T => Disjoint T X) 1 5) : ShortLinks E 1 5 := by
  intro P hp
  obtain ⟨x, rfl⟩ := card_eq_one.mp hp
  by_cases hx : x ∈ X
  · refine (card_le_card (t := X \ {x}) ?_).trans ?_
    · intro y hy
      obtain ⟨mem, out⟩ := mem_sdiff.mp hy
      obtain ⟨T, ht, yt⟩ := mem_biUnion.mp mem
      obtain ⟨t, xt⟩ := mem_filter.mp ht
      exact mem_sdiff.mpr ⟨closed T t (not_disjoint_iff.mpr
        ⟨x, singleton_subset_iff.mp xt, hx⟩) yt, out⟩
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hx), card_singleton, six]
  have eq : (E.filter fun T => Disjoint T X).filter ({x} ⊆ ·) = E.filter ({x} ⊆ ·) := by
    ext T
    simp only [mem_filter]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    by_contra meet
    exact hx (closed T h.1 meet (singleton_subset_iff.mp h.2))
  rw [← eq]
  exact short _ hp

variable [Fintype A]

/-- Every subfamily attaining the rounded bound has at most five
other vertices in the support of each singleton link. -/
theorem triple_ten_strict_or_short
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 10)
    (sub : E ⊆ cliques H 2 4) (onV : ∀ F ∈ E, F ⊆ V) :
    E.card < rounded V.card 6 4 ∨ ShortLinks E 1 5 := by
  induction V using Finset.strongInductionOn generalizing E with
  | _ V ih =>
    have u : Uniform E 4 := fun F hf => cliques_uniform _ _ _ _ (sub hf)
    by_cases small : V.card < 6
    · right
      intro P _
      refine (card_le_card ?_).trans (show V.card ≤ 5 by omega)
      intro y hy
      obtain ⟨T, ht, yt⟩ := mem_biUnion.mp (mem_sdiff.mp hy).1
      exact onV T (mem_filter.mp ht).1 yt
    by_cases light : ∀ x : A, linkDegree E {x} ≤ 6
    · exact Or.inl (ten_light u onV (by omega) light)
    obtain ⟨x, heavy⟩ := not_forall.mp light
    obtain ⟨X, inc, six, bound, closed⟩ := Ten.peel degree sub onV (Nat.lt_of_not_ge heavy)
    let R := E.filter (fun T => Disjoint T X)
    have less : R ⊆ E := filter_subset _ _
    have inside (T) (ht : T ∈ R) : T ⊆ V \ X :=
      subset_sdiff.mpr ⟨onV T (less ht), (mem_filter.mp ht).2⟩
    have strict : V \ X ⊂ V := by
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < X.card by omega)
      exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (inc hy))).2 hy⟩
    have step := rounded_step (n := (V \ X).card) (r := 4) (k := 6) six.le
      (by decide) (by decide)
    rw [card_sdiff_add_card_eq_card inc, six, show Nat.choose 6 4 = 15 by decide] at step
    have parts := card_filter_add_card_filter_not (s := E) (fun T => Disjoint T X)
    change R.card + _ = _ at parts
    by_cases below : E.card < rounded V.card 6 4
    · exact Or.inl below
    have short := (ih _ strict (less.trans sub) inside).resolve_left (by omega)
    have rem : R.card ≤ rounded (V \ X).card 6 4 :=
      short.rank_one (fun T ht => u T (less ht)) (by decide) _ inside
    exact Or.inr (ten_restore six (closed (by omega)) short)

/-- The four-clique count at vertex degree ten is bounded by the
count on disjoint complete six-sets and one complete remainder. -/
theorem triple_ten_bound (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 10) :
    (cliques H 2 4).card ≤ rounded (Fintype.card A) 6 4 := by
  rcases triple_ten_strict_or_short degree Subset.rfl (V := univ)
      (fun _ _ => subset_univ _) with small | short
  · simpa only [card_univ] using small.le
  simpa using short.rank_one (cliques_uniform H 2 4) (by decide) univ
    (fun _ _ => subset_univ _)

/-- At equality the host consists of complete six-sets and a complete
remainder when at least four vertices remain. For smaller remainders,
any additional host triples lie entirely on the remaining vertices. -/
theorem triple_ten_iff (u : Uniform H 3) :
    ((∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 10) ∧
      (cliques H 2 4).card = rounded (Fintype.card A) 6 4) ↔
    ∃ B, RoundedBlocks univ B 0 5 4 ∧ B.biUnion (powersetCard 3) ⊆ H ∧
       ∀ T ∈ H, T ∉ B.biUnion (powersetCard 3) → powersetCard 1 T ⊆ B := by
  constructor
  · rintro ⟨degree, eq⟩
    have cap : ShortLinks (cliques H 2 4) 1 5 := by
      refine (triple_ten_strict_or_short degree Subset.rfl (V := univ)
        (fun _ _ => subset_univ _)).resolve_left ?_
      rw [card_univ, eq]
      exact lt_irrefl _
    obtain ⟨B, d, sub⟩ := (rounded_cliques_of_short_iff (i := 0) cap
      (by decide) (by decide) (by decide) (by decide)).mp (by simpa using eq)
    exact ⟨B, d, sub, (d.host_iff (by decide) (by decide) (by decide)
      (by decide) u sub).mp degree⟩
  rintro ⟨B, d, sub, extra⟩
  have degree := (d.host_iff (by decide) (by decide) (by decide) (by decide) u sub).mpr extra
  refine ⟨degree, le_antisymm (triple_ten_bound degree) ?_⟩
  have count : (B.biUnion (powersetCard 4)).card = rounded (Fintype.card A) 6 4 := by
    simpa using (d.attain (by decide) (by decide)).2.2.2
  rw [← count]
  exact card_le_card ((d.shadow_iff (j := 2) (by decide) (by decide) (by decide)).mpr sub)

/-- For n = 6a+b, 0 ≤ b < 6, the exact maximum is 15a + C(b,4). -/
theorem triple_ten_isGreatest (A : Type*) [DecidableEq A] [Fintype A] :
    IsGreatest {m : ℕ | ∃ H : Finset (Finset A), Uniform H 3 ∧
      (∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 10) ∧ (cliques H 2 4).card = m}
      (rounded (Fintype.card A) 6 4) := by
  constructor
  · obtain ⟨B, d⟩ := exists_vertex_blocks (r := 4) (t := 5) (univ : Finset A)
      (by decide) (by decide)
    have u : Uniform (B.biUnion (powersetCard 3)) 3 := by
      intro T ht
      obtain ⟨_, _, h⟩ := mem_biUnion.mp ht
      exact (mem_powersetCard.mp h).2
    exact ⟨_, u, (triple_ten_iff u).mpr ⟨B, d, Subset.rfl, fun _ h out => (out h).elim⟩⟩
  rintro _ ⟨H, _, degree, rfl⟩
  exact triple_ten_bound degree

end Stars
