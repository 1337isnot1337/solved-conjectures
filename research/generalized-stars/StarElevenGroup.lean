import StarElevenAvoid

/-!
# Four-cliques around two complete five-sets sharing a triple

At a point of the shared triple, the two five-sets together use all
eleven permitted host triples. At every other point of their union
there are six internal triples, leaving at most five for further
cliques. Each such clique avoids the shared triple entirely.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {V L R B : Finset A} {x : A}

/-- The two lists of six triples overlap in just the common triple. -/
private theorem central (s : Setup E H V) (g : Group H V L R) (hx : x ∈ L ∩ R) :
    through x L ∪ through x R = H.filter ({x} ⊆ ·) := by
  have inc : through x L ∩ through x R ⊆ powersetCard 3 (L ∩ R) := by
    rw [powersetCard_inter]
    exact inter_subset_inter (filter_subset _ _) (filter_subset _ _)
  have small := card_le_card inc
  rw [card_powersetCard, g.three, Nat.choose_self] at small
  have count := card_union_add_card_inter (through x L) (through x R)
  rw [through_count (mem_inter.mp hx).1, through_count (mem_inter.mp hx).2,
    g.fiveL, g.fiveR, show ((5 : ℕ) - 1).choose 2 = 6 by decide] at count
  apply eq_of_subset_of_card_le
  · exact union_subset (filter_subset_filter _ g.fullL) (filter_subset_filter _ g.fullR)
  exact (s.cap x).trans (by omega)

/-- A four-set escaping both sides has a triple through each of its
points that also escapes both sides. The two witnesses may coincide. -/
private theorem extra_disjoint (s : Setup E H V) (g : Group H V L R) :
    ∀ F ∈ extra E L R, Disjoint F (L ∩ R) := by
  intro F hf
  obtain ⟨mem, left, right⟩ := mem_filter.mp hf
  obtain ⟨y, yf, yl⟩ := not_subset.mp left
  obtain ⟨z, zf, zr⟩ := not_subset.mp right
  refine disjoint_left.mpr ?_
  intro x xf hx
  have inc : ({x, y, z} : Finset A) ⊆ F :=
    insert_subset xf (insert_subset yf (singleton_subset_iff.mpr zf))
  obtain ⟨T, sub, tf, size⟩ := exists_subsuperset_card_eq inc card_le_three
    (by rw [s.uniform F mem]; decide)
  have host : T ∈ H := by
    rw [s.shadow]
    exact mem_biUnion.mpr ⟨F, mem, mem_powersetCard.mpr ⟨tf, size⟩⟩
  have hit : T ∈ H.filter ({x} ⊆ ·) :=
    mem_filter.mpr ⟨host, singleton_subset_iff.mpr (sub (mem_insert_self ..))⟩
  rw [← central s g hx] at hit
  rcases mem_union.mp hit with h | h
  · exact yl ((mem_powersetCard.mp (mem_filter.mp h).1).1 (sub (by simp)))
  exact zr ((mem_powersetCard.mp (mem_filter.mp h).1).1 (sub (by simp)))

/-- B is the unique side containing x. Every triple in B meets the
common triple, so the six internal triples at x cannot serve an extra
clique. Four internal cliques and at most two more give the bound. -/
private theorem side_degree (s : Setup E H V) (g : Group H V L R)
    (apart : ∀ F ∈ extra E L R, Disjoint F (L ∩ R))
    (hx : x ∈ B) (five : B.card = 5) (full : powersetCard 3 B ⊆ H)
    (common : L ∩ R ⊆ B)
    (rest : ∀ F ∈ E, x ∈ F → ¬ F ⊆ B → F ∈ extra E L R) :
    linkDegree (extra E L R) {x} ≤ 2 ∧ linkDegree E {x} ≤ 6 := by
  let T := H.filter ({x} ⊆ ·) \ through x B
  have small : T.card ≤ 5 := by
    have sub : through x B ⊆ H.filter ({x} ⊆ ·) := filter_subset_filter _ full
    unfold T
    rw [card_sdiff_of_subset sub, through_count hx, five]
    exact (Nat.sub_le_sub_right (s.cap x) _).trans (by decide)
  have fit (F) (hf : F ∈ extra E L R) (_ : x ∈ F) : through x F ⊆ T := by
    intro P hp
    obtain ⟨pf, xp⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨?_, xp⟩, ?_⟩
    · rw [s.shadow]
      exact mem_biUnion.mpr ⟨F, (mem_filter.mp hf).1, pf⟩
    intro inside
    have sub : P ⊆ B \ (L ∩ R) := subset_sdiff.mpr
      ⟨(mem_powersetCard.mp (mem_filter.mp inside).1).1,
        Disjoint.mono_left (mem_powersetCard.mp pf).1 (apart F hf)⟩
    have sz := card_le_card sub
    rw [(mem_powersetCard.mp pf).2, card_sdiff_of_subset common, five, g.three] at sz
    omega
  have few : linkDegree (extra E L R) {x} ≤ 2 := by
    simp only [linkDegree, singleton_subset_iff]
    exact through_five (fun F hf => s.uniform F (mem_filter.mp hf).1) fit small
  refine ⟨few, ?_⟩
  have split : E.filter ({x} ⊆ ·) ⊆
      (powersetCard 4 B).filter ({x} ⊆ ·) ∪ (extra E L R).filter ({x} ⊆ ·) := by
    intro F hf
    obtain ⟨mem, hit⟩ := mem_filter.mp hf
    by_cases inside : F ⊆ B
    · exact mem_union.mpr (.inl (mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨inside, s.uniform F mem⟩, hit⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr
      ⟨rest F mem (singleton_subset_iff.mp hit) inside, hit⟩))
  refine ((card_le_card split).trans (card_union_le _ _)).trans ?_
  rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr hx)
    (by simp), five, card_singleton]
  exact (Nat.add_le_add_left few _).trans (by decide)

/-- Extra cliques avoid all three shared points. Each of the four
remaining points belongs to at most two extra cliques and six in all. -/
theorem group_rim (s : Setup E H V) (g : Group H V L R) :
    (∀ F ∈ extra E L R, Disjoint F (L ∩ R)) ∧
    (∀ x ∈ rim L R, linkDegree (extra E L R) {x} ≤ 2) ∧
    (∀ x ∈ rim L R, linkDegree E {x} ≤ 6) := by
  have apart := extra_disjoint s g
  have bound (x) (hx : x ∈ rim L R) :
      linkDegree (extra E L R) {x} ≤ 2 ∧ linkDegree E {x} ≤ 6 := by
    obtain ⟨inside, out⟩ := mem_sdiff.mp hx
    rcases mem_union.mp inside with hl | hr
    · refine side_degree s g apart hl g.fiveL g.fullL inter_subset_left ?_
      exact fun F hf xf left => mem_filter.mpr ⟨hf, left,
        fun right => out (mem_inter.mpr ⟨hl, right xf⟩)⟩
    refine side_degree s g apart hr g.fiveR g.fullR inter_subset_right ?_
    exact fun F hf xf right => mem_filter.mpr ⟨hf,
      fun left => out (mem_inter.mpr ⟨left xf, hr⟩), right⟩
  exact ⟨apart, fun x hx => (bound x hx).1, fun x hx => (bound x hx).2⟩

end Stars.Eleven
