import StarVertexCliques

/-!
# Three four-cliques at a vertex of degree at most six

Count the host triples containing the vertex in each of the three
cliques. Inclusion-exclusion forces the three cliques onto five
vertices. No other four-clique can cross this five-set.
-/

namespace Stars
open Finset

private theorem union_three_count {A : Type*} [DecidableEq A] (F G K : Finset A) :
    (F ∪ G ∪ K).card + (F ∩ G).card + (F ∩ K).card + (G ∩ K).card =
      F.card + G.card + K.card + (F ∩ G ∩ K).card := by
  have h := card_union_add_card_inter F G
  have j := card_union_add_card_inter (F ∪ G) K
  have k := card_union_add_card_inter (F ∩ K) (G ∩ K)
  rw [union_inter_distrib_right] at j
  rw [show (F ∩ K) ∩ (G ∩ K) = F ∩ G ∩ K by ext; simp] at k
  omega

variable {A : Type*} [DecidableEq A] {F G K X : Finset A} {x : A}

/-- Host triples of the complete graph on F containing x. -/
def through (x : A) (F : Finset A) :=
  (powersetCard 3 F).filter ({x} ⊆ ·)

theorem through_count (hx : x ∈ F) :
    (through x F).card = (F.card - 1).choose 2 := by
  unfold through
  rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr hx)
    (by simp), card_singleton]

private theorem through_inter (x : A) (F G : Finset A) :
    through x F ∩ through x G = through x (F ∩ G) := by
  ext S
  simp only [through, powersetCard_inter, mem_inter, mem_filter]
  tauto

/-- Distinct four-sets have at most three common vertices. -/
theorem pair_small (a : F.card = 4) (b : G.card = 4) (ne : F ≠ G) :
    (F ∩ G).card ≤ 3 := by
  by_contra h
  exact ne ((eq_of_subset_of_card_le inter_subset_left (by omega : F.card ≤ (F ∩ G).card)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (by omega)))

/-- The sets of triples at x in two four-cliques share at most one member. -/
theorem meet_pair (a : F.card = 4) (b : G.card = 4) (ne : F ≠ G)
    (u : x ∈ F) (v : x ∈ G) :
    (through x F ∩ through x G).card ≤ 1 ∧
    (0 < (through x F ∩ through x G).card → (F ∩ G).card = 3) := by
  rw [through_inter, through_count (mem_inter.mpr ⟨u, v⟩)]
  have h := pair_small a b ne
  refine ⟨(Nat.choose_le_choose 2 (show (F ∩ G).card - 1 ≤ 2 by omega)).trans_eq
    (Nat.choose_self 2), ?_⟩
  intro pos
  have := Nat.choose_ne_zero_iff.mp pos.ne'
  omega

variable [Fintype A] {H E : Finset (Finset A)}

/-- Count all the triples through x in three cliques against the degree cap. -/
theorem through_three_cost {D : ℕ} (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ D)
    (u : x ∈ F) (v : x ∈ G) (w : x ∈ K) (f : F ∈ cliques H 2 4)
    (g : G ∈ cliques H 2 4) (k : K ∈ cliques H 2 4) :
    9 + (through x F ∩ through x G ∩ through x K).card ≤
      D + (through x F ∩ through x G).card + (through x F ∩ through x K).card +
        (through x G ∩ through x K).card := by
  have sub (Y : Finset A) (h : Y ∈ cliques H 2 4) :
      through x Y ⊆ H.filter ({x} ⊆ ·) :=
    fun _ he => mem_filter.mpr ⟨(mem_filter.mp h).2 (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  have cap := (card_le_card (union_subset (union_subset (sub _ f) (sub _ g)) (sub _ k))).trans
    (degree {x} (card_singleton x))
  have cnt := union_three_count (through x F) (through x G) (through x K)
  rw [through_count u, through_count v, through_count w,
    cliques_uniform _ _ _ _ f, cliques_uniform _ _ _ _ g, cliques_uniform _ _ _ _ k,
    show ((4 : ℕ) - 1).choose 2 = 3 by decide] at cnt
  omega

private theorem five_union (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 6)
    (u : x ∈ F) (v : x ∈ G) (w : x ∈ K) (f : F ∈ cliques H 2 4)
    (g : G ∈ cliques H 2 4) (k : K ∈ cliques H 2 4) (fg : F ≠ G) (fk : F ≠ K) (gk : G ≠ K) :
    (F ∪ G ∪ K).card = 5 := by
  have a := cliques_uniform H 2 4 F f
  have b := cliques_uniform H 2 4 G g
  have c := cliques_uniform H 2 4 K k
  have cnt := through_three_cost degree u v w f g k
  obtain ⟨ab, fab⟩ := meet_pair a b fg u v
  obtain ⟨ac, fac⟩ := meet_pair a c fk u w
  obtain ⟨bc, fbc⟩ := meet_pair b c gk v w
  have zero : (through x F ∩ through x G ∩ through x K).card = 0 := by omega
  rw [through_inter, through_inter, through_count (mem_inter.mpr ⟨mem_inter.mpr ⟨u, v⟩, w⟩),
    Nat.choose_eq_zero_iff] at zero
  have size := union_three_count F G K
  rw [fab (by omega), fac (by omega), fbc (by omega)] at size
  have pair := card_union_add_card_inter F G
  have inc := card_le_card (show F ∪ G ⊆ F ∪ G ∪ K from subset_union_left)
  have := pair_small a b fg
  omega

private theorem third_inside (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 6)
    (u : x ∈ F) (v : x ∈ G) (w : x ∈ K) (f : F ∈ cliques H 2 4)
    (g : G ∈ cliques H 2 4) (k : K ∈ cliques H 2 4) (fg : F ≠ G) :
    K ⊆ F ∪ G := by
  by_cases fk : F = K
  · subst K; exact subset_union_left
  by_cases gk : G = K
  · subst K; exact subset_union_right
  have five := five_union degree u v w f g k fg fk gk
  have a := cliques_uniform H 2 4 F f
  have b := cliques_uniform H 2 4 G g
  have := pair_small a b fg
  have := card_union_add_card_inter F G
  rw [eq_of_subset_of_card_le subset_union_left (show (F ∪ G ∪ K).card ≤ (F ∪ G).card by omega)]
  exact subset_union_right

/-- Three four-cliques through a point isolate a five-set. Every other
four-clique meeting the set is contained in it. -/
theorem triple_four_block (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 6)
    (sub : E ⊆ cliques H 2 4) {V : Finset A} (onV : ∀ F ∈ E, F ⊆ V)
    (heavy : 3 ≤ linkDegree E {x}) :
    ∃ X ⊆ V, X.card = 5 ∧ ∀ T ∈ cliques H 2 4, ¬ Disjoint T X → T ⊆ X := by
  obtain ⟨S, inc, sz⟩ := exists_subset_card_eq heavy
  obtain ⟨F, G, K, fg, fk, gk, rfl⟩ := card_eq_three.mp sz
  have mem (Y) (h : Y ∈ ({F, G, K} : Finset (Finset A))) :
      Y ∈ cliques H 2 4 ∧ x ∈ Y ∧ Y ⊆ V := by
    obtain ⟨hy, hyx⟩ := mem_filter.mp (inc h)
    exact ⟨sub hy, singleton_subset_iff.mp hyx, onV _ hy⟩
  obtain ⟨f, u, fv⟩ := mem F (by simp)
  obtain ⟨g, v, gv⟩ := mem G (by simp)
  obtain ⟨k, w, kv⟩ := mem K (by simp)
  have t := third_inside degree u v w f g k fg
  have five := five_union degree u v w f g k fg fk gk
  rw [union_eq_left.mpr t] at five
  refine ⟨F ∪ G, union_subset fv gv, five, ?_⟩
  intro T hT meet
  obtain ⟨y, yt, hit⟩ := not_disjoint_iff.mp meet
  rcases mem_union.mp hit with yf | yg
  · rcases mem_union.mp (third_inside degree v w u g k f gk yf) with yg | yk
    · exact third_inside degree yf yg yt f g hT fg
    exact (third_inside degree yf yk yt f k hT fk).trans (union_subset subset_union_left t)
  rcases mem_union.mp (third_inside degree u w v f k g fk yg) with yf | yk
  · exact third_inside degree yf yg yt f g hT fg
  exact (third_inside degree yg yk yt g k hT gk).trans (union_subset subset_union_right t)

end Stars
