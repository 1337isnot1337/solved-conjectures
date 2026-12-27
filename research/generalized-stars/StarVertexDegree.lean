import StarKKNext
import StarCliques

/-!
# Clique degrees and complete blocks

The lower shadow in a clique link fits inside the corresponding
host link. At a complete layer the Kruskal–Katona equality case
determines the link, and hence a whole block when the host rank
is no larger than the clique rank left in that link.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {E H : Finset (Finset A)}
    {P V X : Finset A} {i j r t D : ℕ}

private theorem clique_link_data (degree : linkDegree H P ≤ D)
    (low : i < j+1) (sub : E ⊆ cliques H j r) (hp : P.card = i) :
    Uniform (linkFamily E P) (r-i) ∧
      ((linkFamily E P).biUnion (powersetCard (j+1-i))).card ≤ D := by
  constructor
  · intro X hx
    obtain ⟨F, hf, rfl⟩ := mem_image.mp hx
    obtain ⟨ef, pf⟩ := mem_filter.mp hf
    rw [card_sdiff_of_subset pf, cliques_uniform H j r _ (sub ef), hp]
  refine (card_le_card ?_).trans ((linkFamily_card H P).trans_le degree)
  intro X hx
  obtain ⟨Y, hy, xy⟩ := mem_biUnion.mp hx
  obtain ⟨F, hf, rfl⟩ := mem_image.mp hy
  obtain ⟨ef, pf⟩ := mem_filter.mp hf
  obtain ⟨xf, sx⟩ := mem_powersetCard.mp xy
  have dis : Disjoint X P := disjoint_left.mpr fun _ hv => (mem_sdiff.mp (xf hv)).2
  have mem : X ∪ P ∈ H := (mem_filter.mp (sub ef)).2 (mem_powersetCard.mpr
    ⟨union_subset (xf.trans sdiff_subset) pf,
      by rw [card_union_of_disjoint dis, sx, hp]; omega⟩)
  refine mem_image.mpr ⟨X ∪ P, mem_filter.mpr ⟨mem, subset_union_right⟩, ?_⟩
  ext v
  simp only [mem_sdiff, mem_union]
  exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h, disjoint_left.mp dis h⟩⟩

/-- A complete link forces every host edge on the block. Even an edge
avoiding the prescribed set can be extended within the link. -/
private theorem complete_of_link {Y : Finset A}
    (room : j+1 ≤ r-i) (sub : E ⊆ cliques H j r) (onV : ∀ F ∈ E, F ⊆ V)
    (hp : P.card = i) (fit : r-i ≤ Y.card)
    (link : linkFamily E P = powersetCard (r-i) Y) :
    P ∪ Y ⊆ V ∧ (P ∪ Y).card = i + Y.card ∧ powersetCard (j+1) (P ∪ Y) ⊆ H := by
  have extend (S : Finset A) (sy : S ⊆ Y) (small : S.card ≤ r-i) :
      ∃ F ∈ E, P ⊆ F ∧ S ⊆ F \ P := by
    obtain ⟨D, sd, dy, size⟩ := exists_subsuperset_card_eq sy small fit
    have h : D ∈ linkFamily E P := by rw [link]; exact mem_powersetCard.mpr ⟨dy, size⟩
    obtain ⟨F, hf, rfl⟩ := mem_image.mp h
    exact ⟨F, (mem_filter.mp hf).1, (mem_filter.mp hf).2, sd⟩
  obtain ⟨F, hf, pf, _⟩ := extend ∅ (empty_subset _) (by simp)
  have inside : Y ⊆ V \ P := by
    intro y hy
    obtain ⟨G, hg, _, yg⟩ := extend {y} (singleton_subset_iff.mpr hy) (by rw [card_singleton]; omega)
    exact sdiff_subset_sdiff (onV G hg) (Subset.refl P) (singleton_subset_iff.mp yg)
  have dis : Disjoint P Y := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (inside h')).2 h
  refine ⟨union_subset (pf.trans (onV F hf)) (inside.trans sdiff_subset),
    by rw [card_union_of_disjoint dis, hp], ?_⟩
  intro T ht
  obtain ⟨tx, size⟩ := mem_powersetCard.mp ht
  obtain ⟨G, hg, pg, subG⟩ := extend (T ∩ Y) inter_subset_right
    ((card_le_card inter_subset_left).trans (size.trans_le room))
  refine (mem_filter.mp (sub hg)).2 (mem_powersetCard.mpr ⟨?_, size⟩)
  intro x hx
  exact (mem_union.mp (tx hx)).elim (fun h => pg h)
    fun h => (mem_sdiff.mp (subG (mem_inter.mpr ⟨hx, h⟩))).1

omit [Fintype A] in
private theorem complete_closed
    (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ t.choose (j+1-i))
    (low : i < j+1) (size : X.card = i+t) (full : powersetCard (j+1) X ⊆ H) :
    ∀ F ∈ H, i ≤ (F ∩ X).card → F ⊆ X := by
  intro F hf meet
  obtain ⟨Q, sub, hq⟩ := exists_subset_card_eq meet
  have qx := sub.trans inter_subset_right
  have inc : (powersetCard (j+1) X).filter (Q ⊆ ·) ⊆ H.filter (Q ⊆ ·) := by
    intro T ht
    exact mem_filter.mpr ⟨full (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩
  have eq := eq_of_subset_of_card_le inc (by
    rw [card_filter_powersetCard_subset _ _ _ qx (by omega), size, hq, Nat.add_sub_cancel_left]
    exact degree Q hq)
  have hit : F ∈ H.filter (Q ⊆ ·) := mem_filter.mpr ⟨hf, sub.trans inter_subset_left⟩
  rw [← eq] at hit
  exact (mem_powersetCard.mp (mem_filter.mp hit).1).1

private theorem clique_closed (low : i < j+1) (high : j+1 ≤ r)
    (closed : ∀ F ∈ H, i ≤ (F ∩ X).card → F ⊆ X) :
    ∀ T ∈ cliques H j r, i ≤ (T ∩ X).card → T ⊆ X := by
  intro T ht meet x hx
  obtain ⟨Q, sub, hq⟩ := exists_subset_card_eq meet
  have lt := card_insert_le x Q
  obtain ⟨F, inc, ft, size⟩ := exists_subsuperset_card_eq
    (insert_subset hx (sub.trans inter_subset_left)) (show (insert x Q).card ≤ j+1 by omega)
    (high.trans_eq (cliques_uniform H j r T ht).symm)
  have hf := (mem_filter.mp ht).2 (mem_powersetCard.mpr ⟨ft, size⟩)
  have qf : Q ⊆ F := (subset_insert x Q).trans inc
  exact closed F hf (hq.ge.trans (card_le_card (subset_inter qf (sub.trans inter_subset_right))))
    (inc (mem_insert_self ..))

/-- The bound uses the cap at the prescribed set alone. -/
theorem clique_codegree (degree : linkDegree H P ≤ t.choose (j+1-i))
    (low : i < j+1) (high : j+1 < r) (fit : r ≤ i+t)
    (sub : E ⊆ cliques H j r) (hp : P.card = i) :
    linkDegree E P ≤ t.choose (r-i) := by
  obtain ⟨u, small⟩ := clique_link_data degree low sub hp
  rw [← linkFamily_card]
  exact kk_bound (by omega) (by omega) (by omega) u small

/-- A cap below the first higher shadow size gives the same upper bound. -/
theorem clique_codegree_next (degree : linkDegree H P ≤ D)
    (room : D < t.choose (j+1-i) + (r-i-1).choose (j+1-i-1))
    (low : i < j+1) (high : j+1 < r) (fit : r ≤ i+t)
    (sub : E ⊆ cliques H j r) (hp : P.card = i) :
    linkDegree E P ≤ t.choose (r-i) := by
  obtain ⟨u, small⟩ := clique_link_data degree low sub hp
  rw [← linkFamily_card]
  exact kk_bound_of_lt_next (by omega) (by omega) (by omega) u (small.trans_lt room)

/-- At the maximum the link consists of all sets on t points. -/
theorem clique_link_complete (degree : linkDegree H P ≤ t.choose (j+1-i))
    (low : i < j+1) (high : j+1 < r) (fit : r ≤ i+t)
    (sub : E ⊆ cliques H j r) (hp : P.card = i)
    (sat : linkDegree E P = t.choose (r-i)) :
    ∃ Y : Finset A, Y.card = t ∧ linkFamily E P = powersetCard (r-i) Y := by
  obtain ⟨u, small⟩ := clique_link_data degree low sub hp
  exact kk_eq_on (by omega) (by omega) (by omega) u small (by rw [linkFamily_card, sat])

/-- If the entire host rank fits in the residual clique rank, a full
link on an i-set forces a complete block. Intersections in at least
i vertices cannot cross its boundary. -/
theorem clique_codegree_block
    (degree : ∀ Q : Finset A, Q.card = i → linkDegree H Q ≤ t.choose (j+1-i))
    (pos : 1 ≤ i) (low : i < j+1) (room : j+1 ≤ r-i) (fit : r ≤ i+t)
    (sub : E ⊆ cliques H j r) (onV : ∀ F ∈ E, F ⊆ V)
    (hp : P.card = i) (sat : linkDegree E P = t.choose (r-i)) :
    ∃ X ⊆ V, X.card = i+t ∧ P ⊆ X ∧ X.powersetCard (j+1) ⊆ H ∧
      X.powersetCard r ⊆ cliques H j r ∧
      (∀ T ∈ H, i ≤ (T ∩ X).card → T ⊆ X) ∧
      ∀ T ∈ cliques H j r, i ≤ (T ∩ X).card → T ⊆ X := by
  obtain ⟨Y, sy, link⟩ := clique_link_complete (degree P hp) low (by omega) fit sub hp sat
  obtain ⟨inside, size, full⟩ := complete_of_link room sub onV hp (by omega) link
  rw [sy] at size
  have closed := complete_closed degree low size full
  refine ⟨P ∪ Y, inside, size, subset_union_left, full, ?_, closed,
    clique_closed low (by omega) closed⟩
  intro T ht
  obtain ⟨tx, sz⟩ := mem_powersetCard.mp ht
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, sz⟩, (powersetCard_mono tx).trans full⟩

theorem clique_vertex_degree
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ t.choose j)
    (low : 1 ≤ j) (high : j+1 < r) (fit : r ≤ t+1)
    (sub : E ⊆ cliques H j r) (x : A) : linkDegree E {x} ≤ t.choose (r-1) :=
  clique_codegree (i := 1) (by simpa using degree {x} (card_singleton x))
    (by omega) high (by omega) sub (card_singleton x)

theorem clique_vertex_degree_next
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ D)
    (room : D < t.choose j + (r-2).choose (j-1))
    (low : 1 ≤ j) (high : j+1 < r) (fit : r ≤ t+1)
    (sub : E ⊆ cliques H j r) (x : A) : linkDegree E {x} ≤ t.choose (r-1) :=
  clique_codegree_next (i := 1) (degree {x} (card_singleton x))
    (by simpa only [Nat.succ_sub_one, Nat.sub_sub] using room)
    (by omega) high (by omega) sub (card_singleton x)

/-- A vertex attaining the clique bound lies in a complete block with
no host edge or clique crossing its boundary. -/
theorem clique_vertex_block
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ t.choose j)
    (low : 1 ≤ j) (high : j+1 < r) (fit : r ≤ t+1)
    (sub : E ⊆ cliques H j r) (onV : ∀ F ∈ E, F ⊆ V)
    {x : A} (sat : linkDegree E {x} = t.choose (r-1)) :
    ∃ X ⊆ V, X.card = t+1 ∧ x ∈ X ∧ X.powersetCard (j+1) ⊆ H ∧
      X.powersetCard r ⊆ cliques H j r ∧
      (∀ T ∈ H, ¬ Disjoint T X → T ⊆ X) ∧
      ∀ T ∈ cliques H j r, ¬ Disjoint T X → T ⊆ X := by
  obtain ⟨X, xv, size, px, full, cl, host, closed⟩ :=
    clique_codegree_block (i := 1) (j := j) (t := t) (by simpa using degree)
      (by decide) (by omega) (by omega) (by omega) sub onV (card_singleton x) sat
  have hit (T : Finset A) (meet : ¬ Disjoint T X) : 1 ≤ (T ∩ X).card := by
    obtain ⟨y, yt, yx⟩ := not_disjoint_iff.mp meet
    exact card_pos.mpr ⟨y, mem_inter.mpr ⟨yt, yx⟩⟩
  exact ⟨X, xv, size.trans (Nat.add_comm _ _), singleton_subset_iff.mp px, full, cl,
    fun T ht meet => host T ht (hit T meet), fun T ht meet => closed T ht (hit T meet)⟩

end Stars
