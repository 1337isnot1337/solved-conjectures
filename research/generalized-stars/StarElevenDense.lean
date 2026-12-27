import StarElevenFive
import StarElevenFan
import StarElevenSupport
import StarElevenNeighbors
import StarElevenCompact
import StarElevenLift

/-!
# Seven or eight four-sets at one point

The pair shadow of the link is the graph of host triples through x.
Seven triangles force eleven edges unless five vertices already support
seven triangles. In the latter case adjoining x gives a removable set.

Among all graph triangles, choose a vertex y lying in at least five.
The set W of y and the endpoints of the corresponding opposite edges
has at least five vertices. If W has five, at most one triangle of the
family leaves W. Otherwise at most six edges avoid y, and at most two
triangles of the family avoid y. Equality gives two complete four-sets
in the link, and hence two complete five-sets in the host.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {F G E H : Finset (Finset A)}
    {V : Finset A} {x y : A}

/-- Every triangle through y gives an opposite edge. Triangles avoiding
y use only edges avoiding y. -/
private theorem split_graph (u : Uniform F 3) (cover : F.biUnion (powersetCard 2) ⊆ G)
    (y : A) :
    linkFamily F {y} ⊆ G.filter (y ∉ ·) ∧
    F.filter (y ∉ ·) ⊆ cliques (G.filter (y ∉ ·)) 1 3 := by
  constructor
  · intro P hp
    have two := KK.link_uniform u y P hp
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨cover (mem_biUnion.mpr ⟨T, (mem_filter.mp ht).1,
      mem_powersetCard.mpr ⟨sdiff_subset, two⟩⟩), by simp⟩
  intro T ht
  obtain ⟨mem, out⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, u T mem⟩, ?_⟩
  intro P hp
  exact mem_filter.mpr ⟨cover (mem_biUnion.mpr ⟨T, mem, hp⟩),
    fun h => out ((mem_powersetCard.mp hp).1 h)⟩

private theorem shape (u : Uniform F 3) (shadow : F.biUnion (powersetCard 2) = G)
    (size : G.card = 11) (rich : 7 ≤ F.card)
    (sparse : ∀ W : Finset A, W.card = 5 → (F.filter (· ⊆ W)).card ≤ 6)
    (many : 5 ≤ linkDegree (cliques G 1 3) {y}) :
    (F.biUnion id).card = 6 ∧
    (8 ≤ F.card → F.card = 8 ∧ ∃ L R : Finset A, L.card = 4 ∧ R.card = 4 ∧ L ≠ R ∧
      powersetCard 3 L ⊆ F ∧ powersetCard 3 R ⊆ F) := by
  have cover : F.biUnion (powersetCard 2) ⊆ G := shadow.subset
  have graph : G ⊆ powersetCard 2 (F.biUnion id) := by
    rw [← shadow]
    intro P hp
    obtain ⟨T, ht, pt⟩ := mem_biUnion.mp hp
    exact powersetCard_mono (subset_biUnion_of_mem id ht) pt
  have low : 6 ≤ (F.biUnion id).card := by
    by_contra! small
    have le := card_le_card graph
    rw [card_powersetCard, size] at le
    have : (F.biUnion id).card.choose 2 ≤ 10 :=
      Nat.choose_le_choose 2 (show (F.biUnion id).card ≤ 5 by omega)
    omega
  obtain ⟨W, five, cost, rest, vertices⟩ := fan_bound (le_of_eq size) many
  obtain ⟨points, count, near⟩ := spare_edges (W := W) u cover (by omega)
  by_cases small : W.card = 5
  · have := sparse W small
    exact ⟨by omega, fun h => by omega⟩
  let J := G.filter (y ∉ ·)
  change J.card + W.card ≤ 12 at rest
  change W.card ≤ (J.biUnion id).card + 1 at vertices
  have edges : Uniform J 2 := fun P hp => (mem_powersetCard.mp
    (graph (mem_filter.mp hp).1)).2
  obtain ⟨through, away⟩ := split_graph u cover y
  change linkFamily F {y} ⊆ J at through
  change F.filter (y ∉ ·) ⊆ cliques J 1 3 at away
  have first := card_le_card through
  have second := card_le_card away
  have split := KK.split_card F y
  obtain ⟨few, exactSize⟩ := neighbors_bound edges (by omega) (by omega)
  have six : J.card = 6 := by
    by_contra! lt
    have nt : (cliques J 1 3).card < 2 := lt_of_not_ge (mt exactSize lt)
    omega
  have support := near (by omega)
  refine ⟨by omega, fun eight => ⟨by omega, ?_⟩⟩
  have all := eq_of_subset_of_card_le through (by omega)
  apply two_blocks (y := y) u (by omega)
  rw [all]
  intro P hp
  obtain ⟨T, ht, pt⟩ := mem_biUnion.mp hp
  exact (mem_filter.mp (away ht)).2 pt

private theorem classify (s : Setup E H V)
    (sparse : ∀ W : Finset A, W.card = 5 →
      ((linkFamily E {x}).filter (· ⊆ W)).card ≤ 6)
    (many : 7 ≤ linkDegree E {x}) :
    (linkDegree H {x} = 11 ∧ (nbr E x).card = 6) ∧
    (8 ≤ linkDegree E {x} → linkDegree E {x} = 8 ∧ ∃ L R, Group H V L R) := by
  let F := linkFamily E {x}
  let G := linkFamily H {x}
  obtain ⟨u, shadow⟩ := setup_graph s x
  change Uniform F 3 at u
  change F.biUnion (powersetCard 2) = G at shadow
  have rich : 7 ≤ F.card := many.trans_eq (linkFamily_card E {x}).symm
  have cap : G.card ≤ 11 := (linkFamily_card H {x}).trans_le (s.degree _ (card_singleton _))
  change ∀ W : Finset A, W.card = 5 → (F.filter (· ⊆ W)).card ≤ 6 at sparse
  have size : G.card = 11 := by
    by_contra! h
    have five := (Ten.triangle_support u rich (by rw [shadow]; omega)).1
    have few := sparse _ five
    have all : F.filter (· ⊆ F.biUnion id) = F :=
      filter_true_of_mem fun _ hp => subset_biUnion_of_mem id hp
    rw [all] at few
    omega
  have edges : Uniform G 2 := by
    rw [← shadow]
    intro P hp
    obtain ⟨_, _, pt⟩ := mem_biUnion.mp hp
    exact (mem_powersetCard.mp pt).2
  have sub : F ⊆ cliques G 1 3 := fun T ht => mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _, u T ht⟩,
      (subset_biUnion_of_mem (powersetCard 2) ht).trans shadow.subset⟩
  obtain ⟨y, hit⟩ := five_triangles edges cap (rich.trans (card_le_card sub))
  obtain ⟨six, full⟩ := shape u shadow size rich sparse hit
  refine ⟨⟨(linkFamily_card H {x}).symm.trans size, six⟩, ?_⟩
  intro eight
  obtain ⟨eq, L, R, lc, rc, ne, left, right⟩ :=
    full (eight.trans_eq (linkFamily_card E {x}).symm)
  have two := block_inter six sparse lc rc ne left right
  exact ⟨(linkFamily_card E {x}).symm.trans eq, lift_group s lc rc two left right⟩

private theorem stuck_sparse (s : Setup E H V) (stuck : ¬ Removable E V)
    (W : Finset A) (five : W.card = 5) :
    ((linkFamily E {x}).filter (· ⊆ W)).card ≤ 6 := by
  by_contra! h
  exact stuck (compact_remove (x := x) s five h)

/-- If every six-set costs at least fifteen to delete and none is
complete, the same local classification holds as for a family with
no removable six-set. -/
theorem equal_classify (s : Setup E H V)
    (notFull : ∀ C ⊆ V, C.card = 6 → ¬ powersetCard 3 C ⊆ H)
    (strict : ∀ C ⊆ V, C.card = 6 → 15 ≤ (E.filter fun T => ¬ Disjoint T C).card)
    (many : 7 ≤ linkDegree E {x}) :
    (linkDegree H {x} = 11 ∧ (nbr E x).card = 6) ∧
    (8 ≤ linkDegree E {x} → linkDegree E {x} = 8 ∧ ∃ L R, Group H V L R) := by
  refine classify s ?_ many
  intro W five
  by_contra! crowded
  obtain ⟨C, sub, six, _, full⟩ := compact_loss s five crowded
  exact notFull C sub six (full (strict C sub six))

/-- A high point in a family with no removable set has six neighbors
and uses all eleven places in the host. -/
theorem high (s : Setup E H V) (stuck : ¬ Removable E V) (many : 7 ≤ linkDegree E {x}) :
    linkDegree H {x} = 11 ∧ (nbr E x).card = 6 :=
  (classify s (stuck_sparse s stuck) many).1

/-- Eight four-sets through a point force two complete host five-sets
meeting in a triple. A ninth four-set through the point is impossible. -/
theorem eight (s : Setup E H V) (stuck : ¬ Removable E V) (many : 8 ≤ linkDegree E {x}) :
    linkDegree E {x} = 8 ∧ ∃ L R, Group H V L R :=
  (classify (x := x) s (stuck_sparse s stuck) (by omega)).2 many

end Stars.Eleven
