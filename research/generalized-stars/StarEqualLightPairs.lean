import StarElevenPairs
import StarElevenLift
import StarTenTriangles

/-!
# Two points outside a seven-point neighbourhood

If a point is in six four-sets, its link contains six triples.
Their pair shadow has at least nine edges, at least five of which
avoid any specified point. These two bounds cannot hold at both
points outside a full seven-point neighbourhood on nine points.
-/

namespace Stars.Eleven.Light
open Finset

variable {A : Type*} [DecidableEq A] {E H F : Finset (Finset A)}
    {V : Finset A} {x y z : A}

theorem degree_sum {r : ℕ} (u : Uniform E r) (sub : ∀ F ∈ E, F ⊆ V) :
    ∑ v ∈ V, linkDegree E {v} = E.card * r := by
  have total := sum_linkDegree_on u 1 V sub
  rw [powersetCard_one, sum_map, Nat.choose_one_right] at total
  exact total

/-- Four edges support at most one triple avoiding z. Each triple
through z uses a distinct opposite edge, so at most five triples
in all would be possible with only four edges avoiding z. -/
private theorem five_away (u : Uniform F 3) (big : 6 ≤ F.card)
    (cover : F.biUnion (powersetCard 2) ⊆ E) (z : A) :
    5 ≤ (E.filter (z ∉ ·)).card := by
  let J := E.filter (z ∉ ·)
  have through : linkFamily F {z} ⊆ J := by
    intro P hp
    have two := KK.link_uniform u z P hp
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨cover (mem_biUnion.mpr ⟨T, (mem_filter.mp ht).1,
      mem_powersetCard.mpr ⟨sdiff_subset, two⟩⟩), by simp⟩
  have away : (F.filter (z ∉ ·)).biUnion (powersetCard 2) ⊆ J := by
    intro P hp
    obtain ⟨T, ht, pt⟩ := mem_biUnion.mp hp
    obtain ⟨mem, out⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨cover (mem_biUnion.mpr ⟨T, mem, pt⟩),
      fun h => out ((mem_powersetCard.mp pt).1 h)⟩
  by_contra! few
  have uniform : Uniform (F.filter (z ∉ ·)) 3 := fun T ht => u T (mem_filter.mp ht).1
  have one : (F.filter (z ∉ ·)).card ≤ 1 :=
    kk_bound_of_lt_next (u := 2) (t := 3) (by decide) (by decide) (by decide)
      uniform ((card_le_card away).trans_lt few)
  have := (card_le_card through).trans_lt few
  have := KK.split_card F z
  omega

private def star (H : Finset (Finset A)) (y : A) := H.filter ({y} ⊆ ·)

/-- At least nine triples through y, including at least five that miss z. -/
private theorem many_at (s : Setup E H V) (rich : 6 ≤ linkDegree E {y}) (ne : y ≠ z) :
    9 ≤ (star H y).card ∧ 5 ≤ (star H y \ star H z).card := by
  obtain ⟨u, graph⟩ := setup_graph s y
  rw [← linkFamily_card] at rich
  have need : 9 ≤ (linkFamily H {y}).card := by
    rw [← graph]
    exact Ten.two_more (t := 4) u (by decide) rich
  rw [linkFamily_card] at need
  have sub : (linkFamily H {y}).filter (z ∉ ·) ⊆
      (star H y \ star H z).image (· \ {y}) := by
    intro P hp
    obtain ⟨mem, out⟩ := mem_filter.mp hp
    obtain ⟨T, ht, rfl⟩ := mem_image.mp mem
    refine mem_image.mpr ⟨T, mem_sdiff.mpr ⟨ht, ?_⟩, rfl⟩
    intro h
    exact out (mem_sdiff.mpr ⟨singleton_subset_iff.mp (mem_filter.mp h).2,
      fun e => ne (mem_singleton.mp e).symm⟩)
  exact ⟨need, (five_away u rich graph.subset z).trans ((card_le_card sub).trans card_image_le)⟩

/-- The triples through a point and the opposite triples in its
four-sets form disjoint subfamilies in its closed neighbourhood. -/
private theorem inside (s : Setup E H V) (x : A) :
    linkDegree H {x} + linkDegree E {x} ≤
      (H.filter (· ⊆ insert x (nbr E x))).card := by
  have inc : star H x ∪ linkFamily E {x} ⊆ H.filter (· ⊆ insert x (nbr E x)) := by
    intro T ht
    rcases mem_union.mp ht with h | h
    · obtain ⟨mem, hit⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem, s.host_nbr mem (singleton_subset_iff.mp hit)⟩
    have sub : T ⊆ nbr E x := subset_biUnion_of_mem id h
    refine mem_filter.mpr ⟨?_, sub.trans (subset_insert _ _)⟩
    obtain ⟨F, hf, rfl⟩ := mem_image.mp h
    obtain ⟨ef, xf⟩ := mem_filter.mp hf
    rw [s.shadow]
    refine mem_biUnion.mpr ⟨F, ef, mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩⟩
    rw [card_sdiff_of_subset xf, s.uniform F ef, card_singleton]
  have dis : Disjoint (star H x) (linkFamily E {x}) := by
    refine disjoint_left.mpr ?_
    intro T hT ht
    have sub : T ⊆ nbr E x := subset_biUnion_of_mem id ht
    exact (mem_nbr.mp (sub (singleton_subset_iff.mp (mem_filter.mp hT).2))).1 rfl
  have bound := card_le_card inc
  rw [card_union_of_disjoint dis, linkFamily_card] at bound
  exact bound

/-- If both missed points have clique degree at least six, at least
fourteen host triples meet the pair. Summing the host degrees gives
an upper bound of thirteen for the same number. -/
private theorem light_pair (s : Setup E H V) (nine : V.card = 9)
    (many : 7 ≤ linkDegree E {x}) (full : linkDegree H {x} = 11)
    (hy : y ∈ V \ insert x (nbr E x)) (hz : z ∈ V \ insert x (nbr E x)) (ne : y ≠ z)
    (dy : 6 ≤ linkDegree E {y}) (dz : 6 ≤ linkDegree E {z}) : False := by
  have both : ({y,z} : Finset A) ⊆ V :=
    insert_subset (mem_sdiff.mp hy).1 (singleton_subset_iff.mpr (mem_sdiff.mp hz).1)
  have budget : H.card * 3 ≤ 77 + (star H y).card + (star H z).card := by
    have cost := sum_le_sum (s := V \ {y,z}) (fun v _ => s.cap v)
    rw [sum_const, card_sdiff_of_subset both, card_pair ne, nine, smul_eq_mul] at cost
    rw [← degree_sum s.host_uniform s.host_inside, ← sum_sdiff both, sum_pair ne]
    change _ ≤ 77 + linkDegree H {y} + linkDegree H {z}
    omega
  let M := star H y ∪ star H z
  let C := insert x (nbr E x)
  have inter : Disjoint (H.filter (· ⊆ C)) M := by
    refine disjoint_left.mpr ?_
    intro T ht h
    have sub := (mem_filter.mp ht).2
    rcases mem_union.mp h with t | t
    · exact (mem_sdiff.mp hy).2 (sub (singleton_subset_iff.mp (mem_filter.mp t).2))
    exact (mem_sdiff.mp hz).2 (sub (singleton_subset_iff.mp (mem_filter.mp t).2))
  have bound : (H.filter (· ⊆ C)).card + M.card ≤ H.card := by
    rw [← card_union_of_disjoint inter]
    exact card_le_card (union_subset (filter_subset _ _) (union_subset
      (filter_subset _ _) (filter_subset _ _)))
  have inner := inside s x
  change linkDegree H {x} + linkDegree E {x} ≤ (H.filter (· ⊆ C)).card at inner
  obtain ⟨ty, ay⟩ := many_at s dy ne
  obtain ⟨tz, az⟩ := many_at s dz ne.symm
  have first : (star H y \ star H z).card + (star H z).card = M.card := card_sdiff_add_card _ _
  have second : (star H z \ star H y).card + (star H y).card = M.card := by
    rw [card_sdiff_add_card, union_comm]
  omega

/-- On nine points each full seven-point neighbourhood misses a
point of clique degree at most five. -/
theorem misses_low (s : Setup E H V) (nine : V.card = 9)
    (hx : x ∈ V) (many : 7 ≤ linkDegree E {x})
    (full : linkDegree H {x} = 11) (six : (nbr E x).card = 6) :
    ∃ y ∈ V, linkDegree E {y} ≤ 5 ∧ y ∉ nbr E x := by
  have out : x ∉ nbr E x := fun h => (mem_nbr.mp h).1 rfl
  have two : (V \ insert x (nbr E x)).card = 2 := by
    rw [card_sdiff_of_subset (insert_subset hx (s.nbr_subset x)), nine,
      card_insert_of_notMem out, six]
  obtain ⟨y, hy, z, hz, ne⟩ := one_lt_card.mp (show 1 < (V \ insert x (nbr E x)).card by omega)
  by_contra! bad
  have large {a : A} (ha : a ∈ V \ insert x (nbr E x)) : 6 ≤ linkDegree E {a} :=
    le_of_not_gt fun h => (mem_sdiff.mp ha).2
      (mem_insert_of_mem (bad a (mem_sdiff.mp ha).1 (by omega)))
  exact light_pair s nine many full hy hz ne (large hy) (large hz)

end Stars.Eleven.Light
