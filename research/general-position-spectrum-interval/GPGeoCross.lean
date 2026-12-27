import GPGeoDefs

/-!
# Geodesics through a terminal cut

No walk leaving u can reach a non-neighbor of e in W in fewer than
three steps. Thus a selected edge from a neighbor of e to a non-neighbor
would force both u and e out of the selection. In that case the remaining
selection on W is already too large to allow adjoining e as a sink.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V} {W K S : Finset V}
    {e u v r : V}

/-- The complementary path accounts for at most two selected points. -/
private theorem geo_floor (h : GeoHigh U W K e u D) (gen : General D S)
    (big : anchoredCap U e (insert e W) + K.card < S.card) :
    anchoredCap U e (insert e W) + K.card ≤ (S ∩ W).card + (S ∩ insert e K).card + 1 := by
  have sub : S ∩ insert e (W ∪ K) ⊆ (S ∩ W) ∪ (S ∩ insert e K) := by
    rw [← inter_union_distrib_left, union_insert]
  have part := (card_le_card sub).trans (card_union_le _ _)
  have := h.cut.path_count gen
  have := card_inter_add_card_sdiff S (insert e (W ∪ K))
  omega

/-- A walk of length two from u to r would need a common neighbor in
the terminal set. Separation leaves only e, which misses r. -/
private theorem geo_distance (g : GeoCut U W K e u) (h : GeoHigh U W K e u D)
    (rw : r ∈ W) (far : ¬ U e r) : ∀ k < 3, ¬ Walk D k u r := by
  intro k hk walk
  have near : ¬ U r u := g.sep r rw u g.uk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact disjoint_left.mp g.dis rw ((show u = r from walk) ▸ g.uk)
  · obtain ⟨a, ua, ar⟩ := walk
    have edge : D u r := (show a = r from ar) ▸ ua
    exact near ((g.sym u r).mp ((h.cut.o u r).1 edge))
  obtain ⟨a, ua, b, ab, br⟩ := walk
  have ar : D a r := (show b = r from br) ▸ ab
  have inside := h.cut.closed (mem_insert_of_mem (mem_union_right W g.uk)) ua
  rcases mem_insert.mp inside with rfl | elsewhere
  · exact far ((h.cut.o _ _).1 ar)
  rcases mem_union.mp elsewhere with aw | ak
  · exact g.sep a aw u g.uk ((g.sym u a).mp ((h.cut.o _ _).1 ua))
  exact g.sep r rw a ak ((g.sym a r).mp ((h.cut.o _ _).1 ar))

/-- If u and e are selected, no selected non-neighbor of e can be
reached from e by a directed two-edge walk. -/
theorem geo_block (g : GeoCut U W K e u) (h : GeoHigh U W K e u D)
    (gen : General D S) (us : u ∈ S) (es : e ∈ S)
    (_vw : v ∈ W) (ev : D e v) : ∀ r ∈ S ∩ W, ¬ U e r → ¬ D v r := by
  intro r hr far vr
  obtain ⟨rs, rw⟩ := mem_inter.mp hr
  have ue : u ≠ e := fun eq => g.ek (eq ▸ g.uk)
  have er : e ≠ r := fun eq => g.ew (eq ▸ rw)
  have ur : u ≠ r := fun eq => disjoint_left.mp g.dis rw (eq ▸ g.uk)
  exact gen u us e es r rs ue er ur
    ⟨1, 2, ⟨e, h.edge, rfl⟩, ⟨v, ev, r, vr, rfl⟩, geo_distance g h rw far⟩

/-- A selected edge across the two parts would exclude u and e by
general position, leaving enough selected points to exceed the
anchored capacity by adjoining e. -/
theorem geo_cross (g : GeoCut U W K e u) (h : GeoHigh U W K e u D)
    (gen : General D S) (big : anchoredCap U e (insert e W) + K.card < S.card)
    (out : ∀ x ∈ S ∩ W, U e x → D e x)
    (cross : ∀ r ∈ S ∩ W, ¬ U e r → ∀ n ∈ W, U e n → ¬ D r n) :
    ∀ n ∈ S ∩ W, U e n → ∀ r ∈ S ∩ W, ¬ U e r → ¬ U n r := by
  intro n hn near r hr far edge
  obtain ⟨ns, nw⟩ := mem_inter.mp hn
  obtain ⟨rs, rw⟩ := mem_inter.mp hr
  have nr := ((h.cut.o n r).2.2 edge).resolve_right (cross r hr far n nw near)
  have en := out n hn near
  have tr := general_transitive h.cut.o gen
  have es : e ∉ S := fun es => far ((h.cut.o _ _).1 (tr _ es _ ns _ rs en nr))
  have us : u ∉ S := by
    intro us
    have un : u ≠ n := fun eq => disjoint_left.mp g.dis nw (eq ▸ g.uk)
    have ne : n ≠ r := fun eq => far (eq ▸ near)
    have ur : u ≠ r := fun eq => disjoint_left.mp g.dis rw (eq ▸ g.uk)
    exact gen u us n ns r rs un ne ur
      ⟨2, 1, ⟨e, h.edge, n, en, rfl⟩, ⟨r, nr, rfl⟩, geo_distance g h rw far⟩
  have part : S ∩ insert e K ⊆ K.erase u := by
    intro x hx
    obtain ⟨xs, hit⟩ := mem_inter.mp hx
    exact mem_erase.mpr ⟨fun eq => us (eq ▸ xs),
      (mem_insert.mp hit).resolve_left (fun eq => es (eq ▸ xs))⟩
  have subtr : TransitiveOn D (S ∩ W) := fun _ x _ y _ z =>
    tr _ (inter_subset_left x) _ (inter_subset_left y) _ (inter_subset_left z)
  obtain ⟨F, orient, trans, _, sink⟩ := insert_sink g.sym g.loopless h.cut.o subtr e
    (by
      intro x hx _ y hy xy ye
      apply (g.sym x e).mpr
      by_contra ex
      exact cross x hx ex y (mem_inter.mp hy).2 ((g.sym y e).mp ye) xy)
  have bound := anchored_le (insert_subset_insert e (show S ∩ W ⊆ W from inter_subset_right))
    (show Anchored U e (insert e (S ∩ W)) from
      ⟨F, orient, trans, fun _ x _ => sink x⟩)
  rw [card_insert_of_notMem (fun hit => es (mem_inter.mp hit).1)] at bound
  have := geo_floor h gen big
  have := card_le_card part
  have := card_erase_add_one g.uk
  omega

/-- Losing two on W forces equality in the path and clique bounds.
Thus u and e both occur and any selected neighbor n of e would
force the forbidden arc from u to n by transitivity. -/
theorem geo_count (g : GeoCut U W K e u) (h : GeoHigh U W K e u D)
    (gen : General D S) (big : anchoredCap U e (insert e W) + K.card < S.card)
    (out : ∀ x ∈ S ∩ W, U e x → D e x)
    (small : (S ∩ W).card + 2 ≤ anchoredCap U e (insert e W)) :
    u ∈ S ∧ e ∈ S ∧ (S ∩ W).card + 2 = anchoredCap U e (insert e W) ∧
      ∀ n ∈ S ∩ W, ¬ U e n := by
  have lower := geo_floor h gen big
  have size := card_insert_of_notMem g.ek
  have sub : S ∩ insert e K ⊆ insert e K := inter_subset_right
  have upper := card_le_card sub
  have full := inter_eq_right.mp (eq_of_subset_of_card_le sub (by omega))
  have us := full (mem_insert_of_mem g.uk)
  have es := full (mem_insert_self ..)
  refine ⟨us, es, by omega, ?_⟩
  intro n hn near
  have un := general_transitive h.cut.o gen _ us _ es _ (mem_inter.mp hn).1 h.edge (out n hn near)
  exact g.sep n (mem_inter.mp hn).2 u g.uk ((g.sym u n).mp ((h.cut.o _ _).1 un))

end GPInterval.Rank.Pair
