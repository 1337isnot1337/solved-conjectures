import StarEqualOverlapLocal
import StarEqualSpace

/-!
# Two nonadjacent points in seven four-sets each

On five common neighbours the incidence bound would force all seven
opposite triples to be common. On four common neighbours even one such
triple would leave too few incidences available on the private points.
Thus the two families of eighteen triples partition the host.
-/

namespace Stars.Eleven.Light
open Finset

variable {A : Type*} [DecidableEq A] {E H J : Finset (Finset A)} {V W : Finset A} {x z : A}

/-- A nonempty family of triples on four points covers three pairs if
it has one member and at least five pairs if it has two or more. -/
private theorem penalty (u : Uniform J 3) (inside : ∀ T ∈ J, T ⊆ W)
    (four : W.card = 4) (pos : 0 < J.card) :
    J.card + 4 < 2 * (J.biUnion (powersetCard 2)).card := by
  have sub : J ⊆ powersetCard 3 W := fun T h => mem_powersetCard.mpr ⟨inside T h, u T h⟩
  have atMost := card_le_card sub
  rw [card_powersetCard, four] at atMost
  change J.card ≤ 4 at atMost
  by_cases one : J.card = 1
  · obtain ⟨T, ht⟩ := card_pos.mp pos
    have le := card_le_card (subset_biUnion_of_mem (powersetCard 2) ht)
    rw [card_powersetCard, u T ht] at le
    change 3 ≤ _ at le
    omega
  have many : 5 ≤ (J.biUnion (powersetCard 2)).card :=
    kk_next (t := 3) (u := 2) (by decide) (by decide) (by decide) u
      (by change 1 < J.card; omega)
  omega

private theorem exhaust (s : Setup E H V) (ten : V.card = 10)
    (dx : linkDegree E {x} = 7) (dz : linkDegree E {z} = 7)
    (ex : linkDegree H {x} = 11) (ez : linkDegree H {z} = 11)
    (dis : Disjoint (patch E H x) (patch E H z)) :
    H = patch E H x ∪ patch E H z := by
  have total := sum_le_sum (s := V) fun v _ => s.cap v
  rw [degree_sum s.host_uniform s.host_inside, sum_const, ten, smul_eq_mul] at total
  symm
  apply eq_of_subset_of_card_le (union_subset (patch_subset s x) (patch_subset s z))
  rw [card_union_of_disjoint dis, patch_card, patch_card, dx, dz, ex, ez]
  omega

/-- The four common neighbours and all incidences are forced.
Each of the two points contributes half of the host triples. -/
theorem overlap (s : Setup E H V) (ten : V.card = 10) (count : E.card = 16)
    (light : ∀ y ∈ V, linkDegree E {y} ≤ 7) (hx : x ∈ V) (hz : z ∈ V)
    (ne : x ≠ z) (apart : z ∉ nbr E x)
    (dx : linkDegree E {x} = 7) (dz : linkDegree E {z} = 7)
    (ex : linkDegree H {x} = 11) (ez : linkDegree H {z} = 11)
    (nx : (nbr E x).card = 6) (nz : (nbr E z).card = 6) :
    Tight E H x (nbr E x ∩ nbr E z) ∧ Tight E H z (nbr E x ∩ nbr E z) ∧
    Disjoint (patch E H x) (patch E H z) ∧ H = patch E H x ∪ patch E H z := by
  let W := nbr E x ∩ nbr E z
  let J := patch E H x ∩ patch E H z
  have wx : W ⊆ nbr E x := inter_subset_left
  have wz : W ⊆ nbr E z := inter_subset_right
  obtain ⟨jx, jz⟩ := common_opposite s ne apart
  have inside (T) (h : T ∈ J) : T ⊆ W :=
    subset_inter (subset_biUnion_of_mem id (jx h)) (subset_biUnion_of_mem id (jz h))
  have inc : 86 ≤ outsideCost E H x W + outsideCost E H z W + W.card * 11 + J.card * 3 := by
    have a := cost_sum s dx ex wx
    have b := cost_sum s dz ez wz
    have c := shared_cost s x z W
    unfold J
    omega
  have four : W.card = 4 := by
    obtain ⟨lo, hi⟩ := space s ten count light hx hz ne apart dx dz nx nz
    by_contra bad
    have five : W.card = 5 := by unfold W at *; omega
    obtain ⟨left, small⟩ := cost_five (J := J) s dx nx wx five jx inside
    obtain ⟨right, _⟩ := cost_five (J := J) s dz nz wz five jz inside
    omega
  obtain ⟨left, left', tx⟩ := cost_four (J := J) s dx ex nx wx four jx inside
  obtain ⟨right, right', tz⟩ := cost_four (J := J) s dz ez nz wz four jz inside
  have empty : J.card = 0 := by
    by_contra! bad
    have u : Uniform J 3 := fun T h => (setup_graph s x).1 T (jx h)
    have := penalty u inside four (Nat.pos_of_ne_zero bad)
    omega
  have dis : Disjoint (patch E H x) (patch E H z) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp empty)
  exact ⟨tx (by omega), tz (by omega), dis, exhaust s ten dx dz ex ez dis⟩

end Stars.Eleven.Light
