import StarEqualOverlapDefs

/-!
# Counting incidences on the common neighbours

The eleven pairs in the link and the seven triples opposite a point
contribute forty-three incidences in its neighbourhood. When two
nonadjacent points are used, only opposite triples can occur twice.
-/

namespace Stars.Eleven.Light
open Finset

variable {A : Type*} [DecidableEq A] {E H F : Finset (Finset A)}
    {V N W : Finset A} {x z : A}

/-- Incidences of the family F on a specified set of points. -/
def incidences (F : Finset (Finset A)) (W : Finset A) :=
  ∑ T ∈ F, (T ∩ W).card

theorem incidences_sum (F : Finset (Finset A)) (W : Finset A) :
    incidences F W = ∑ v ∈ W, linkDegree F {v} := by
  simp only [incidences, inter_comm (s₂ := W), ← filter_mem_eq_inter, linkDegree,
    singleton_subset_iff, card_filter]
  exact sum_comm

theorem link_pairs_inside (s : Setup E H V) (x : A) :
    ∀ P ∈ linkFamily H {x}, P ⊆ nbr E x := by
  rw [← (setup_graph s x).2]
  intro P hp
  obtain ⟨T, ht, pt⟩ := mem_biUnion.mp hp
  exact (mem_powersetCard.mp pt).1.trans (subset_biUnion_of_mem id ht)

theorem patch_subset (s : Setup E H V) (x : A) : patch E H x ⊆ H := by
  refine union_subset (filter_subset _ _) ?_
  intro T ht
  have three := (setup_graph s x).1 T ht
  obtain ⟨F, hf, rfl⟩ := mem_image.mp ht
  rw [s.shadow]
  exact mem_biUnion.mpr ⟨F, (mem_filter.mp hf).1, mem_powersetCard.mpr ⟨sdiff_subset, three⟩⟩

private theorem split_patch (E H : Finset (Finset A)) (x : A) :
    Disjoint (H.filter ({x} ⊆ ·)) (linkFamily E {x}) := by
  refine disjoint_left.mpr ?_
  intro T h ht
  have inside : T ⊆ nbr E x := subset_biUnion_of_mem id ht
  exact (mem_nbr.mp (inside (singleton_subset_iff.mp (mem_filter.mp h).2))).1 rfl

theorem patch_card (E H : Finset (Finset A)) (x : A) :
    (patch E H x).card = linkDegree H {x} + linkDegree E {x} := by
  rw [patch, card_union_of_disjoint (split_patch E H x), linkFamily_card]
  rfl

private theorem opposite (s : Setup E H V) (ne : x ≠ z) (out : x ∉ nbr E z) :
    patch E H x ∩ patch E H z ⊆ linkFamily E {x} := by
  intro T ht
  obtain ⟨tx, tz⟩ := mem_inter.mp ht
  rcases mem_union.mp tx with h | h
  · have hit := singleton_subset_iff.mp (mem_filter.mp h).2
    have sub : T ⊆ insert z (nbr E z) := by
      rcases mem_union.mp tz with hz | hz
      · exact s.host_nbr (mem_filter.mp hz).1 (singleton_subset_iff.mp (mem_filter.mp hz).2)
      exact (show T ⊆ nbr E z from subset_biUnion_of_mem id hz).trans (subset_insert _ _)
    exact ((mem_insert.mp (sub hit)).elim ne out).elim
  exact h

theorem common_opposite (s : Setup E H V) (ne : x ≠ z) (apart : z ∉ nbr E x) :
    patch E H x ∩ patch E H z ⊆ linkFamily E {x} ∧
    patch E H x ∩ patch E H z ⊆ linkFamily E {z} := by
  have out : x ∉ nbr E z := by
    intro h
    obtain ⟨_, F, hf, zf, xf⟩ := mem_nbr.mp h
    exact apart (mem_nbr.mpr ⟨ne.symm, F, hf, xf, zf⟩)
  refine ⟨opposite s ne out, ?_⟩
  rw [inter_comm]
  exact opposite s ne.symm apart

private theorem incidence_partition {k : ℕ} (u : Uniform F k) (sub : ∀ T ∈ F, T ⊆ N)
    (W : Finset A) : incidences F (N \ W) + incidences F W = F.card * k := by
  rw [incidences, incidences, ← sum_add_distrib]
  apply sum_const_nat
  intro T ht
  rw [← inter_sdiff_assoc, inter_eq_left.mpr (sub T ht), card_sdiff_add_card_inter, u T ht]

private theorem incidence_link (H : Finset (Finset A)) (out : x ∉ W) :
    incidences (H.filter ({x} ⊆ ·)) W = incidences (linkFamily H {x}) W := by
  have inj : Set.InjOn (· \ {x}) (↑(H.filter ({x} ⊆ ·)) : Set (Finset A)) :=
    injOn_of_card_image_eq (linkFamily_card H {x})
  rw [incidences, incidences, linkFamily, sum_image inj]
  refine sum_congr rfl fun T _ => congrArg card ?_
  ext y
  simp only [mem_inter, mem_sdiff, mem_singleton]
  exact ⟨fun h => ⟨⟨h.1, fun e => out (e ▸ h.2)⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- The cost on the private neighbours, separated into pairs and triples. -/
def outsideCost (E H : Finset (Finset A)) (x : A) (W : Finset A) :=
  incidences (linkFamily H {x}) (nbr E x \ W) + incidences (linkFamily E {x}) (nbr E x \ W)

theorem cost_sum (s : Setup E H V) (dx : linkDegree E {x} = 7)
    (ex : linkDegree H {x} = 11) (sub : W ⊆ nbr E x) :
    outsideCost E H x W + incidences (patch E H x) W = 43 := by
  have out : x ∉ W := fun h => (mem_nbr.mp (sub h)).1 rfl
  have pairs := incidence_partition (KK.link_uniform s.host_uniform x) (link_pairs_inside s x) W
  have triples := incidence_partition (setup_graph s x).1
    (N := nbr E x) (fun _ h => subset_biUnion_of_mem id h) W
  rw [linkFamily_card, ex] at pairs
  rw [linkFamily_card, dx] at triples
  have inc : incidences (patch E H x) W =
      incidences (H.filter ({x} ⊆ ·)) W + incidences (linkFamily E {x}) W :=
    sum_union (split_patch E H x)
  rw [inc, incidence_link H out, outsideCost]
  omega

theorem shared_cost (s : Setup E H V) (x z : A) (W : Finset A) :
    incidences (patch E H x) W + incidences (patch E H z) W ≤
      W.card * 11 + (patch E H x ∩ patch E H z).card * 3 := by
  let B := patch E H x ∪ patch E H z
  let J := patch E H x ∩ patch E H z
  have budget : incidences B W ≤ W.card * 11 := by
    rw [incidences_sum]
    have sub : B ⊆ H := union_subset (patch_subset s x) (patch_subset s z)
    have atMost (v) (_ : v ∈ W) : linkDegree B {v} ≤ 11 :=
      (card_le_card (filter_subset_filter _ sub)).trans (s.cap v)
    exact (sum_le_sum atMost).trans_eq (by rw [sum_const, smul_eq_mul])
  have common : incidences J W ≤ J.card * 3 := by
    have row (T) (h : T ∈ J) : (T ∩ W).card ≤ 3 := (card_le_card inter_subset_left).trans_eq
      (s.host_uniform T (patch_subset s x (mem_inter.mp h).1))
    exact (sum_le_sum row).trans_eq (by rw [sum_const, smul_eq_mul])
  have add : incidences B W + incidences J W =
      incidences (patch E H x) W + incidences (patch E H z) W := sum_union_inter
  exact add.symm.trans_le (Nat.add_le_add budget common)

end Stars.Eleven.Light
