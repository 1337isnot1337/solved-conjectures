import StarEqualOverlapInc

/-!
# Bounding the cost on one or two private neighbours

A common triple and each of its three pairs avoid the private
neighbours. With two private neighbours only one pair and at most
four opposite triples can charge both of them.
-/

namespace Stars.Eleven.Light
open Finset

variable {A : Type*} [DecidableEq A] {E H F J : Finset (Finset A)}
    {V N W X : Finset A} {x : A} {k : ℕ}

private theorem containing (u : Uniform F k) (inside : ∀ T ∈ F, T ⊆ N) (sub : X ⊆ N) :
    linkDegree F X ≤ (N.card - X.card).choose (k - X.card) := by
  have sub' : linkFamily F X ⊆ powersetCard (k - X.card) (N \ X) := by
    intro T h
    obtain ⟨U, hu, rfl⟩ := mem_image.mp h
    obtain ⟨mem, xu⟩ := mem_filter.mp hu
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (inside U mem) Subset.rfl,
      by rw [card_sdiff_of_subset xu, u U mem]⟩
  have h := card_le_card sub'
  rwa [linkFamily_card, card_powersetCard, card_sdiff_of_subset sub] at h

private theorem pair_limit (s : Setup E H V) (six : (nbr E x).card = 6)
    (sub : X ⊆ nbr E x) : incidences (linkFamily H {x}) X ≤ X.card * 5 := by
  rw [incidences_sum]
  have row (v) (h : v ∈ X) : linkDegree (linkFamily H {x}) {v} ≤ 5 := by
    have bound := containing (KK.link_uniform s.host_uniform x) (link_pairs_inside s x)
      (singleton_subset_iff.mpr (sub h))
    rw [six, card_singleton] at bound
    exact bound
  exact (sum_le_sum row).trans_eq (by rw [sum_const, smul_eq_mul])

private theorem avoid_bound (sub : J ⊆ F) (inside : ∀ T ∈ J, T ⊆ W)
    (small : X.card ≤ 2) (dis : Disjoint X W) :
    incidences F X + J.card ≤ F.card + (if X.card = 2 then linkDegree F X else 0) := by
  let B := if X.card = 2 then F.filter (X ⊆ ·) else ∅
  have row (T) (h : T ∈ F) : (T ∩ X).card + (if T ∈ J then 1 else 0) ≤
      1 + (if T ∈ B then 1 else 0) := by
    by_cases hit : T ∈ J
    · have empty : Disjoint T X := dis.symm.mono_left (inside T hit)
      rw [disjoint_iff_inter_eq_empty.mp empty, card_empty, ite_eq_left hit]
      omega
    rw [ite_eq_right hit]
    have bound : (T ∩ X).card ≤ X.card := card_le_card inter_subset_right
    by_cases two : X.card = 2
    · by_cases full : (T ∩ X).card = 2
      · have all : X ⊆ T := inter_eq_right.mp
          (eq_of_subset_of_card_le inter_subset_right (by omega))
        have mem : T ∈ B := by unfold B; rw [ite_eq_left two]; exact mem_filter.mpr ⟨h, all⟩
        rw [ite_eq_left mem, full]
      omega
    omega
  have total := sum_le_sum row
  have part : B ⊆ F := by unfold B; split; exact filter_subset _ _; exact empty_subset _
  rw [sum_add_distrib, ← card_filter, filter_mem_eq_inter, inter_eq_right.mpr sub,
      sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_one, ← card_filter,
      filter_mem_eq_inter, inter_eq_right.mpr part] at total
  have size : B.card = if X.card = 2 then linkDegree F X else 0 := by
    unfold B
    split <;> rfl
  rw [size] at total
  exact total

/-- With one private neighbour the common triples miss at least one of
the seven opposite triples, and only five pairs can use this neighbour. -/
theorem cost_five (s : Setup E H V) (dx : linkDegree E {x} = 7)
    (six : (nbr E x).card = 6) (sub : W ⊆ nbr E x) (five : W.card = 5)
    (part : J ⊆ linkFamily E {x}) (inside : ∀ T ∈ J, T ⊆ W) :
    outsideCost E H x W + J.card ≤ 12 ∧ J.card ≤ 6 := by
  let X := nbr E x \ W
  have one : X.card = 1 := by unfold X; rw [card_sdiff_of_subset sub, six, five]
  have dis : Disjoint X W := disjoint_iff_inter_eq_empty.mpr (sdiff_inter_self ..)
  have pairs := pair_limit s six (show X ⊆ nbr E x from sdiff_subset)
  rw [one] at pairs
  have triples := avoid_bound part inside (by omega : X.card ≤ 2) dis
  rw [linkFamily_card, dx, ite_eq_right (show X.card ≠ 2 by omega)] at triples
  change incidences (linkFamily H {x}) X + incidences (linkFamily E {x}) X + J.card ≤ 12 ∧ _
  refine ⟨by omega, ?_⟩
  by_contra! large
  have all := eq_of_subset_of_card_le part (by rw [linkFamily_card, dx]; omega)
  have low : nbr E x ⊆ W := by
    rw [nbr, ← all]
    exact biUnion_subset_iff_forall_subset.mpr inside
  have := card_le_card low
  omega

/-- With two private neighbours the cost is at most twenty-one. Each
common triple and each distinct pair it covers improve a second bound. -/
theorem cost_four (s : Setup E H V) (dx : linkDegree E {x} = 7)
    (ex : linkDegree H {x} = 11) (six : (nbr E x).card = 6)
    (sub : W ⊆ nbr E x) (four : W.card = 4)
    (part : J ⊆ linkFamily E {x}) (inside : ∀ T ∈ J, T ⊆ W) :
    outsideCost E H x W ≤ 21 ∧
    outsideCost E H x W + J.card + (J.biUnion (powersetCard 2)).card ≤ 23 ∧
    (21 ≤ outsideCost E H x W → Tight E H x W) := by
  let X := nbr E x \ W
  have two : X.card = 2 := by unfold X; rw [card_sdiff_of_subset sub, six, four]
  have dis : Disjoint X W := disjoint_iff_inter_eq_empty.mpr (sdiff_inter_self ..)
  have subX : X ⊆ nbr E x := sdiff_subset
  have pairs := pair_limit s six subX
  rw [two] at pairs
  have bothP := containing (KK.link_uniform s.host_uniform x) (link_pairs_inside s x) subX
  have bothT := containing (setup_graph s x).1 (N := nbr E x)
    (fun _ h => subset_biUnion_of_mem id h) subX
  rw [six, two] at bothP bothT
  change _ ≤ 1 at bothP
  change _ ≤ 4 at bothT
  have triples := avoid_bound part inside two.le dis
  rw [linkFamily_card, dx, ite_eq_left two] at triples
  have cover : J.biUnion (powersetCard 2) ⊆ linkFamily H {x} := by
    rw [← (setup_graph s x).2]
    intro P hp
    obtain ⟨T, ht, pt⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨T, part ht, pt⟩
  have avoids (P) (hp : P ∈ J.biUnion (powersetCard 2)) : P ⊆ W := by
    obtain ⟨T, ht, pt⟩ := mem_biUnion.mp hp
    exact (mem_powersetCard.mp pt).1.trans (inside T ht)
  have strong := avoid_bound cover avoids two.le dis
  rw [linkFamily_card, ex, ite_eq_left two] at strong
  have eq : outsideCost E H x W =
      incidences (linkFamily H {x}) X + incidences (linkFamily E {x}) X := rfl
  refine ⟨by omega, by omega, fun large => ⟨sub, four, six, dx, ex, ?_, ?_⟩⟩
  · change incidences (linkFamily H {x}) X = 10
    omega
  change incidences (linkFamily E {x}) X = 11
  omega

end Stars.Eleven.Light
