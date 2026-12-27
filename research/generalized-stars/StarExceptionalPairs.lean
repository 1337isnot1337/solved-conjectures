import StarResidual

/-! # Bounded exceptional sets for the pair support cap

At each point, the rounded singleton bound in its link gives a degree
ceiling. The total loss from this ceiling controls both the number of
points below it and the number of pairs of small support at any point.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E : Finset (Finset A)} {V : Finset A}
    {r t B : ℕ}

/-- Points below the rounded degree bound. -/
def badPoints (V : Finset A) (E : Finset (Finset A)) (r t : ℕ) : Finset A :=
  V.filter fun x => linkDegree E {x} < rounded (V.card-1) (t+1) (r-1)

/-- Other points z for which the pair xz uses fewer than t further points. -/
def deficientNeighbors (V : Finset A) (E : Finset (Finset A)) (t : ℕ) (x : A) : Finset A :=
  (V.erase x).filter fun z => (linkBlock E {x,z} \ {x,z}).card < t

/-- The local pair loss allowed by the remainder and a global deficit B. -/
def pairLossBound (n r t B : ℕ) : ℕ :=
  ((n-1) % (t+1)) * t.choose (r-2) + (r-1) * B

/-- Count extensions of P, marking one point of the edge outside P. -/
private theorem sum_insert_degree (u : Uniform E r) (sub : ∀ e ∈ E, e ⊆ V) (P : Finset A) :
    (∑ x ∈ V \ P, linkDegree E (insert x P)) = linkDegree E P * (r-P.card) := by
  let S := E.filter (P ⊆ ·)
  have through (x : A) : linkDegree E (insert x P) = (S.filter (x ∈ ·)).card := by
    unfold linkDegree S
    rw [filter_filter]
    simp only [insert_subset_iff, and_comm]
  simp_rw [through, card_filter]
  rw [sum_comm]
  refine sum_const_nat fun F hf => ?_
  obtain ⟨ef, pf⟩ := mem_filter.mp hf
  have eq : (V \ P).filter (· ∈ F) = F \ P := by
    ext x
    rw [mem_filter, mem_sdiff, mem_sdiff]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub F ef h.1, h.2⟩, h.1⟩⟩
  rw [← card_filter, eq, card_sdiff_of_subset pf, u F ef]

/-- The sum of point deficits is the rounded incidence bound minus the
actual incidence count. -/
theorem ShortLinks.point_deficit_sum (cap : ShortLinks E 2 t) (u : Uniform E r)
    (gap : 4 ≤ r) (V : Finset A) (sub : ∀ e ∈ E, e ⊆ V) :
    (∑ x ∈ V, (rounded (V.card-1) (t+1) (r-1) - linkDegree E {x})) =
      V.card * rounded (V.card-1) (t+1) (r-1) - E.card * r := by
  have upper (x : A) (hx : x ∈ V) := cap.rounded_degree (i := 1) u gap V sub
    (singleton_subset_iff.mpr hx) (card_singleton x)
  have total : (∑ x ∈ V, linkDegree E {x}) = E.card * r := by
    simpa [linkDegree] using sum_insert_degree u sub ∅
  rw [sum_tsub_distrib _ upper, total, sum_const, smul_eq_mul]

/-- Each bad point accounts for at least one unit of the total deficit. -/
theorem ShortLinks.bad_points_le (cap : ShortLinks E 2 t) (u : Uniform E r)
    (gap : 4 ≤ r) (V : Finset A) (sub : ∀ e ∈ E, e ⊆ V)
    (loss : V.card * rounded (V.card-1) (t+1) (r-1) - E.card * r ≤ B) :
    (badPoints V E r t).card ≤ B := by
  rw [← cap.point_deficit_sum u gap V sub] at loss
  rw [badPoints, card_filter]
  exact le_trans (sum_le_sum fun _ _ => by split <;> omega) loss

/-- Outside the bad set the rounded degree bound holds with equality. -/
theorem ShortLinks.point_degree_eq (cap : ShortLinks E 2 t) (u : Uniform E r)
    (gap : 4 ≤ r) (V : Finset A) (sub : ∀ e ∈ E, e ⊆ V) {x : A} (hx : x ∈ V)
    (good : x ∉ badPoints V E r t) :
    linkDegree E {x} = rounded (V.card-1) (t+1) (r-1) := by
  refine le_antisymm (cap.rounded_degree (i := 1) u gap V sub
    (singleton_subset_iff.mpr hx) (card_singleton x)) ?_
  exact le_of_not_gt fun small => good (mem_filter.mpr ⟨hx, small⟩)

/-- At a fixed point, count pairs with a marked incident edge. Each pair
of small support falls short of the pair degree ceiling by at least one. -/
theorem ShortLinks.deficient_pairs_count (cap : ShortLinks E 2 t) (u : Uniform E r)
    (gap : 4 ≤ r) (fit : r ≤ 2+t) (sub : ∀ e ∈ E, e ⊆ V) {x : A} (hx : x ∈ V) :
    (deficientNeighbors V E t x).card + linkDegree E {x} * (r-1) ≤
      (V.card-1) * t.choose (r-2) := by
  have degrees : (∑ z ∈ V.erase x, linkDegree E {x,z}) = linkDegree E {x} * (r-1) := by
    have total := sum_insert_degree u sub {x}
    rw [sdiff_singleton_eq_erase, card_singleton] at total
    rw [← total]
    exact sum_congr rfl fun z _ => by rw [pair_comm x z]
  have count : (∑ _z ∈ V.erase x, t.choose (r-2)) = (V.card-1) * t.choose (r-2) := by
    rw [sum_const, smul_eq_mul, card_erase_of_mem hx]
  rw [deficientNeighbors, card_filter, ← degrees, ← sum_add_distrib, ← count]
  refine sum_le_sum fun z hz => ?_
  have pair : ({x,z} : Finset A).card = 2 := card_pair (mem_erase.mp hz).1.symm
  have upper := cap.degree_le u pair
  split
  · rename_i small
    have ne : linkDegree E {x,z} ≠ t.choose (r-2) := by
      intro good
      have full := ((goodLink_iff cap u pair (by omega) (by omega)).mp good).1
      rw [card_sdiff_of_subset (subset_linkBlock E _), full, pair] at small
      omega
    omega
  exact (Nat.zero_add _).le.trans upper

/-- Compare pair incidences with the rounded degree bound. The full
quotient cancels by counting a marked point in an (r-1)-set. -/
private theorem pair_loss {n D m : ℕ} (gap : 4 ≤ r)
    (defect : rounded (n-1) (t+1) (r-1) - D ≤ B)
    (count : m + D * (r-1) ≤ (n-1) * t.choose (r-2)) :
    m ≤ pairLossBound n r t B := by
  have mark : (t+1).choose (r-1) * (r-1) = (t+1) * t.choose (r-2) := by
    simpa [Nat.sub_sub] using Nat.choose_mul (n := t+1) (show 1 ≤ r-1 by omega)
  have split := congrArg (fun a => a * t.choose (r-2)) (Nat.div_add_mod' (n-1) (t+1))
  rw [Nat.add_mul, Nat.mul_assoc, ← mark, ← Nat.mul_assoc] at split
  have per := Nat.mul_le_mul_right (r-1) (Nat.sub_le_iff_le_add.mp defect)
  rw [rounded, Nat.add_mul, Nat.add_mul B, Nat.mul_comm B] at per
  unfold pairLossBound
  omega

/-- A global deficit bound gives a uniform bound on the number of
deficient pairs incident to any one point. -/
theorem ShortLinks.deficient_neighbors_le (cap : ShortLinks E 2 t) (u : Uniform E r)
    (gap : 4 ≤ r) (fit : r ≤ 2+t) (V : Finset A) (sub : ∀ e ∈ E, e ⊆ V)
    (loss : V.card * rounded (V.card-1) (t+1) (r-1) - E.card * r ≤ B)
    {x : A} (hx : x ∈ V) :
    (deficientNeighbors V E t x).card ≤ pairLossBound V.card r t B := by
  rw [← cap.point_deficit_sum u gap V sub] at loss
  exact pair_loss gap ((single_le_sum (fun _ _ => Nat.zero_le _) hx).trans loss)
    (cap.deficient_pairs_count u gap fit sub hx)

/-- Adjoin to the bad points all their neighbours along deficient pairs. -/
theorem ShortLinks.exceptional_points_le (cap : ShortLinks E 2 t) (u : Uniform E r)
    (gap : 4 ≤ r) (fit : r ≤ 2+t) (V : Finset A) (sub : ∀ e ∈ E, e ⊆ V)
    (loss : V.card * rounded (V.card-1) (t+1) (r-1) - E.card * r ≤ B) :
    ((badPoints V E r t) ∪ (badPoints V E r t).biUnion (deficientNeighbors V E t)).card ≤
      B * (1 + pairLossBound V.card r t B) := by
  have bad := cap.bad_points_le u gap V sub loss
  have added := card_biUnion_le_card_mul (badPoints V E r t) (deficientNeighbors V E t)
    (pairLossBound V.card r t B) fun _ hx =>
      cap.deficient_neighbors_le u gap fit V sub loss (mem_filter.mp hx).1
  rw [Nat.mul_add, Nat.mul_one]
  exact (card_union_le _ _).trans (Nat.add_le_add bad (added.trans (Nat.mul_le_mul_right _ bad)))

end Stars
