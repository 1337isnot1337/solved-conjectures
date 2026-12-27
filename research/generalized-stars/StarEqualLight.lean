import StarEqualLightPairs

/-!
# Equality with at most seven four-sets through a point

The incidence bound leaves orders nine and ten. On nine points the
total deficit below seven is three. Every point of degree seven
would have to miss the same point of degree at most five, although
every four-set contains a point of degree seven.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {V : Finset A}

namespace Light

private theorem orders (s : Setup E H V) (size : 6 ≤ V.card)
    (eq : E.card = rounded V.card 6 4) (light : ∀ x ∈ V, linkDegree E {x} ≤ 7) :
    (V.card = 9 ∧ E.card = 15) ∨ (V.card = 10 ∧ E.card = 16) := by
  have inc := sum_le_sum light
  rw [degree_sum s.uniform s.inside, sum_const, smul_eq_mul] at inc
  have residues : ∀ b : Fin 6, 7 * b.val ≤ 17 + 4 * b.val.choose 4 ∨
      b.val = 3 ∧ b.val.choose 4 = 0 ∨ b.val = 4 ∧ b.val.choose 4 = 1 := by decide
  have slack := residues ⟨V.card % 6, Nat.mod_lt _ (by decide)⟩
  dsimp only at slack
  unfold rounded at eq
  rw [show Nat.choose 6 4 = 15 by decide] at eq
  omega

private theorem nine_impossible (s : Setup E H V) (nine : V.card = 9) (count : E.card = 15)
    (light : ∀ x ∈ V, linkDegree E {x} ≤ 7)
    (high : ∀ x ∈ V, 7 ≤ linkDegree E {x} → linkDegree H {x} = 11 ∧ (nbr E x).card = 6) :
    False := by
  let d (v : A) := 7 - linkDegree E {v}
  have deficit : ∑ v ∈ V, d v = 3 := by
    have total : (∑ v ∈ V, d v) + (∑ v ∈ V, linkDegree E {v}) = ∑ _ ∈ V, (7 : ℕ) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v hv => Nat.sub_add_cancel (light v hv)
    rw [degree_sum s.uniform s.inside, count, sum_const, nine, smul_eq_mul] at total
    omega
  let L := V.filter fun v => linkDegree E {v} < 7
  have few : L.card ≤ 3 := by
    rw [← deficit]
    unfold L d
    rw [card_filter]
    exact sum_le_sum fun v _ => by split <;> omega
  have miss (v) (hv : v ∈ V) (out : v ∉ L) :
      ∃ u ∈ V, 2 ≤ d u ∧ u ∉ nbr E v := by
    have many := le_of_not_gt (show ¬ linkDegree E {v} < 7 from
      fun h => out (mem_filter.mpr ⟨hv,h⟩))
    obtain ⟨full, six⟩ := high v hv many
    obtain ⟨u, hu, low, absent⟩ := misses_low s nine hv many full six
    exact ⟨u, hu, by unfold d; omega, absent⟩
  obtain ⟨x, hx, out⟩ := exists_mem_notMem_of_card_lt_card (show L.card < V.card by omega)
  obtain ⟨p, hp, low, _⟩ := miss x hx out
  have single := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hp
  rw [deficit] at single
  have positive : 0 < linkDegree E {p} := by unfold d at single; omega
  obtain ⟨F, hf⟩ := card_pos.mp positive
  obtain ⟨mem, hit⟩ := mem_filter.mp hf
  obtain ⟨v, vf, vhigh⟩ := exists_mem_notMem_of_card_lt_card
    (show L.card < F.card by rw [s.uniform F mem]; omega)
  obtain ⟨q, hq, low', away⟩ := miss v (s.inside F mem vf) vhigh
  have pv : p ≠ v := by
    rintro rfl
    exact vhigh (mem_filter.mpr ⟨hp, by unfold d at low; omega⟩)
  have ne : p ≠ q := fun e =>
    away (e ▸ mem_nbr.mpr ⟨pv, F, mem, vf, singleton_subset_iff.mp hit⟩)
  have both : ({p,q} : Finset A) ⊆ V := insert_subset hp (singleton_subset_iff.mpr hq)
  have bound := sum_le_sum_of_subset_of_nonneg (f := d) both (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair ne, deficit] at bound
  omega

end Light

/-- An extremal family with these local bounds has sixteen members on
ten points. At least one point lies in exactly seven of the members. -/
theorem light_equality (s : Setup E H V) (size : 6 ≤ V.card)
    (eq : E.card = rounded V.card 6 4) (light : ∀ x ∈ V, linkDegree E {x} ≤ 7)
    (high : ∀ x ∈ V, 7 ≤ linkDegree E {x} → linkDegree H {x} = 11 ∧ (nbr E x).card = 6) :
    V.card = 10 ∧ E.card = 16 ∧ ∃ x ∈ V, linkDegree E {x} = 7 := by
  rcases Light.orders s size eq light with ⟨nine, count⟩ | ⟨ten, count⟩
  · exact (Light.nine_impossible s nine count light high).elim
  refine ⟨ten, count, ?_⟩
  by_contra! none
  have small (v) (hv : v ∈ V) : linkDegree E {v} ≤ 6 := by
    have := light v hv
    have := none v hv
    omega
  have total := sum_le_sum small
  rw [Light.degree_sum s.uniform s.inside, count, sum_const, ten, smul_eq_mul] at total
  omega

end Stars.Eleven
