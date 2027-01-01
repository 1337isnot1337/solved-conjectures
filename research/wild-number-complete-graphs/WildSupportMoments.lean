import WildSupport

/-!
# The support indicator paired with itself

Count ordered pairs of supported triples according to the size of
their intersection. The degree and pair-degree second moments are
the first two binomial moments of that intersection size.
-/

namespace WildFour.Factorization.Rooted.Design
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
  (F : Factorization V C) (z : V)

def overlaps (j : ℕ) :=
  (((blocks F z) ×ˢ (blocks F z)).filter fun q => (q.1 ∩ q.2).card = j).card

private theorem overlap_sum (f : ℕ → ℕ) :
    (∑ T ∈ blocks F z, ∑ U ∈ blocks F z, f (T ∩ U).card) =
      ∑ j ∈ range 4, overlaps F z j * f j := by
  let B := blocks F z ×ˢ blocks F z
  let h := fun q : Finset V × Finset V => (q.1 ∩ q.2).card
  have bound (q) (hq : q ∈ B) : h q ∈ range 4 := by
    have cap := card_le_card (show q.1 ∩ q.2 ⊆ q.1 from inter_subset_left)
    rw [(block F z (mem_product.mp hq).1).2.1] at cap
    exact mem_range.mpr (Nat.lt_succ_of_le cap)
  rw [← sum_product' (blocks F z) (blocks F z) (fun T U => f (T ∩ U).card),
    ← sum_fiberwise_of_maps_to bound (fun q => f (h q))]
  refine sum_congr rfl fun j _ => ?_
  exact sum_const_nat (fun q hq => congrArg f (mem_filter.mp hq).2)

private theorem binomial (k : ℕ) :
    (∑ P ∈ (pool z).powersetCard k, (through F z P).card ^ 2) =
      ∑ j ∈ range 4, overlaps F z j * j.choose k := by
  calc
    _ = ∑ P ∈ (pool z).powersetCard k, ∑ _ ∈ through F z P, (through F z P).card := by
      simp [pow_two]
    _ = ∑ T ∈ blocks F z, ∑ U ∈ blocks F z, (T ∩ U).card.choose k := by
      rw [incidence F z k (fun P _ => (through F z P).card)]
      refine sum_congr rfl fun T _ => ?_
      simp only [through, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun U _ => ?_
      rw [← card_filter, ← card_powersetCard]
      apply congrArg Finset.card
      ext P
      simp [mem_powersetCard, subset_inter_iff, and_right_comm, and_assoc]
    _ = _ := overlap_sum F z (fun j => j.choose k)

theorem diagonal : overlaps F z 3 = (blocks F z).card := by
  have eq : ∀ T ∈ blocks F z, ∀ U ∈ blocks F z, (T ∩ U).card = 3 ↔ U = T := by
    intro T ht U hu
    have st := (block F z ht).2.1
    have su := (block F z hu).2.1
    refine ⟨fun h => ?_, fun e => by rw [e,inter_self,st]⟩
    have a : T ∩ U = T := eq_of_subset_of_card_le inter_subset_left (by omega)
    have b : T ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact b.symm.trans a
  rw [overlaps,card_filter,sum_product]
  change (∑ T ∈ blocks F z, ∑ U ∈ blocks F z, if (T ∩ U).card = 3 then 1 else 0) = _
  rw [sum_const_nat (m := 1) ?_, mul_one]
  intro T ht
  rw [← card_filter,filter_congr (eq T ht), filter_eq' _ T, ite_eq_left ht, card_singleton]

variable [DecidableEq C]

/-- At a fixed pair the three labels split as 3, 2+1 or 1+1+1.
In each case the number of ordered unequal extensions is twice the
number of singly labelled extensions. -/
theorem pair_second :
    (∑ P ∈ (pool z).powersetCard 2, (through F z P).card ^ 2) =
      3 * (blocks F z).card + 6 * hist F z 1 := by
  have row (P) (hp : P ∈ (pool z).powersetCard 2) :
      (through F z P).card ^ 2 =
        ∑ T ∈ through F z P, (1 + 2 * (if wt F z T = 1 then 1 else 0)) := by
    have h := distribution F z (show through F z P ⊆ blocks F z from filter_subset ..)
    dsimp only at h
    rw [pair_labels F z hp] at h
    rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), ← mul_sum, ← card_filter]
    have e : (through F z P).card = 1 ∨ (through F z P).card = 2 ∨
        (through F z P).card = 3 := by omega
    rcases e with e|e|e <;> rw [e] <;> omega
  rw [sum_congr rfl row, incidences F z 2, sum_add_distrib,
    sum_const_nat (fun _ _ => rfl), ← mul_sum, ← card_filter, hist,
    show Nat.choose 3 2 = 3 by decide]
  omega

/-- The four unnormalised entries for the D,D product in the frame calculation. -/
theorem support_products :
    overlaps F z 3 = (blocks F z).card ∧
    overlaps F z 2 = 6 * hist F z 1 ∧
    overlaps F z 1 + 2 * overlaps F z 2 + 3 * overlaps F z 3 =
      ∑ x ∈ pool z, degree F z x ^ 2 ∧
    overlaps F z 0 + overlaps F z 1 + overlaps F z 2 + overlaps F z 3 =
      (blocks F z).card ^ 2 := by
  have h₀ := overlap_sum F z (fun _ => 1)
  have h₁ := binomial F z 1
  have h₂ := binomial F z 2
  rw [pair_second F z] at h₂
  simp [sum_range_succ, powersetCard_one, Nat.choose, ← pow_two] at h₀ h₁ h₂
  have := diagonal F z
  unfold degree
  omega

end WildFour.Factorization.Rooted.Design
