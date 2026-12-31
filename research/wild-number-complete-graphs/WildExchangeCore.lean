import WildExchangeBudget

/-! A reversible repair graph can keep offering choices even after a colour
has been specified at each step. The input degree inequality uses the
whole vertex set only. -/

namespace WildExchange
open Finset

variable {V C : Type*} [DecidableEq V]

def near (A : V → Finset V) (S : Finset V) (v : V) := S.filter (· ∈ A v)

def degrees (A : V → Finset V) (S : Finset V) := ∑ v ∈ S, (near A S v).card

variable {A : V → Finset V} {S : Finset V}

theorem delete_bound (sym : ∀ x y, y ∈ A x ↔ x ∈ A y) {v : V} (hv : v ∈ S) :
    degrees A S ≤ degrees A (S.erase v) + 2 * (near A S v).card := by
  let T := S.erase v
  have step (w : V) : (near A S w).card ≤
      (near A T w).card + if w ∈ A v then 1 else 0 := by
    have e : near A T w = (near A S w).erase v := filter_erase _ _ _
    rw [e]
    by_cases h : w ∈ A v
    · have mem : v ∈ near A S w := mem_filter.mpr ⟨hv, (sym v w).mp h⟩
      rw [card_erase_of_mem mem, ite_eq_left h]
      omega
    · have miss : v ∉ near A S w := fun h' => h ((sym v w).mpr (mem_filter.mp h').2)
      rw [erase_eq_of_notMem miss, ite_eq_right h, add_zero]
  have h := sum_le_sum (s := T) fun w _ => step w
  rw [sum_add_distrib, ← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one] at h
  have hn : (near A T v).card ≤ (near A S v).card :=
    card_le_card (filter_subset_filter _ (erase_subset v S))
  change (∑ w ∈ T, (near A S w).card) ≤ degrees A T + (near A T v).card at h
  change (∑ w ∈ S, (near A S w).card) ≤ degrees A T + 2 * (near A S v).card
  rw [← sum_erase_add _ _ hv]
  change (∑ w ∈ T, (near A S w).card) + _ ≤ _
  omega

theorem retain (sym : ∀ x y, y ∈ A x ↔ x ∈ A y) (weight : V → ℕ)
    (large : 2 * (∑ v ∈ S, weight v) < degrees A S) :
    ∃ U ⊆ S, U.Nonempty ∧ ∀ v ∈ U, weight v < (near A U v).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ok : ∀ v ∈ S, weight v < (near A S v).card
    · refine ⟨S, Subset.rfl, ?_, ok⟩
      by_contra hempty
      rw [not_nonempty_iff_eq_empty.mp hempty] at large
      simp [degrees] at large
    push Not at ok
    obtain ⟨v, hv, hlow⟩ := ok
    have hcut := delete_bound sym hv
    rw [← sum_erase_add _ _ hv] at large
    obtain ⟨U, hs, hp⟩ := ih (S.erase v) (erase_ssubset hv) (by omega)
    exact ⟨U, hs.trans (erase_subset _ _), hp⟩

/-- B v bounds neighbours of v carrying one particular label, uniformly
in that label. The surviving graph offers r + 1 choices after any exclusion. -/
theorem protected_core [DecidableEq C] (sym : ∀ x y, y ∈ A x ↔ x ∈ A y)
    (label : V → C) (B : V → ℕ) (r : ℕ)
    (cap : ∀ v ∈ S, ∀ d, ((near A S v).filter fun w => label w = d).card ≤ B v)
    (large : 2 * (∑ v ∈ S, (B v + r)) < degrees A S) :
    ∃ U ⊆ S, U.Nonempty ∧ ∀ v ∈ U, ∀ d, r + 1 ≤
      ((near A U v).filter fun w => label w ≠ d).card := by
  obtain ⟨U, hs, hn, hdeg⟩ := retain sym (fun v => B v + r) large
  refine ⟨U, hs, hn, ?_⟩
  intro v hv d
  have h := hdeg v hv
  have hu : near A U v ⊆ near A S v := filter_subset_filter _ hs
  have he : ((near A U v).filter fun w => label w = d).card ≤ B v :=
    (card_le_card (filter_subset_filter _ hu)).trans (cap v (hs hv) d)
  have both := card_filter_add_card_filter_not (s := near A U v) (fun w => label w = d)
  simp only [ne_eq]
  omega

end WildExchange
