import WildExchangeBudget

/-! Extending one cheap move to three moves with pairwise disjoint sets
of failed colours. The second move is a cheapest move preserving d. -/

namespace WildExchange
open Finset

variable {M C : Type*} [DecidableEq C]
variable {R : Finset M} {fail : M → Finset C} {g : ℕ}

def Paired (R : Finset M) (fail : M → Finset C) (g : ℕ) : Prop :=
  ∀ d e, d ≠ e → total R fail + 2 * (hit R fail d).card +
    2 * (hit R fail e).card + g ≤ 3 * R.card

theorem paired_of_score [Fintype C] (D : C → ℕ) (σ score u q b : ℕ)
    (caps : ∀ d, (hit R fail d).card ≤ D d)
    (base : σ + 72 * total R fail + 72 * b +
      144 * (∑ d, (D d - u)) ≤ score + 144 * R.card)
    (small : score + 72 * q < σ)
    (correction : g + 4 * u ≤ R.card + b + q + 1) :
    Paired R fail g := by
  intro d e ne
  have h := caps d
  have j := caps e
  have hs : D d - u + (D e - u) ≤ ∑ f, (D f - u) := by
    have z := sum_le_sum_of_subset_of_nonneg (f := fun f => D f - u)
      (subset_univ ({d, e} : Finset C)) (fun _ _ _ => Nat.zero_le _)
    rwa [sum_pair ne] at z
  omega

/-- For a cheapest continuation avoiding d there are at least g/2 further
moves avoiding d and every colour broken by that continuation. If the
minimum cost is two, there are at least g. -/
theorem further (h : Paired R fail g) (positive : ∀ s ∈ R, 0 < (fail s).card)
    {d : C} {t : M} (ht : t ∈ keep R fail d 2)
    (least : ∀ v ∈ keep R fail d 2, (fail t).card ≤ (fail v).card) :
    ∃ U ⊆ keep R fail d 2, g ≤ 2 * U.card ∧
      ((fail t).card = 2 → g ≤ U.card) ∧ ∀ v ∈ U, Disjoint (fail t) (fail v) := by
  classical
  let A := keep R fail d 2
  let B := keep R fail d 1
  have price (e : C) (hne : d ≠ e) :
      2 * (hit R fail e).card + g ≤ B.card + A.card :=
    saving positive d (by have := h d e hne; omega)
  obtain ⟨hr, hd, hn⟩ := mem_filter.mp ht
  have hp := positive t hr
  rcases (by omega : (fail t).card = 1 ∨ (fail t).card = 2) with one | two
  · obtain ⟨e, he⟩ := card_eq_one.mp one
    have hne : d ≠ e := fun eq => hd (by simp [he, eq])
    have := price e hne
    have hb : B.card ≤ A.card := card_le_card (keep_mono R fail d)
    have hdif := le_card_sdiff (hit R fail e) A
    refine ⟨A \ hit R fail e, sdiff_subset, by omega, by omega, ?_⟩
    intro v hv
    obtain ⟨ha, hm⟩ := mem_sdiff.mp hv
    have hv' : v ∈ R := (mem_filter.mp ha).1
    rw [he, disjoint_singleton_left]
    exact fun hv => hm (mem_filter.mpr ⟨hv', hv⟩)
  · obtain ⟨e, f, _, he⟩ := card_eq_two.mp two
    have ne : d ≠ e := fun eq => hd (by simp [he, eq])
    have nf : d ≠ f := fun eq => hd (by simp [he, eq])
    have hB : B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have := least v (keep_mono R fail d hv)
      have := (mem_filter.mp hv).2.2
      omega
    have pe := price e ne
    have pf := price f nf
    rw [hB, card_empty] at pe pf
    let H := hit R fail e ∪ hit R fail f
    have hh : H.card ≤ (hit R fail e).card + (hit R fail f).card := card_union_le _ _
    have := le_card_sdiff H A
    refine ⟨A \ H, sdiff_subset, by omega, by omega, ?_⟩
    intro v hv
    obtain ⟨ha, hm⟩ := mem_sdiff.mp hv
    have hv' : v ∈ R := (mem_filter.mp ha).1
    rw [he, disjoint_insert_left, disjoint_singleton_left]
    exact ⟨fun h => hm (mem_union_left _ (mem_filter.mpr ⟨hv', h⟩)),
      fun h => hm (mem_union_right _ (mem_filter.mpr ⟨hv', h⟩))⟩

end WildExchange
