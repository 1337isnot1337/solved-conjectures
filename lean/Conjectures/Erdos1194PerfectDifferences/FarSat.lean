import Conjectures.Erdos1194PerfectDifferences.FarCount

/-!
# Erdős #1194: counting the satisfiable quadruples

For levels `l < k` (both at least `k₀`) and fixed `ωl`:

* an equality of differences determines `n₂` from the other three endpoint names up to its
  `2^{κ(k)}` parity vectors (low parts modulo `p^{b(k)}`; `fiber_n2`), and `n₄` from the
  others up to `2^{κ(l)}` (modulo `p^{b(l)}`; `fiber_n4`);
* `card_Sat_le`: at most `2^{κ(k)} |E_k| 2 |E_l|^2` satisfiable quadruples;
* `card_PE`: at most `2 q^{κ(k)-r_i} |E_k|` pairs of endpoint names of level `k` have labels
  with the same projection for test `i`.

The quadruples with a failing letter are treated in `FarFwd` (`card_F0`, `sat_exc_sub_fwd`),
which uses `card_PE` and `fiber_n4`.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial
open scoped Classical

namespace Erdos1194PerfectDifferences

/-- Pairs of endpoint names whose labels have the same projection for test `i`. -/
noncomputable def PE (q k i : ℕ) [Fact q.Prime] : Finset ((ℕ × ℤ) × (ℕ × ℤ)) :=
  (EL q k ×ˢ EL q k).filter (fun ee => proj q i (lp q ee.1.1) = proj q i (lp q ee.2.1))

section Sat

variable {q : ℕ} [hqp : Fact q.Prime] (hq : 2 ^ Gq ≤ q)
include hq

theorem card_PE (k i : ℕ) : (PE q k i).card ≤ 2 * q ^ (kap k - tR i) * (EL q k).card := by
  refine card_le_mul_card_image_of_maps_to (f := Prod.fst) (t := EL q k) ?_ _ ?_
  · intro ee hee; simp only [PE, mem_filter, mem_product] at hee; exact hee.1.1
  · intro e he
    have hsub : (PE q k i).filter (fun ee => ee.1 = e) ⊆
        (((Lab q k).filter (fun n => proj q i (lp q n) = proj q i (lp q e.1))) ×ˢ Sg).image
          (fun f => (e, f)) := by
      intro ee hee
      simp only [PE, mem_filter, mem_product, EL] at hee
      simp only [mem_image, mem_product, mem_filter]
      refine ⟨ee.2, ⟨⟨hee.1.1.2.1, ?_⟩, hee.1.1.2.2⟩, ?_⟩
      · rw [← hee.2, hee.1.2]
      · rw [← hee.2]
    refine le_trans (card_le_card hsub) (le_trans card_image_le ?_)
    rw [card_product, card_Sg, mul_comm]
    exact Nat.mul_le_mul_left 2 (card_partners hq i _)

/-- Endpoints are congruent to their low parts modulo `p^{b(k)}`. -/
theorem P_sub_LP_dvd {k : ℕ} (hk : k0s ≤ k) (ω : Om q k) (e : ℕ × ℤ) :
    ((9 * q : ℕ) : ℤ) ^ bnd k ∣ P q ω e - LP q k e := by
  have hB := B0_le_of_k0s hk
  exact pt_sub_dvd (by unfold B0 at hB; omega) ω e.1 e.2

theorem LP_lt {k : ℕ} {e : ℕ × ℤ} (he : e.1 ∈ Lab q k) (hσ : e.2 = 1 ∨ e.2 = -1) :
    |LP q k e| < 2 * ((9 * q : ℕ) : ℤ) ^ k := lowPart_lt hq he hσ

/-- The congruence for `n₂` given by a satisfiable quadruple. -/
theorem Sat_cong_k {k l : ℕ} (hk : k0s ≤ k) {ωl : Om q l} {Q : Quad} (hQ : Q ∈ Sat q k l ωl) :
    ((9 * q : ℕ) : ℤ) ^ bnd k ∣ (LP q k Q.1.1 - LP q k Q.1.2) - (P q ωl Q.2.1 - P q ωl Q.2.2) := by
  simp only [Sat, mem_filter] at hQ
  obtain ⟨ωk, h⟩ := hQ.2.2
  have a := P_sub_LP_dvd hq hk ωk Q.1.1
  have b := P_sub_LP_dvd hq hk ωk Q.1.2
  have : (LP q k Q.1.1 - LP q k Q.1.2) - (P q ωl Q.2.1 - P q ωl Q.2.2) =
      -(P q ωk Q.1.1 - LP q k Q.1.1) + (P q ωk Q.1.2 - LP q k Q.1.2) := by
    unfold Eqn at h; linarith
  rw [this]
  exact dvd_add (dvd_neg.mpr a) b

/-- The congruence for `n₄` given by a satisfiable quadruple. -/
theorem Sat_cong_l {k l : ℕ} (hk : k0s ≤ k) (hl : k0s ≤ l) (hlk : l ≤ k) {ωl : Om q l} {Q : Quad}
    (hQ : Q ∈ Sat q k l ωl) :
    ((9 * q : ℕ) : ℤ) ^ bnd l ∣ (LP q k Q.1.1 - LP q k Q.1.2) - (LP q l Q.2.1 - LP q l Q.2.2) := by
  have h1 := Sat_cong_k hq hk hQ
  have hb : bnd l ≤ bnd k := by unfold bnd; omega
  have h1' := (pow_dvd_pow (((9 * q : ℕ) : ℤ)) hb).trans h1
  have a := P_sub_LP_dvd hq hl ωl Q.2.1
  have b := P_sub_LP_dvd hq hl ωl Q.2.2
  have : (LP q k Q.1.1 - LP q k Q.1.2) - (LP q l Q.2.1 - LP q l Q.2.2) =
      ((LP q k Q.1.1 - LP q k Q.1.2) - (P q ωl Q.2.1 - P q ωl Q.2.2)) +
        (P q ωl Q.2.1 - LP q l Q.2.1) - (P q ωl Q.2.2 - LP q l Q.2.2) := by ring
  rw [this]
  exact dvd_sub (dvd_add h1' a) b

/-- **Fibers in `n₂`.** -/
theorem fiber_n2 {k : ℕ} (hk : k0s ≤ k) (A : Finset Quad) (X : Quad → ℤ)
    (hA : ∀ Q ∈ A, Q.1.2.1 ∈ Lab q k ∧ (Q.1.1.1 ∈ Lab q k ∧ (Q.1.1.2 = 1 ∨ Q.1.1.2 = -1)) ∧
      (Q.1.2.2 = 1 ∨ Q.1.2.2 = -1) ∧
      ((9 * q : ℕ) : ℤ) ^ bnd k ∣ (LP q k Q.1.1 - LP q k Q.1.2) - X Q)
    (hX : ∀ Q ∈ A, ∀ Q' ∈ A, Q.2 = Q'.2 → X Q = X Q')
    (b : (ℕ × ℤ) × ℤ × ((ℕ × ℤ) × (ℕ × ℤ))) :
    (A.filter (fun Q => (Q.1.1, Q.1.2.2, Q.2) = b)).card ≤ 2 ^ kap k := by
  set F := A.filter (fun Q => (Q.1.1, Q.1.2.2, Q.2) = b)
  rcases F.eq_empty_or_nonempty with hF | ⟨Q₀, hQ₀⟩
  · rw [hF]; simp
  have hp9 : (9 : ℤ) ≤ ((9 * q : ℕ) : ℤ) := by
    have := q_pos hq; exact_mod_cast (show 9 ≤ 9 * q by omega)
  have hbk : k + 1 ≤ bnd k := by unfold bnd; omega
  simp only [F, mem_filter] at hQ₀
  obtain ⟨h0A, h0b⟩ := hQ₀
  have key : ∀ Q ∈ F, LP q k Q.1.2 = LP q k Q₀.1.2 := by
    intro Q hQ
    simp only [F, mem_filter] at hQ
    obtain ⟨hQA, hQb⟩ := hQ
    have e : Q.1.1 = Q₀.1.1 ∧ Q.1.2.2 = Q₀.1.2.2 ∧ Q.2 = Q₀.2 := by
      rw [← h0b] at hQb; simpa using hQb
    have d1 := (hA Q hQA).2.2.2
    have d0 := (hA Q₀ h0A).2.2.2
    rw [e.1, hX Q hQA Q₀ h0A e.2.2] at d1
    have hd := dvd_sub d0 d1
    have : (LP q k Q₀.1.1 - LP q k Q₀.1.2 - X Q₀) - (LP q k Q₀.1.1 - LP q k Q.1.2 - X Q₀) =
        LP q k Q.1.2 - LP q k Q₀.1.2 := by ring
    rw [this] at hd
    exact eq_of_dvd_small hp9 hbk (LP_lt hq (hA Q hQA).1 (hA Q hQA).2.2.1)
      (LP_lt hq (hA Q₀ h0A).1 (hA Q₀ h0A).2.2.1) hd
  have hinj : Set.InjOn (fun Q : Quad => Q.1.2.1) F := by
    intro Q hQ Q' hQ' he
    simp only [F, coe_filter, Set.mem_ofPred_eq] at hQ hQ'
    have a := hQ.2.trans hQ'.2.symm
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := Q
    obtain ⟨⟨b1, b2, b3⟩, b4⟩ := Q'
    simp only [Prod.mk.injEq] at a he ⊢
    exact ⟨⟨a.1, he, a.2.1⟩, a.2.2⟩
  rw [← card_image_of_injOn hinj]
  refine le_trans (card_le_card ?_) (card_LP_fiber hq (A := Lab q k) subset_rfl
    (σ := Q₀.1.2.2) (hA Q₀ h0A).2.2.1 (LP q k Q₀.1.2))
  intro n hn
  obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hn
  simp only [mem_filter]
  refine ⟨(hA Q (mem_filter.mp hQ).1).1, ?_⟩
  have := key Q hQ
  simp only [F, mem_filter] at hQ
  have e : Q.1.2.2 = Q₀.1.2.2 := by
    have := hQ.2; rw [← h0b] at this; simp only [Prod.mk.injEq] at this; exact this.2.1
  rw [← e]; exact this

/-- **Fibers in `n₄`.** -/
theorem fiber_n4 {k l : ℕ} (A : Finset Quad)
    (hA : ∀ Q ∈ A, Q.2.2.1 ∈ Lab q l ∧ (Q.2.2.2 = 1 ∨ Q.2.2.2 = -1) ∧
      ((9 * q : ℕ) : ℤ) ^ bnd l ∣ (LP q k Q.1.1 - LP q k Q.1.2) - (LP q l Q.2.1 - LP q l Q.2.2))
    (b : ((ℕ × ℤ) × (ℕ × ℤ)) × (ℕ × ℤ) × ℤ) :
    (A.filter (fun Q => (Q.1, Q.2.1, Q.2.2.2) = b)).card ≤ 2 ^ kap l := by
  set F := A.filter (fun Q => (Q.1, Q.2.1, Q.2.2.2) = b)
  rcases F.eq_empty_or_nonempty with hF | ⟨Q₀, hQ₀⟩
  · rw [hF]; simp
  have hp9 : (9 : ℤ) ≤ ((9 * q : ℕ) : ℤ) := by
    have := q_pos hq; exact_mod_cast (show 9 ≤ 9 * q by omega)
  have hbl : l + 1 ≤ bnd l := by unfold bnd; omega
  simp only [F, mem_filter] at hQ₀
  obtain ⟨h0A, h0b⟩ := hQ₀
  have key : ∀ Q ∈ F, LP q l Q.2.2 = LP q l Q₀.2.2 := by
    intro Q hQ
    simp only [F, mem_filter] at hQ
    obtain ⟨hQA, hQb⟩ := hQ
    have e : Q.1 = Q₀.1 ∧ Q.2.1 = Q₀.2.1 ∧ Q.2.2.2 = Q₀.2.2.2 := by
      rw [← h0b] at hQb; simpa using hQb
    have d1 := (hA Q hQA).2.2
    have d0 := (hA Q₀ h0A).2.2
    rw [e.1, e.2.1] at d1
    have hd := dvd_sub d1 d0
    have : (LP q k Q₀.1.1 - LP q k Q₀.1.2 - (LP q l Q₀.2.1 - LP q l Q.2.2)) -
        (LP q k Q₀.1.1 - LP q k Q₀.1.2 - (LP q l Q₀.2.1 - LP q l Q₀.2.2)) =
        LP q l Q.2.2 - LP q l Q₀.2.2 := by ring
    rw [this] at hd
    exact eq_of_dvd_small hp9 hbl (LP_lt hq (hA Q hQA).1 (hA Q hQA).2.1)
      (LP_lt hq (hA Q₀ h0A).1 (hA Q₀ h0A).2.1) hd
  have hinj : Set.InjOn (fun Q : Quad => Q.2.2.1) F := by
    intro Q hQ Q' hQ' he
    simp only [F, coe_filter, Set.mem_ofPred_eq] at hQ hQ'
    have a := hQ.2.trans hQ'.2.symm
    obtain ⟨a1, a2, a3, a4⟩ := Q
    obtain ⟨b1, b2, b3, b4⟩ := Q'
    simp only [Prod.mk.injEq] at a he ⊢
    exact ⟨a.1, a.2.1, he, a.2.2⟩
  rw [← card_image_of_injOn hinj]
  refine le_trans (card_le_card ?_) (card_LP_fiber hq (A := Lab q l) subset_rfl
    (σ := Q₀.2.2.2) (hA Q₀ h0A).2.1 (LP q l Q₀.2.2))
  intro n hn
  obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hn
  simp only [mem_filter]
  refine ⟨(hA Q (mem_filter.mp hQ).1).1, ?_⟩
  have := key Q hQ
  simp only [F, mem_filter] at hQ
  have e : Q.2.2.2 = Q₀.2.2.2 := by
    have := hQ.2; rw [← h0b] at this; simp only [Prod.mk.injEq] at this; exact this.2.2
  rw [← e]; exact this

theorem Sat_mem {k l : ℕ} {ωl : Om q l} {Q : Quad} (hQ : Q ∈ Sat q k l ωl) : Q ∈ base q k l :=
  (mem_filter.mp hQ).1

theorem hA_n2 {k l : ℕ} (hk : k0s ≤ k) (ωl : Om q l) :
    ∀ Q ∈ Sat q k l ωl, Q.1.2.1 ∈ Lab q k ∧ (Q.1.1.1 ∈ Lab q k ∧ (Q.1.1.2 = 1 ∨ Q.1.1.2 = -1)) ∧
      (Q.1.2.2 = 1 ∨ Q.1.2.2 = -1) ∧
      ((9 * q : ℕ) : ℤ) ^ bnd k ∣ (LP q k Q.1.1 - LP q k Q.1.2) -
        (P q ωl Q.2.1 - P q ωl Q.2.2) := by
  intro Q hQ
  obtain ⟨a, b, -, -⟩ := mem_base.mp (Sat_mem hq hQ)
  exact ⟨b.1, a, b.2, Sat_cong_k hq hk hQ⟩

/-- **All satisfiable quadruples.** -/
theorem card_Sat_le {k l : ℕ} (hk : k0s ≤ k) (ωl : Om q l) (A : Finset Quad)
    (hA : A ⊆ Sat q k l ωl) :
    A.card ≤ 2 ^ kap k * ((EL q k).card * (2 * ((EL q l).card * (EL q l).card))) := by
  have h := card_le_mul_card_image_of_maps_to (s := A) (f := fun Q : Quad => (Q.1.1, Q.1.2.2, Q.2))
    (t := EL q k ×ˢ Sg ×ˢ (EL q l ×ˢ EL q l)) ?_ (2 ^ kap k) ?_
  · simpa [card_product, card_Sg] using h
  · intro Q hQ
    have hb := Sat_mem hq (hA hQ)
    simp only [base, mem_product] at hb
    simp only [mem_product]
    refine ⟨hb.1.1, ?_, hb.2⟩
    have := hb.1.2; simp only [EL, mem_product] at this; exact this.2
  · intro b _
    refine le_trans (card_le_card (filter_subset_filter _ hA)) ?_
    exact fiber_n2 hq hk _ (fun Q => P q ωl Q.2.1 - P q ωl Q.2.2) (hA_n2 hq hk ωl)
      (fun Q _ Q' _ h => by simp only [h]) b

end Sat

end Erdos1194PerfectDifferences
