import Conjectures.Erdos132RareDistances.Contacts
import Conjectures.Erdos132RareDistances.Triples

/-!
# Counting all the cores together

The union of the cores has `O(n)` edges, up to edges near irregular and exceptional points.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

section
variable {P : Finset ℂ} {Λ : Finset ℝ} {r D : ℝ} {M : ℕ} {C : ℝ → Finset ℂ}

/-- Good contacts at a good point, outside the contacts whose radius class is entirely radial. -/
theorem Long.exists_contacts (hL : Long P Λ r D M) (hC : Cores P C) {p : ℂ} (hreg : Regular P r p)
    (hex : ¬ Exceptional P Λ (forced Λ) C p) :
    ∃ Q ⊆ P.filter (Good P Λ r C p), (∀ q ∈ Q, ∀ y ∈ Q, q ≠ y → dist q y ∉ forced Λ) ∧
      (P.filter (CoreAdj Λ C p)).card ≤
        Q.card + 28 + 2 * (P.filter fun q => CoreAdj Λ C p q ∧ ¬ Good P Λ r C p q).card := by
  set G := P.filter (Good P Λ r C p) with hG
  set B := P.filter fun q => CoreAdj Λ C p q ∧ ¬ Good P Λ r C p q with hB
  have hsplit : (P.filter (CoreAdj Λ C p)).card ≤ G.card + B.card := by
    refine (card_le_card fun q hq => ?_).trans (card_union_le _ _)
    obtain ⟨h1, h2⟩ := mem_filter.1 hq
    by_cases h : Good P Λ r C p q
    · exact mem_union_left _ (mem_filter.2 ⟨h1, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨h1, h2, h⟩)
  rcases G.eq_empty_or_nonempty with h0 | hne
  · exact ⟨∅, empty_subset _, by simp, by rw [h0] at hsplit; simp at hsplit ⊢; omega⟩
  obtain ⟨q₀, hq₀, hmin⟩ := exists_min_image G (fun q => dist p q) hne
  have hq0 := (mem_filter.1 hq₀).2
  set Q := G.filter fun q => ∃ q' ∈ G, dist p q' = dist p q ∧ ¬ Radial D p q₀ q' with hQ
  set R := G.filter fun q => ¬ ∃ q' ∈ G, dist p q' = dist p q ∧ ¬ Radial D p q₀ q' with hR
  have hsum : Q.card + R.card = G.card := card_filter_add_card_filter_not _
  have hRrad : ∀ q ∈ R, ∀ q' ∈ G, dist p q' = dist p q → Radial D p q₀ q' := by
    intro q hq q' hq' hd
    by_contra hn
    exact (mem_filter.1 hq).2 ⟨q', hq', hd, hn⟩
  have hRc : R.card ≤ 28 + B.card := by
    by_cases h28 : R.card ≤ 28
    · omega
    set R' := G.filter (Radial D p q₀) with hR'
    have hRR : R ⊆ R' := fun q hq => mem_filter.2 ⟨(mem_filter.1 hq).1, hRrad q hq q (mem_filter.1 hq).1 rfl⟩
    have hinj := hL.radial_inj hC hreg hex hq0 R' ((Nat.lt_of_not_le h28).trans_le (card_le_card hRR))
      fun q hq => ⟨(mem_filter.1 (mem_filter.1 hq).1).2, (mem_filter.1 hq).2⟩
    have hsec : ∀ q ∈ R, ∃ w ∈ B, dist p w = dist p q := by
      intro q hq
      have hqG := (mem_filter.1 hq).1
      obtain ⟨w, hw, hwq, hd, ha⟩ := hC.second (mem_filter.1 hqG).2.1
      refine ⟨w, mem_filter.2 ⟨hw, ha, fun hg => hwq ?_⟩, hd⟩
      have hwG : w ∈ G := mem_filter.2 ⟨hw, hg⟩
      exact hinj w (mem_filter.2 ⟨hwG, hRrad q hq w hwG hd⟩) q (hRR hq) hd
    choose! f hf hfd using hsec
    have := card_le_card_of_injOn f hf fun q hq q' hq' h =>
      hinj q (hRR hq) q' (hRR hq') (by rw [← hfd q hq, ← hfd q' hq', h])
    omega
  refine ⟨Q, filter_subset _ _, ?_, by omega⟩
  refine hL.no_forced hC hreg hex hq0.1 Q fun q hq => ?_
  obtain ⟨hqG, q', hq', hd, hn⟩ := mem_filter.1 hq
  exact ⟨(mem_filter.1 hqG).2.1, hmin q hqG, q', mem_filter.2 ⟨hq', q', hq', rfl, hn⟩, hd, hn⟩

/-- The selected contacts are counted by the triples of common long neighbours. -/
theorem Long.sum_contacts (hL : Long P Λ r D M) (hC : Cores P C) (hn : 6 ≤ P.card) (Q : ℂ → Finset ℂ)
    (hQ : ∀ p ∈ P, ∀ q ∈ Q p, Good P Λ r C p q)
    (hf : ∀ p ∈ P, ∀ q ∈ Q p, ∀ y ∈ Q p, q ≠ y → dist q y ∉ forced Λ) :
    ∑ p ∈ P, (Q p).card ≤ 172032 * P.card := by
  by_cases hP : ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, cr a b c ≠ 0
  swap
  · push Not at hP
    refine le_trans (le_of_eq ?_) (Nat.zero_le _)
    refine sum_eq_zero fun p hp => card_eq_zero.2 (eq_empty_of_forall_notMem fun q hq => ?_)
    have hg := hQ p hp q hq
    obtain ⟨a, ha, b, hb, -, -, hab, -, -⟩ := exists_two_more hg.2.2 p
    exact hg.2.2 ⟨a, b, hab, fun w hw _ => hP a ha b hb w hw⟩
  obtain ⟨T, hT, hT3, hsel⟩ := exists_triples P hP hn
  have key : ∀ p ∈ P, ∀ q ∈ Q p, ∃ t ∈ T, p ∈ t ∧ ∀ v ∈ t, v ∈ P ∧ r ≤ dist q v := by
    intro p hp q hq
    have hg := hQ p hp q hq
    obtain ⟨a, ha, b, hb, hpa, hpb, hab, hra, hrb⟩ := exists_two_more hg.2.2 p
    have hqp : r ≤ dist q p := by rw [dist_comm]; exact (hL.le _ hg.1.1).1
    refine hsel q r hL.pos ?_ p hp hqp
    have : ({p, a, b} : Finset ℂ) ⊆ P.filter fun v => r ≤ dist q v := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> exact mem_filter.2 ⟨by assumption, by assumption⟩
    rw [← card_eq_three.2 ⟨p, a, b, hpa, hpb, hab, rfl⟩]
    exact card_le_card this
  have h1 : ∀ p ∈ P, (Q p).card ≤ ∑ t ∈ T, if p ∈ t then 28 else 0 := by
    intro p hp
    have hcov : Q p ⊆ (T.filter fun t => p ∈ t).biUnion fun t => (Q p).filter fun q => ∀ v ∈ t, v ∈ P ∧ r ≤ dist q v := by
      intro q hq
      obtain ⟨t, ht, hpt, hv⟩ := key p hp q hq
      exact mem_biUnion.2 ⟨t, mem_filter.2 ⟨ht, hpt⟩, mem_filter.2 ⟨hq, hv⟩⟩
    rw [← sum_filter, sum_const, smul_eq_mul]
    refine (card_le_card hcov).trans (card_biUnion_le_card_mul _ _ _ fun t ht => ?_)
    obtain ⟨ht, hpt⟩ := mem_filter.1 ht
    by_contra hlt
    have hlt := Nat.lt_of_not_le hlt
    have h2 : (t.erase p).card = 2 := by rw [card_erase_of_mem hpt, hT3 t ht]
    obtain ⟨a, b, hab, he⟩ := card_eq_two.1 h2
    have hat : a ∈ t.erase p := by rw [he]; simp
    have hbt : b ∈ t.erase p := by rw [he]; simp
    obtain ⟨hap, hat⟩ := mem_erase.1 hat; obtain ⟨hbp, hbt⟩ := mem_erase.1 hbt
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (lt_trans (by norm_num) hlt)
    have hx' := mem_filter.1 hx
    have hF := hL.forced_pins hap.symm hbp.symm hab hp (hx'.2 a hat).1 (hx'.2 b hbt).1 _ (fun q hq =>
      (Long.mem_of_adj hC (hQ p hp q (mem_filter.1 hq).1).1).2) hlt (fun q hq => by
        obtain ⟨g1, g2⟩ := mem_filter.1 hq
        exact ⟨(g2 p hpt).2, (g2 a hat).2, (g2 b hbt).2, (hQ p hp q g1).2.2⟩) x hx y hy
    exact hf p hp x hx'.1 y (mem_filter.1 hy).1 hxy hF
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  have h2 : ∀ t ∈ T, (∑ p ∈ P, if p ∈ t then 28 else 0) ≤ 84 := by
    intro t ht
    rw [← sum_filter, sum_const, smul_eq_mul]
    have : (P.filter fun p => p ∈ t).card ≤ 3 := by
      rw [← hT3 t ht]; exact card_le_card fun p hp => (mem_filter.1 hp).2
    omega
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, smul_eq_mul]; omega

theorem Cores.sum_symm (S : Finset ℂ) :
    ∑ p ∈ P, (S.filter (CoreAdj Λ C p)).card = ∑ q ∈ S, (P.filter (CoreAdj Λ C q)).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
  by_cases h : CoreAdj Λ C p q
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]

/-- The number of ordered core edges. -/
theorem Long.core_count (hL : Long P Λ r D M) (hC : Cores P C) (hn : 6 ≤ P.card) (hJ : 1 ≤ Λ.card) :
    ∑ p ∈ P, (P.filter (CoreAdj Λ C p)).card ≤ 172068 * P.card +
      7 * ((P.filter fun p => ¬ Regular P r p).card * (8 * Λ.card ^ 2) ^ 2) +
      3 * ((P.filter (Exceptional P Λ (forced Λ) C)).card * (8 * Λ.card ^ 2)) := by
  set I := P.filter fun p => ¬ Regular P r p with hI
  set E := P.filter (Exceptional P Λ (forced Λ) C) with hE
  set δ := 8 * Λ.card ^ 2 with hδ
  have hδ1 : 1 ≤ δ := by rw [hδ]; have := Nat.pow_le_pow_left hJ 2; omega
  have deg : ∀ p, (P.filter (CoreAdj Λ C p)).card ≤ δ := fun p => hL.card_coreAdj hC p
  have big : ∀ S : Finset ℂ, ∑ p ∈ S, (P.filter (CoreAdj Λ C p)).card ≤ S.card * δ := fun S => by
    rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun p _ => deg p
  -- contacts at collinear points
  set L := P.filter fun q => Collin P r q with hLdef
  have hLs : ∑ q ∈ L, (P.filter (CoreAdj Λ C q)).card ≤ 4 * P.card + (I.card * δ + E.card * δ + I.card * δ * δ) := by
    set N := P.filter fun q => ∃ w ∈ I, CoreAdj Λ C q w with hN
    have hNc : N.card ≤ I.card * δ := by
      have : N ⊆ I.biUnion fun w => P.filter (CoreAdj Λ C w) := by
        intro q hq
        obtain ⟨hq, w, hw, ha⟩ := mem_filter.1 hq
        exact mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨hq, ha.symm⟩⟩
      exact (card_le_card this).trans (card_biUnion_le_card_mul _ _ _ fun w _ => deg w)
    have h4 : ∀ q ∈ L, (P.filter (CoreAdj Λ C q)).card ≤ 4 + if q ∈ I ∪ E ∪ N then δ else 0 := by
      intro q hq
      obtain ⟨hqP, hcol⟩ := mem_filter.1 hq
      split_ifs with h
      · exact (deg q).trans (Nat.le_add_left _ _)
      · simp only [mem_union, not_or] at h
        refine hL.collin_card hC ?_ ?_ ?_ hcol
        · by_contra h1; exact h.1.1 (mem_filter.2 ⟨hqP, h1⟩)
        · intro h1; exact h.1.2 (mem_filter.2 ⟨hqP, h1⟩)
        · intro w hw ha
          by_contra h1; exact h.2 (mem_filter.2 ⟨hqP, w, mem_filter.2 ⟨hw, h1⟩, ha⟩)
    refine (sum_le_sum h4).trans ?_
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]
    have h5 : L.card ≤ P.card := card_le_card (filter_subset _ _)
    have h6 : (L.filter fun q => q ∈ I ∪ E ∪ N).card ≤ I.card + E.card + I.card * δ :=
      (card_le_card fun q hq => (mem_filter.1 hq).2).trans ((card_union_le _ _).trans
        (Nat.add_le_add (card_union_le _ _) hNc))
    have h7 := Nat.mul_le_mul_right δ h6
    rw [add_mul, add_mul] at h7
    omega
  -- bad contacts
  have hbad : ∑ p ∈ P, (P.filter fun q => CoreAdj Λ C p q ∧ ¬ Good P Λ r C p q).card
      ≤ I.card * δ + (4 * P.card + (I.card * δ + E.card * δ + I.card * δ * δ)) := by
    refine le_trans (b := ∑ p ∈ P, ((I.filter (CoreAdj Λ C p)).card + (L.filter (CoreAdj Λ C p)).card)) ?_ ?_
    · refine sum_le_sum fun p _ => (card_le_card fun q hq => ?_).trans (card_union_le _ _)
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hq
      by_cases h : Regular P r q
      · refine mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨h1, ?_⟩, h2⟩)
        by_contra h4; exact h3 ⟨h2, h, h4⟩
      · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨h1, h⟩, h2⟩)
    · rw [sum_add_distrib, Cores.sum_symm I, Cores.sum_symm L]
      exact Nat.add_le_add (big I) hLs
  -- good centers
  have hsel : ∀ p, ∃ Q : Finset ℂ, (p ∈ P → p ∉ I ∪ E → Q ⊆ P.filter (Good P Λ r C p) ∧
      (∀ q ∈ Q, ∀ y ∈ Q, q ≠ y → dist q y ∉ forced Λ) ∧ (P.filter (CoreAdj Λ C p)).card ≤
        Q.card + 28 + 2 * (P.filter fun q => CoreAdj Λ C p q ∧ ¬ Good P Λ r C p q).card) ∧
      (¬ (p ∈ P ∧ p ∉ I ∪ E) → Q = ∅) := by
    intro p
    by_cases h : p ∈ P ∧ p ∉ I ∪ E
    · obtain ⟨hp, h2⟩ := h
      simp only [mem_union, not_or] at h2
      obtain ⟨Q, h3, h4, h5⟩ := hL.exists_contacts hC (p := p)
        (by by_contra h1; exact h2.1 (mem_filter.2 ⟨hp, h1⟩)) (fun h1 => h2.2 (mem_filter.2 ⟨hp, h1⟩))
      exact ⟨Q, fun _ _ => ⟨h3, h4, h5⟩, fun h => absurd ⟨hp, by simpa only [mem_union, not_or] using h2⟩ h⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h, fun _ => rfl⟩
  choose Q hQ1 hQ2 using hsel
  have hQs := hL.sum_contacts hC hn Q (fun p hp q hq => by
      by_cases h : p ∉ I ∪ E
      · exact (mem_filter.1 ((hQ1 p hp h).1 hq)).2
      · rw [hQ2 p fun h' => h h'.2] at hq; simp at hq)
    (fun p hp => by
      by_cases h : p ∉ I ∪ E
      · exact (hQ1 p hp h).2.1
      · rw [hQ2 p fun h' => h h'.2]; simp)
  have hpt : ∀ p ∈ P, (P.filter (CoreAdj Λ C p)).card ≤ (Q p).card + 28 +
      2 * (P.filter fun q => CoreAdj Λ C p q ∧ ¬ Good P Λ r C p q).card + if p ∈ I ∪ E then δ else 0 := by
    intro p hp
    split_ifs with h
    · exact (deg p).trans (Nat.le_add_left _ _)
    · exact (hQ1 p hp h).2.2
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← sum_filter,
    sum_const, smul_eq_mul]
  have h8 : (P.filter fun p => p ∈ I ∪ E).card * δ ≤ (I.card + E.card) * δ :=
    Nat.mul_le_mul_right _ ((card_le_card fun p hp => (mem_filter.1 hp).2).trans (card_union_le _ _))
  have h9 : I.card * δ ≤ I.card * δ * δ := Nat.le_mul_of_pos_right _ hδ1
  have h10 : I.card * δ ^ 2 = I.card * δ * δ := by ring
  rw [add_mul] at h8
  rw [h10]
  omega

end

end

end Erdos132RareDistances
