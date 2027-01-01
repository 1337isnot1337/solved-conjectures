import Conjectures.FugledeCyclicDensity.Isolate

/-!
# Divisibility forces a complete branch

Section 6 of the written proof: divisibility of all label counts produces a position that
splits on both sides with every label repeated once in each child. Deleting that position
proves the two small-prime assertions of section 4 by induction on the valuation.
-/

set_option linter.unusedSectionVars false

namespace FugledeCyclicDensity

open Finset

variable {p n h : ℕ} [hp : Fact p.Prime] [NeZero h] {A B : Finset (G p n h)} {v s : ℕ}

/-- If every selection prescribing `P` has all label counts divisible by `p` and at most one
position of `dual A` from each point on lies outside `P`, then some splitting position of `B`
outside `P` repeats every label in all children. -/
lemma Setup.branch (H : Setup A B v s) {P : Finset ℕ} (hP : P ⊆ lev B)
    (hcut : ∀ d, ((dual A).filter (d ≤ ·)).card ≤ (P.filter (d ≤ ·)).card + 1)
    (hdvd : ∀ c : ℕ → ℕ → ℕ, (∀ l β, c l β < p) → ∀ y, (p : ℤ) ∣ cnt (sel B P c) y)
    (hne : B.Nonempty) :
    ∃ q ∈ lev B, q ∉ P ∧ q ∈ dual A ∧ ∀ b ∈ B, ∀ t < p, ∃ b' ∈ B, b'.2 = b.2 ∧
      pre p q b'.1.val = pre p q b.1.val ∧ dig p q b'.1.val = t := by
  classical
  -- the region `m ≤ l` in which all prescribed positions belong to `dual A`
  obtain ⟨m, hm1, hm2⟩ : ∃ m, (∀ l ∈ P, m ≤ l → l ∈ dual A) ∧
      (m = 0 ∨ ∃ d ∈ P, d ∉ dual A ∧ m = d + 1) := by
    by_cases hne : (P.filter fun l => l ∉ dual A).Nonempty
    · obtain ⟨h1, h2⟩ := mem_filter.1 ((P.filter fun l => l ∉ dual A).max'_mem hne)
      refine ⟨(P.filter fun l => l ∉ dual A).max' hne + 1, fun l hl h3 => ?_,
        Or.inr ⟨_, h1, h2, rfl⟩⟩
      by_contra h4
      have := (P.filter fun l => l ∉ dual A).le_max' l (mem_filter.2 ⟨hl, h4⟩)
      omega
    · refine ⟨0, fun l hl _ => ?_, Or.inl rfl⟩
      by_contra h4
      exact hne ⟨l, mem_filter.2 ⟨hl, h4⟩⟩
  have huniq : ∀ q ∈ dual A, m ≤ q → q ∉ P → ∀ l ∈ dual A, m ≤ l → l ∉ P → l = q := by
    intro q h1 h2 h3 l h4 h5 h6
    by_contra h7
    have h8 : (insert l (insert q (P.filter (m ≤ ·)))) ⊆ (dual A).filter (m ≤ ·) := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_filter.2 ⟨h4, h5⟩
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_filter.2 ⟨h1, h2⟩
      · obtain ⟨a, b⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨hm1 x a b, b⟩
    have h9 := card_le_card h8
    rw [card_insert_of_notMem, card_insert_of_notMem] at h9
    · have := hcut m; omega
    · exact fun h => h3 (mem_filter.1 h).1
    · rw [mem_insert, not_or]
      exact ⟨h7, fun h => h6 (mem_filter.1 h).1⟩
  -- divisibility passes to the subtree of the region
  have step1 : ∀ c : ℕ → ℕ → ℕ, (∀ l β, c l β < p) → ∀ b0 ∈ sel B P c,
      (p : ℤ) ∣ cnt ((sel B P c).filter fun b => pre p m b.1.val = pre p m b0.1.val) b0.2 := by
    intro c hc b0 hb0
    rcases hm2 with rfl | ⟨d, hdP, hdA, rfl⟩
    · simp only [pre_zero, filter_true]; exact hdvd c hc _
    obtain ⟨hb0B, hb0c⟩ := mem_sel.1 hb0
    obtain ⟨e, hep, he⟩ : ∃ e < p, e ≠ dig p d b0.1.val := by
      by_cases h0 : dig p d b0.1.val = 0
      · exact ⟨1, hp.out.one_lt, by omega⟩
      · exact ⟨0, hp.out.pos, fun h => h0 h.symm⟩
    set c' := upd c d (pre p d b0.1.val) e with hc'
    have key : cnt (sel B P c) b0.2 = cnt (sel B P c') b0.2 +
        cnt ((sel B P c).filter fun b => pre p (d + 1) b.1.val = pre p (d + 1) b0.1.val) b0.2 := by
      refine cnt_split (fun b hb2 => ?_) (fun b hb2 hb hb' => ?_)
      · constructor
        · intro hb
          obtain ⟨hbB, hbc⟩ := mem_sel.1 hb
          by_cases h1 : pre p d b.1.val = pre p d b0.1.val
          · right
            refine mem_filter.2 ⟨hb, (pre_succ_iff _ _ _).2 ⟨h1, ?_⟩⟩
            rw [hbc d hdP, hb0c d hdP, h1]
          · left
            refine mem_sel.2 ⟨hbB, fun l hl => ?_⟩
            rw [hbc l hl, hc', upd_of_ne]
            rintro rfl; exact h1
        · rintro (hb | hb)
          · obtain ⟨hbB, hbc⟩ := mem_sel.1 hb
            refine mem_sel.2 ⟨hbB, fun l hl => ?_⟩
            rw [hbc l hl, hc', upd_of_ne]
            rintro rfl h1
            have h2 : dig p l b.1.val = e := by rw [hbc l hl, h1, hc', upd_self]
            exact hdA (H.pair.symm.first H.hph hbB hb0B hb2 (mem_lev.1 (hP hdP)).1
              ⟨h1, by rw [h2]; exact he⟩)
          · exact (mem_filter.1 hb).1
      · have h1 := (pre_succ_iff _ _ _).1 (mem_filter.1 hb').2
        have h2 := (mem_sel.1 hb).2 d hdP
        rw [h1.1, hc', upd_self, h1.2] at h2
        exact he h2.symm
    have h1 := hdvd c hc b0.2
    have h2 := hdvd c' (upd_lt hc _ _ hep) b0.2
    rw [key] at h1
    exact (dvd_add_right h2).1 h1
  -- the members of one such class are separated by a single position
  have step2 : ∀ c : ℕ → ℕ → ℕ, (∀ l β, c l β < p) → ∀ b0 ∈ sel B P c,
      ∃ q ∈ dual A, m ≤ q ∧ q ∉ P ∧ ∀ t < p, ∃ b' ∈ sel B P c, b'.2 = b0.2 ∧
        pre p q b'.1.val = pre p q b0.1.val ∧ dig p q b'.1.val = t := by
    intro c hc b0 hb0
    set X := ((sel B P c).filter fun b => pre p m b.1.val = pre p m b0.1.val).filter
      fun b => b.2 = b0.2 with hX
    have hmemX : ∀ {b}, b ∈ X ↔ b ∈ sel B P c ∧ pre p m b.1.val = pre p m b0.1.val ∧
        b.2 = b0.2 := by
      intro b; rw [hX, mem_filter, mem_filter, and_assoc]
    have hb0X : b0 ∈ X := hmemX.2 ⟨hb0, rfl, rfl⟩
    have hXp : p ≤ X.card := by
      have h1 := step1 c hc b0 hb0
      rw [cnt, Int.natCast_dvd_natCast] at h1
      exact Nat.le_of_dvd (card_pos.2 ⟨b0, hb0X⟩) h1
    have sep : ∀ b ∈ X, ∀ b' ∈ X, b ≠ b' → ∃ q ∈ dual A, m ≤ q ∧ q ∉ P ∧
        pre p q b.1.val = pre p q b'.1.val ∧ dig p q b.1.val ≠ dig p q b'.1.val := by
      intro b hb b' hb' hne
      obtain ⟨a1, a2, a3⟩ := hmemX.1 hb
      obtain ⟨b1, b2, b3⟩ := hmemX.1 hb'
      obtain ⟨q, hq, h1, h2⟩ := H.first (mem_sel.1 a1).1 (mem_sel.1 b1).1 (a3.trans b3.symm) hne
      refine ⟨q, hq, ?_, ?_, h1, h2⟩
      · by_contra h3
        exact h2 (dig_eq_of_pre (not_le.1 h3) (a2.trans b2.symm))
      · intro h3
        exact h2 (by rw [(mem_sel.1 a1).2 q h3, (mem_sel.1 b1).2 q h3, h1])
    obtain ⟨b1, hb1, b2, hb2, hb12⟩ := one_lt_card.1 (hp.out.one_lt.trans_le hXp)
    obtain ⟨q, hq, hmq, hqP, -, -⟩ := sep b1 hb1 b2 hb2 hb12
    refine ⟨q, hq, hmq, hqP, ?_⟩
    have hinj : Set.InjOn (fun b : G p n h => dig p q b.1.val) X := by
      intro b hb b' hb' he
      by_contra hne
      obtain ⟨q', hq', h1, h2, -, h3⟩ := sep b hb b' hb' hne
      rw [huniq q hq hmq hqP q' hq' h1 h2] at h3
      exact h3 he
    have himg : X.image (fun b : G p n h => dig p q b.1.val) = range p := by
      refine eq_of_subset_of_card_le (image_subset_iff.2 fun b _ => mem_range.2 (dig_lt _ _)) ?_
      rw [card_range, card_image_of_injOn hinj]; exact hXp
    intro t ht
    obtain ⟨b', hb', rfl⟩ := mem_image.1 (by rw [himg]; exact mem_range.2 ht)
    obtain ⟨a1, a2, a3⟩ := hmemX.1 hb'
    refine ⟨b', a1, a3, ?_, rfl⟩
    by_cases hne : b' = b0
    · rw [hne]
    obtain ⟨q', hq', h1, h2, h3, -⟩ := sep b' hb' b0 hb0X hne
    rwa [huniq q hq hmq hqP q' hq' h1 h2] at h3
  obtain ⟨b1, hb1⟩ := hne
  obtain ⟨q, hq, hmq, hqP, -⟩ := step2 (fun l _ => dig p l b1.1.val) (fun _ _ => dig_lt _ _) b1
    (mem_sel.2 ⟨hb1, fun _ _ => rfl⟩)
  have step3 : ∀ c : ℕ → ℕ → ℕ, (∀ l β, c l β < p) → ∀ b0 ∈ sel B P c, ∀ t < p,
      ∃ b' ∈ sel B P c, b'.2 = b0.2 ∧ pre p q b'.1.val = pre p q b0.1.val ∧
        dig p q b'.1.val = t := by
    intro c hc b0 hb0
    obtain ⟨q', hq', h1, h2, h3⟩ := step2 c hc b0 hb0
    rwa [huniq q hq hmq hqP q' hq' h1 h2] at h3
  have rep : ∀ b ∈ B, ∀ t < p, ∃ b' ∈ B, b'.2 = b.2 ∧
      pre p q b'.1.val = pre p q b.1.val ∧ dig p q b'.1.val = t := by
    intro b hb t ht
    obtain ⟨b', h1, h2⟩ := step3 (fun l _ => dig p l b.1.val) (fun _ _ => dig_lt _ _) b
      (mem_sel.2 ⟨hb, fun _ _ => rfl⟩) t ht
    exact ⟨b', (mem_sel.1 h1).1, h2⟩
  refine ⟨q, ?_, hqP, hq, rep⟩
  -- each label occurs equally often in all children
  set Q := P.filter (q < ·) with hQ
  let N : ℕ → ℕ → ZMod h → Finset (G p n h) := fun β t y => (child B q β t).filter fun b => b.2 = y
  have hN : ∀ {β t y b}, b ∈ N β t y ↔
      (b ∈ B ∧ pre p q b.1.val = β ∧ dig p q b.1.val = t) ∧ b.2 = y := by
    intro β t y b
    change b ∈ (child B q β t).filter _ ↔ _
    rw [mem_filter, mem_child]
  have upper : ∀ β t y, (N β t y).card ≤ p ^ Q.card := by
    intro β t y
    refine card_le_digits _ _ fun b hb b' hb' hne => ?_
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hN.1 hb
    obtain ⟨⟨b1, b2, b3⟩, b4⟩ := hN.1 hb'
    obtain ⟨l, hl, h1, h2⟩ := H.first a1 b1 (a4.trans b4.symm) hne
    have hql : q < l := by
      by_contra h3
      exact h2 (dig_eq_of_pre (Nat.lt_succ_of_le (not_lt.1 h3))
        ((pre_succ_iff _ _ _).2 ⟨a2.trans b2.symm, a3.trans b3.symm⟩))
    refine ⟨l, mem_filter.2 ⟨?_, hql⟩, h2⟩
    by_contra h3
    exact hql.ne' (huniq q hq hmq hqP l hl (hmq.trans hql.le) h3)
  have lower : ∀ b0 ∈ B, ∀ t < p, t ≠ dig p q b0.1.val →
      p ^ Q.card ≤ (N (pre p q b0.1.val) t b0.2).card := by
    intro b0 hb0 t ht hne
    have : Fintype.card (Q → Fin p) ≤ Fintype.card (N (pre p q b0.1.val) t b0.2) := by
      have ex : ∀ δ : Q → Fin p, ∃ b : N (pre p q b0.1.val) t b0.2,
          ∀ l : Q, dig p l.1 b.1.1.val = δ l := by
        intro δ
        let c : ℕ → ℕ → ℕ := fun l β =>
          if hl : l ∈ Q then (if dig p q β = t then (δ ⟨l, hl⟩ : ℕ) else dig p l b0.1.val)
          else dig p l b0.1.val
        have hc : ∀ l β, c l β < p := by
          intro l β
          simp only [c]
          split_ifs
          · exact (δ _).2
          · exact dig_lt _ _
          · exact dig_lt _ _
        have hb0c : b0 ∈ sel B P c := by
          refine mem_sel.2 ⟨hb0, fun l hl => ?_⟩
          simp only [c]
          split_ifs with h1 h2
          · rw [dig_pre (mem_filter.1 h1).2] at h2
            exact absurd h2.symm hne
          · rfl
          · rfl
        obtain ⟨b, h1, h2, h3, h4⟩ := step3 c hc b0 hb0c t ht
        obtain ⟨hbB, hbc⟩ := mem_sel.1 h1
        refine ⟨⟨b, hN.2 ⟨⟨hbB, h3, h4⟩, h2⟩⟩, fun l => ?_⟩
        obtain ⟨hlP, hql⟩ := mem_filter.1 l.2
        have h5 := hbc l.1 hlP
        simp only [c] at h5
        rw [dite_eq_left l.2, dig_pre hql, ite_eq_left h4] at h5
        exact h5
      choose f hf using ex
      refine Fintype.card_le_of_injective f fun δ δ' he => funext fun l => Fin.ext ?_
      rw [← hf δ l, ← hf δ' l, he]
    simpa using this
  have full : ∀ b0 ∈ B, ∀ t < p, (N (pre p q b0.1.val) t b0.2).card = p ^ Q.card := by
    intro b0 hb0 t ht
    refine le_antisymm (upper _ _ _) ?_
    by_cases h1 : t = dig p q b0.1.val
    · obtain ⟨e, hep, he⟩ : ∃ e < p, e ≠ t := by
        by_cases h0 : t = 0
        · exact ⟨1, hp.out.one_lt, by omega⟩
        · exact ⟨0, hp.out.pos, fun h => h0 h.symm⟩
      obtain ⟨b', h2, h3, h4, h5⟩ := rep b0 hb0 e hep
      have := lower b' h2 t ht (by rw [h5]; exact he.symm)
      rwa [h3, h4] at this
    · exact lower b0 hb0 t ht h1
  have hspl : Spl B (E (0, 0)) q := by
    rw [E_zero_zero]
    intro β t t' ht ht'
    simp only [sum_const, nsmul_eq_mul, mul_one]
    have h1 : ∀ t, (child B q β t).card = ∑ y : ZMod h, (N β t y).card := fun t =>
      card_eq_sum_card_fiberwise (fun _ _ => mem_coe.2 (mem_univ _))
    have h2 : ∀ t < p, ∀ t' < p, ∀ y, (N β t y).card ≤ (N β t' y).card := by
      intro t ht t' ht' y
      rcases (N β t y).eq_empty_or_nonempty with h3 | ⟨b, hb⟩
      · rw [h3, card_empty]; exact Nat.zero_le _
      · obtain ⟨⟨a1, rfl, a3⟩, rfl⟩ := hN.1 hb
        rw [full b a1 t ht, full b a1 t' ht']
    have h3 : (child B q β t).card = (child B q β t').card := by
      rw [h1, h1]
      exact sum_congr rfl fun y _ => le_antisymm (h2 t ht t' ht' y) (h2 t' ht' t ht y)
    exact_mod_cast h3
  have hqn := (mem_dual.1 hq).1
  refine mem_lev.2 ⟨hqn, not_not.2 ?_⟩
  simpa using hat_of_spl hqn hspl 1

/-- When each label is repeated once in all children at `r`, deleting `r` divides the
character sums at differences of rows agreeing through `r` by `p`. -/
lemma Setup.hat_del (H : Setup A B v s) {r : ℕ} (hv : (lev B).card = v) (hr : r ∈ lev B)
    (hmax : ∀ l ∈ lev B, l ≤ r)
    (rep : ∀ b ∈ B, ∀ t < p, ∃ b' ∈ B, b'.2 = b.2 ∧
      pre p r b'.1.val = pre p r b.1.val ∧ dig p r b'.1.val = t)
    {c : ℕ → ℕ} (hc : ∀ β, c β < p) {z z' : ZMod (p ^ n)}
    (hz : pre p (n - r) z.val = pre p (n - r) z'.val) (x : ZMod h) :
    (p : ℂ) * hat (del B r c) (z - z', x) = hat B (z - z', x) := by
  have hrn := (mem_lev.1 hr).1
  have hE : ∀ b b' : G p n h, b.2 = b'.2 → pre p r b.1.val = pre p r b'.1.val →
      E (z - z', x) b = E (z - z', x) b' := by
    intro b b' h1 h2
    simp only [E, h1, sub_mul_congr hrn.le hz h2]
  have hspl : Spl B (E (z - z', x)) r := by
    intro β t t' ht ht'
    change ∑ b ∈ child B r β t, _ = ∑ b ∈ child B r β t', _
    have ex : ∀ t < p, ∀ t' < p, ∀ b ∈ child B r β t, ∃ b' ∈ child B r β t', b'.2 = b.2 := by
      intro t ht t' ht' b hb
      obtain ⟨a1, a2, a3⟩ := mem_child.1 hb
      obtain ⟨b', h1, h2, h3, h4⟩ := rep b a1 t' ht'
      exact ⟨b', mem_child.2 ⟨h1, h3.trans a2, h4⟩, h2⟩
    have inj : ∀ t, ∀ b ∈ child B r β t, ∀ b' ∈ child B r β t, b.2 = b'.2 → b = b' := by
      intro t b hb b' hb' h2
      obtain ⟨a1, a2, a3⟩ := mem_child.1 hb
      obtain ⟨b1, b2, b3⟩ := mem_child.1 hb'
      exact H.child_inj hv hmax a1 b1 h2 (a2.trans b2.symm) (a3.trans b3.symm)
    choose f hf1 hf2 using ex t ht t' ht'
    refine sum_bij f hf1 (fun b hb b' hb' he => ?_) (fun b' hb' => ?_) fun b hb => ?_
    · exact inj t b hb b' hb' (by rw [← hf2 b hb, ← hf2 b' hb', he])
    · obtain ⟨b, hb, h1⟩ := ex t' ht' t ht b' hb'
      exact ⟨b, hb, inj t' _ (hf1 b hb) _ hb' ((hf2 b hb).trans h1)⟩
    · exact hE _ _ (hf2 b hb).symm
        ((mem_child.1 hb).2.1.trans (mem_child.1 (hf1 b hb)).2.1.symm)
  have := hspl.peel (fun _ => True) c hc
  simp only [true_and, filter_true] at this
  exact this

end FugledeCyclicDensity
