import Conjectures.FugledeCyclicDensity.Support

/-!
# Isolating one prefix

Products of a difference of two children with differences of full selections. This is the last
part of section 5 of the written proof.
-/

set_option linter.unusedSectionVars false

namespace FugledeCyclicDensity

open Finset

variable {p n h : ℕ} [hp : Fact p.Prime] [NeZero h]

/-- The prescription `c` with the value at position `l₀` and prefix `β₀` replaced by `e`. -/
def upd (c : ℕ → ℕ → ℕ) (l₀ β₀ e : ℕ) : ℕ → ℕ → ℕ :=
  fun l β => if l = l₀ ∧ β = β₀ then e else c l β

lemma upd_self (c : ℕ → ℕ → ℕ) (l₀ β₀ e : ℕ) : upd c l₀ β₀ e l₀ β₀ = e := by simp [upd]

lemma upd_of_ne (c : ℕ → ℕ → ℕ) {l₀ β₀ l β : ℕ} (e : ℕ) (H : l = l₀ → β ≠ β₀) :
    upd c l₀ β₀ e l β = c l β := ite_eq_right fun h => H h.1 h.2

lemma upd_lt {c : ℕ → ℕ → ℕ} (hc : ∀ l β, c l β < p) (l₀ β₀ : ℕ) {e : ℕ} (he : e < p) (l β : ℕ) :
    upd c l₀ β₀ e l β < p := by
  rw [upd]; split_ifs <;> [exact he; exact hc _ _]

lemma cnt_split {X X' X'' : Finset (G p n h)} {y : ZMod h}
    (H : ∀ b : G p n h, b.2 = y → (b ∈ X ↔ b ∈ X' ∨ b ∈ X''))
    (H' : ∀ b : G p n h, b.2 = y → b ∈ X' → b ∉ X'') : cnt X y = cnt X' y + cnt X'' y := by
  classical
  have h1 : X.filter (fun b => b.2 = y) =
      X'.filter (fun b => b.2 = y) ∪ X''.filter (fun b => b.2 = y) := by
    ext b
    simp only [mem_union, mem_filter]
    constructor
    · rintro ⟨a, b⟩; exact ((H _ b).1 a).imp (⟨·, b⟩) (⟨·, b⟩)
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact ⟨(H _ b).2 (Or.inl a), b⟩
      · exact ⟨(H _ b).2 (Or.inr a), b⟩
  rw [cnt, h1, card_union_of_disjoint, Nat.cast_add, cnt, cnt]
  rw [disjoint_left]
  intro b h2 h3
  exact H' b (mem_filter.1 h2).2 (mem_filter.1 h2).1 (mem_filter.1 h3).1

variable {A B : Finset (G p n h)} {v s r : ℕ}

/-- The difference of two full selections is supported on `W` modulo `p`. -/
lemma dv_full_sub (hph : p.Coprime h) {c c' : ℕ → ℕ → ℕ} (hc : ∀ l β, c l β < p)
    (hc' : ∀ l β, c' l β < p) {x : ZMod h} (hx : ¬ W B x) :
    Dv p (ft (cnt (sel B (lev B) c) - cnt (sel B (lev B) c')) x) := by
  rw [ft_sub]
  by_cases h0 : x = 0
  · subst h0
    have h1 := card_sel_mul hph hc (B := B) Subset.rfl
    rw [← card_sel_mul hph hc' (B := B) Subset.rfl] at h1
    rw [ft_cnt_zero, ft_cnt_zero, Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) h1, sub_self]
    exact Dv.zero
  · have : ∀ u, ¬ Us B u x := fun u hu => hx ⟨h0, u, hu⟩
    exact (dv_full hph hc this).sub (dv_full hph hc' this)

/-- A full selection minus one is supported on `W` modulo `p`. -/
lemma Setup.dv_full_one (H : Setup A B v s) (hv : (lev B).card = v) (hsh : (p : ℤ) ∣ s - h)
    {c : ℕ → ℕ → ℕ} (hc : ∀ l β, c l β < p) {x : ZMod h} (hx : ¬ W B x) :
    Dv p (ft (cnt (sel B (lev B) c) - 1) x) := by
  rw [ft_sub, ft_one]
  by_cases h0 : x = 0
  · subst h0
    have h1 := card_sel_mul H.hph hc (B := B) Subset.rfl
    rw [hv, H.card] at h1
    rw [ft_cnt_zero, Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) h1, ite_eq_left rfl]
    exact_mod_cast Dv.int (p := p) hsh
  · rw [ite_eq_right h0, sub_zero]
    exact dv_full H.hph hc fun u hu => hx ⟨h0, u, hu⟩

/-- Two full selections whose transforms isolate a child of the prefix `w`. -/
lemma Setup.multiplier (H : Setup A B v s) (hv : (lev B).card = v) (hsh : (p : ℤ) ∣ s - h)
    (hp3 : 3 ≤ p) (hr : r ∈ lev B) (hmax : ∀ l ∈ lev B, l ≤ r) {c : ℕ → ℕ → ℕ}
    (hc : ∀ l β, c l β < p) {w : ℕ} (hw : ∀ l ∈ lev B, l < r → dig p l w = c l (pre p l w))
    {i j : ℕ} (hi : i < p) (hj : j < p) :
    ∃ σ : ℤ, ((σ = 0 ∨ σ = 1) ∧ ∀ k, k = i ∨ k = j → ∃ φ : ZMod h → ℤ,
      (∀ x, ¬ W B x → Dv p (ft φ x)) ∧
      ∀ b0 ∈ B, pre p r b0.1.val = w → (dig p r b0.1.val = i ∨ dig p r b0.1.val = j) →
        φ b0.2 = cnt (child B r w k) b0.2 - σ) := by
  classical
  have hk : ∀ k, k = i ∨ k = j → k < p := by rintro k (rfl | rfl) <;> assumption
  have follow : ∀ b0 : G p n h, pre p r b0.1.val = w → ∀ l ∈ lev B, l < r →
      dig p l b0.1.val = c l (pre p l b0.1.val) := by
    intro b0 h1 l hl hlr
    rw [← dig_pre hlr, ← pre_pre hlr.le, h1, hw l hl hlr]
  by_cases hne : ((lev B).filter fun l => l ∉ dual A).Nonempty
  · refine ⟨0, Or.inl rfl, fun k hkij => ?_⟩
    set d := ((lev B).filter fun l => l ∉ dual A).max' hne with hd
    obtain ⟨hdB, hdA⟩ := mem_filter.1 (((lev B).filter fun l => l ∉ dual A).max'_mem hne)
    rw [← hd] at hdB hdA
    have hdr := hmax d hdB
    have hm : ∀ l ∈ dual A, d ≤ l → l ∈ lev B := by
      have h1 := H.cut (d + 1)
      have h2 : (lev B).filter (d + 1 ≤ ·) ⊆ (dual A).filter (d + 1 ≤ ·) := by
        intro l hl
        obtain ⟨h3, h4⟩ := mem_filter.1 hl
        refine mem_filter.2 ⟨?_, h4⟩
        by_contra h5
        exact absurd (le_max' _ l (mem_filter.2 ⟨h3, h5⟩)) (by rw [← hd]; omega)
      have h3 := eq_of_subset_of_card_le h2 (by omega)
      intro l hl hdl
      have h4 : l ≠ d := fun h => hdA (h ▸ hl)
      have h5 : l ∈ (dual A).filter (d + 1 ≤ ·) := mem_filter.2 ⟨hl, by omega⟩
      rw [← h3] at h5
      exact (mem_filter.1 h5).1
    obtain ⟨e, hep, he1, he2⟩ : ∃ e < p, (d = r → e ≠ i ∧ e ≠ j) ∧ (d < r → e ≠ dig p d w) := by
      by_cases hdr' : d = r
      · have : ∃ e < 3, e ≠ i ∧ e ≠ j := by
          by_contra h1
          push Not at h1
          have a0 := h1 0 (by norm_num)
          have a1 := h1 1 (by norm_num)
          have a2 := h1 2 (by norm_num)
          omega
        obtain ⟨e, h1, h2⟩ := this
        exact ⟨e, by omega, fun _ => h2, fun h => absurd h (by omega)⟩
      · by_cases h0 : dig p d w = 0
        · exact ⟨1, by omega, fun h => absurd h hdr', fun _ => by omega⟩
        · exact ⟨0, by omega, fun h => absurd h hdr', fun _ => by omega⟩
    set c1 := upd c r w k with hc1
    set c2 := upd c1 d (pre p d w) e with hc2
    have hc1' : ∀ l β, c1 l β < p := upd_lt hc _ _ (hk k hkij)
    have hc2' : ∀ l β, c2 l β < p := upd_lt hc1' _ _ hep
    refine ⟨cnt (sel B (lev B) c1) - cnt (sel B (lev B) c2),
      fun x hx => dv_full_sub H.hph hc1' hc2' hx, ?_⟩
    intro b0 hb0 hpre hdig
    have c1lt : ∀ l β, l < r → c1 l β = c l β := fun l β h1 =>
      upd_of_ne c k (fun h => absurd h h1.ne)
    have c2eq : ∀ l β, l ≠ d → c2 l β = c1 l β := fun l β h1 =>
      upd_of_ne c1 e (fun h => absurd h h1)
    have hdw : pre p d b0.1.val = pre p d w := by rw [← hpre, pre_pre hdr]
    have key : cnt (sel B (lev B) c1) b0.2 =
        cnt (sel B (lev B) c2) b0.2 + cnt (child B r w k) b0.2 := by
      refine cnt_split (fun b hb2 => ?_) (fun b hb2 hb hb' => ?_)
      · constructor
        · intro hb
          obtain ⟨hbB, hb⟩ := mem_sel.1 hb
          by_cases hT : pre p r b.1.val = w
          · right
            refine mem_child.2 ⟨hbB, hT, ?_⟩
            rw [hb r hr, hT, hc1, upd_self]
          · left
            refine mem_sel.2 ⟨hbB, fun l hl => ?_⟩
            by_cases hld : l = d
            · subst hld
              rw [hb d hl, hc2, upd_of_ne]
              intro _ h1
              apply hT
              rw [← hpre]
              refine H.reach hmax (m := d) hm (c := c) hbB hb0 hb2 (h1.trans hdw.symm) ?_
                fun l hl _ hlr => follow b0 hpre l hl hlr
              intro l hl _ hlr
              rw [hb l hl, c1lt l _ hlr]
            · rw [c2eq l _ hld]; exact hb l hl
        · rintro (hb | hb)
          · obtain ⟨hbB, hb⟩ := mem_sel.1 hb
            refine mem_sel.2 ⟨hbB, fun l hl => ?_⟩
            by_cases hld : l = d
            · subst hld
              rw [hb d hl, hc2, upd_of_ne]
              intro _ h1
              have h4 : dig p d b.1.val = e := by rw [hb d hl, h1, hc2, upd_self]
              have h2 : pre p r b.1.val = pre p r b0.1.val := by
                refine H.reach hmax (m := d) hm (c := c) hbB hb0 hb2 (h1.trans hdw.symm) ?_
                  fun l hl _ hlr => follow b0 hpre l hl hlr
                intro l hl hdl hlr
                by_cases hld : l = d
                · subst hld
                  have h3 := H.pair.symm
                  exfalso
                  have h5 : dig p d b.1.val ≠ dig p d b0.1.val := by
                    rw [h4, ← dig_pre hlr b0.1.val, hpre]; exact he2 hlr
                  exact hdA (h3.first H.hph hbB hb0 hb2 (mem_lev.1 hdB).1
                    ⟨h1.trans hdw.symm, h5⟩)
                · rw [hb l hl, c2eq l _ hld, c1lt l _ hlr]
              rcases hdr.lt_or_eq with h5 | h5
              · refine he2 h5 ?_
                rw [← h4, ← dig_pre h5, h2, hpre]
              · have h6 : dig p d b.1.val ≠ dig p d b0.1.val := by
                  rw [h4, h5]
                  rcases hdig with h7 | h7 <;> rw [h7]
                  · exact (he1 h5).1
                  · exact (he1 h5).2
                exact hdA (H.pair.symm.first H.hph hbB hb0 hb2 (mem_lev.1 hdB).1
                  ⟨h1.trans hdw.symm, h6⟩)
            · rw [← c2eq l _ hld]; exact hb l hl
          · obtain ⟨hbB, h1, h2⟩ := mem_child.1 hb
            refine mem_sel.2 ⟨hbB, fun l hl => ?_⟩
            rcases (hmax l hl).lt_or_eq with h3 | rfl
            · rw [c1lt l _ h3]; exact follow b h1 l hl h3
            · rw [h1, h2, hc1, upd_self]
      · obtain ⟨hbB, hb⟩ := mem_sel.1 hb
        obtain ⟨-, h1, h2⟩ := mem_child.1 hb'
        have h3 : pre p d b.1.val = pre p d w := by rw [← h1, pre_pre hdr]
        have h4 : dig p d b.1.val = e := by rw [hb d hdB, h3, hc2, upd_self]
        rcases hdr.lt_or_eq with h5 | h5
        · exact he2 h5 (by rw [← h4, ← dig_pre h5, h1])
        · rw [h5, h2] at h4
          rcases hkij with h7 | h7
          · exact (he1 h5).1 (h4.symm.trans h7)
          · exact (he1 h5).2 (h4.symm.trans h7)
    rw [Pi.sub_apply, key]; ring
  · refine ⟨1, Or.inr rfl, fun k hkij => ?_⟩
    have hm : ∀ l ∈ dual A, 0 ≤ l → l ∈ lev B := by
      have h1 := H.cut 0
      simp only [Nat.zero_le, filter_true] at h1
      have h2 : lev B ⊆ dual A := by
        intro l hl
        by_contra h3
        exact hne ⟨l, mem_filter.2 ⟨hl, h3⟩⟩
      have h3 := eq_of_subset_of_card_le h2 (by omega)
      intro l hl _; rwa [h3]
    set c1 := upd c r w k with hc1
    have hc1' : ∀ l β, c1 l β < p := upd_lt hc _ _ (hk k hkij)
    have c1lt : ∀ l β, l < r → c1 l β = c l β := fun l β h1 =>
      upd_of_ne c k (fun h => absurd h h1.ne)
    refine ⟨cnt (sel B (lev B) c1) - 1, fun x hx => H.dv_full_one hv hsh hc1' hx, ?_⟩
    intro b0 hb0 hpre hdig
    rw [Pi.sub_apply, Pi.one_apply]
    congr 1
    have h0 := cnt_split (X := sel B (lev B) c1) (X' := child B r w k) (X'' := ∅) (y := b0.2)
      (fun b hb2 => ?_) (fun _ _ _ => notMem_empty _)
    · rw [h0]; simp [cnt]
    · simp only [notMem_empty, or_false]
      constructor
      · intro hb
        obtain ⟨hbB, hb⟩ := mem_sel.1 hb
        have hT : pre p r b.1.val = w := by
          rw [← hpre]
          refine H.reach hmax (m := 0) hm (c := c) hbB hb0 hb2 (by rw [pre_zero, pre_zero]) ?_
            fun l hl _ hlr => follow b0 hpre l hl hlr
          intro l hl _ hlr
          rw [hb l hl, c1lt l _ hlr]
        refine mem_child.2 ⟨hbB, hT, ?_⟩
        rw [hb r hr, hT, hc1, upd_self]
      · intro hb
        obtain ⟨hbB, h1, h2⟩ := mem_child.1 hb
        refine mem_sel.2 ⟨hbB, fun l hl => ?_⟩
        rcases (hmax l hl).lt_or_eq with h3 | rfl
        · rw [c1lt l _ h3]; exact follow b h1 l hl h3
        · rw [h1, h2, hc1, upd_self]

/-- The difference of two children of a reached prefix has coefficients divisible by `p` also
at the frequencies with two usable positions. -/
lemma Setup.dv_child_SS (H : Setup A B v s) (hv : (lev B).card = v) (hsh : (p : ℤ) ∣ s - h)
    (hp3 : 3 ≤ p) (hr : r ∈ lev B) (hmax : ∀ l ∈ lev B, l ≤ r)
    (hE : ∀ x y, Us B (some r) x → W B y → ¬ SS B r (x + y)) {c : ℕ → ℕ → ℕ}
    (hc : ∀ l β, c l β < p) {w : ℕ} (hw : ∀ l ∈ lev B, l < r → dig p l w = c l (pre p l w))
    {i j : ℕ} (hi : i < p) (hj : j < p) {z : ZMod h} (hz : SS B r z) :
    Dv p (ft (cnt (child B r w i) - cnt (child B r w j)) z) := by
  by_cases hij : i = j
  · subst hij; rw [sub_self]; simpa [ft] using Dv.zero
  obtain ⟨σ, hσ, hφ⟩ := H.multiplier hv hsh hp3 hr hmax hc hw hi hj
  obtain ⟨φ, hφ1, hφ2⟩ := hφ i (Or.inl rfl)
  obtain ⟨ψ, hψ1, hψ2⟩ := hφ j (Or.inr rfl)
  set D := cnt (child B r w i) - cnt (child B r w j) with hD
  have conv : ∀ φ : ZMod h → ℤ, (∀ x, ¬ W B x → Dv p (ft φ x)) → Dv p (ft (D * φ) z) := by
    intro φ hφ
    refine dv_ft_mul H.hph D φ z fun x => ?_
    by_cases h1 : Us B (some r) x
    · refine Or.inr (hφ _ fun h2 => ?_)
      have := hE x (z - x) h1 h2
      rw [add_sub_cancel] at this
      exact this hz
    · exact Or.inl (dv_child H.hph hr w hi hj h1)
  have inj : ∀ t, ∀ b ∈ child B r w t, ∀ b' ∈ child B r w t, b.2 = b'.2 → b = b' := by
    intro t b hb b' hb' h2
    obtain ⟨a1, a2, a3⟩ := mem_child.1 hb
    obtain ⟨b1, b2, b3⟩ := mem_child.1 hb'
    exact H.child_inj hv hmax a1 b1 h2 (a2.trans b2.symm) (a3.trans b3.symm)
  have cnt01 : ∀ t y, cnt (child B r w t) y = 0 ∨
      (cnt (child B r w t) y = 1 ∧ ∃ b ∈ child B r w t, b.2 = y) := by
    intro t y
    by_cases h1 : ∃ b ∈ child B r w t, b.2 = y
    · obtain ⟨b, hb, h2⟩ := h1
      exact Or.inr ⟨cnt_eq_one (fun b hb b' hb' h3 h4 => inj t b hb b' hb' (h3.trans h4.symm))
        hb h2, b, hb, h2⟩
    · push Not at h1
      exact Or.inl (cnt_eq_zero h1)
  have hmain : D * φ + D * ψ = if σ = 0 then D else -D := by
    funext y
    have hval : D y ≠ 0 → φ y = cnt (child B r w i) y - σ ∧ ψ y = cnt (child B r w j) y - σ := by
      intro h1
      have : ∃ b0 ∈ B, b0.2 = y ∧ pre p r b0.1.val = w ∧
          (dig p r b0.1.val = i ∨ dig p r b0.1.val = j) := by
        rcases cnt01 i y with h2 | ⟨-, b, hb, h2⟩
        · rcases cnt01 j y with h3 | ⟨-, b, hb, h3⟩
          · exact absurd (by rw [hD, Pi.sub_apply, h2, h3, sub_zero]) h1
          · obtain ⟨a1, a2, a3⟩ := mem_child.1 hb
            exact ⟨b, a1, h3, a2, Or.inr a3⟩
        · obtain ⟨a1, a2, a3⟩ := mem_child.1 hb
          exact ⟨b, a1, h2, a2, Or.inl a3⟩
      obtain ⟨b0, a1, rfl, a2, a3⟩ := this
      exact ⟨hφ2 b0 a1 a2 a3, hψ2 b0 a1 a2 a3⟩
    by_cases h1 : D y = 0
    · have : (if σ = 0 then D else -D) y = 0 := by split_ifs <;> simp [h1]
      simp [h1, this]
    · obtain ⟨h2, h3⟩ := hval h1
      rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, h2, h3]
      have h4 : D y = cnt (child B r w i) y - cnt (child B r w j) y := rfl
      rcases hσ with h5 | h5
      · rw [ite_eq_left h5, h5, h4]
        rcases cnt01 i y with h6 | ⟨h6, -⟩ <;> rcases cnt01 j y with h7 | ⟨h7, -⟩ <;>
          rw [h6, h7] <;> norm_num
      · rw [ite_eq_right (by omega), Pi.neg_apply, h5, h4]
        rcases cnt01 i y with h6 | ⟨h6, -⟩ <;> rcases cnt01 j y with h7 | ⟨h7, -⟩ <;>
          rw [h6, h7] <;> norm_num
  have hsum : Dv p (ft (D * φ + D * ψ) z) := by
    rw [ft_add]; exact (conv φ hφ1).add (conv ψ hψ1)
  rw [hmain] at hsum
  split_ifs at hsum with h1
  · exact hsum
  · rw [ft_neg] at hsum
    simpa using hsum.neg

/-- Without a large packing all label counts of a selection leaving the last position free are
divisible by `p`. -/
lemma Setup.cnt_dvd (H : Setup A B v s) (hv : (lev B).card = v) (hsh : (p : ℤ) ∣ s - h)
    (hr : r ∈ lev B) (hmax : ∀ l ∈ lev B, l ≤ r)
    (hE : (∀ x, ¬ SS B r x) ∨
      (3 ≤ p ∧ ∀ x y, Us B (some r) x → W B y → ¬ SS B r (x + y))) {c : ℕ → ℕ → ℕ}
    (hc : ∀ l β, c l β < p) (y : ZMod h) : (p : ℤ) ∣ cnt (sel B ((lev B).erase r) c) y := by
  classical
  refine dvd_of_ft H.hph _ (fun z => ?_) y
  by_cases hz : SS B r z
  swap
  · exact dv_partial H.hph hc hr hmax hz
  rcases hE with hE | ⟨hp3, hE⟩
  · exact absurd hz (hE z)
  rw [ft_cnt, sum_prefix _ r]
  refine Dv.sum _ _ fun w _ => ?_
  by_cases hw : ∀ l ∈ lev B, l < r → dig p l w = c l (pre p l w)
  · have h1 : ∀ t, (sel B ((lev B).erase r) c).filter
        (fun b => pre p r b.1.val = w ∧ dig p r b.1.val = t) = child B r w t := by
      intro t
      ext b
      rw [mem_filter, mem_sel, mem_child]
      constructor
      · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b, c'⟩
        refine ⟨⟨a, fun l hl => ?_⟩, b, c'⟩
        have hlr := lt_of_le_of_ne (hmax l (mem_of_mem_erase hl)) (ne_of_mem_erase hl)
        rw [← dig_pre hlr, ← pre_pre hlr.le, b, hw l (mem_of_mem_erase hl) hlr]
    simp only [h1]
    have h2 : ∑ t ∈ range p, ∑ b ∈ child B r w t, E (0, z) b =
        ∑ t ∈ range p, ft (cnt (child B r w t) - cnt (child B r w 0)) z +
          p * ∑ b ∈ child B r w 0, E (0, z) b := by
      simp only [ft_sub, ft_cnt, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      ring
    rw [h2]
    refine Dv.add (Dv.sum _ _ fun t ht => ?_) ⟨_, isIntegral_sum_E _ _, rfl⟩
    exact H.dv_child_SS hv hsh hp3 hr hmax hE hc hw (mem_range.1 ht) hp.out.pos hz
  · have h1 : ∀ t, (sel B ((lev B).erase r) c).filter
        (fun b => pre p r b.1.val = w ∧ dig p r b.1.val = t) = ∅ := by
      intro t
      refine filter_eq_empty_iff.2 fun b hb h2 => hw fun l hl hlr => ?_
      rw [← h2.1, dig_pre hlr, pre_pre hlr.le]
      exact (mem_sel.1 hb).2 l (mem_erase.2 ⟨hlr.ne, hl⟩)
    simp only [h1, sum_empty, sum_const_zero]
    exact Dv.zero

end FugledeCyclicDensity
