import Conjectures.FugledeCyclicDensity.Branch

/-!
# The two small primes

The assertions of section 4 of the written proof at `p = 2` and `p = 3`, in the form of a set
of frequencies of the complementary size on whose nonzero differences the character sum of the
spectrum does not vanish.
-/

set_option linter.unusedSectionVars false

namespace FugledeCyclicDensity

open Finset

variable {p n h : ℕ} [hp : Fact p.Prime] [NeZero h] {A B : Finset (G p n h)} {v s r : ℕ}

lemma pk_two (hph : p.Coprime h) {x : ZMod h} (hx : W B x) : Pk B 2 := by
  obtain ⟨hx0, u, hu⟩ := hx
  have hu' : Us B u (0 - x) := by
    have := hu.unit hph (-1); simpa using this
  refine ⟨![0, x], ![fun _ => 0, fun l => if u = some l then 1 else 0], ?_, ?_⟩
  · intro i l
    have := hp.out.one_lt
    fin_cases i <;> simp <;> [omega; (split_ifs <;> omega)]
  · intro i j hij
    have h1 : i = 0 := by omega
    have h2 : j = 1 := by omega
    subst h1 h2
    refine ⟨fun h => hx0 h.symm, ?_⟩
    cases u with
    | none => exact Or.inr ⟨hu', fun l' _ => by simp⟩
    | some l => exact Or.inl ⟨l, hu', by simp, fun l' _ h1 => by simp [h1.ne]⟩

lemma pk_three {a b c : ZMod h} {wa wb wc : ℕ → ℕ} (ha : ∀ l, wa l < p) (hb : ∀ l, wb l < p)
    (hc : ∀ l, wc l < p) (h1 : a ≠ b ∧ Sep B (a - b) wa wb) (h2 : a ≠ c ∧ Sep B (a - c) wa wc)
    (h3 : b ≠ c ∧ Sep B (b - c) wb wc) : Pk B 3 := by
  refine ⟨![a, b, c], ![wa, wb, wc], ?_, ?_⟩
  · intro i l; fin_cases i <;> [exact ha l; exact hb l; exact hc l]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact h1 | exact h2 | exact h3 | exact absurd hij (by decide)

lemma pk_four {a b c d : ZMod h} {wa wb wc wd : ℕ → ℕ} (ha : ∀ l, wa l < p) (hb : ∀ l, wb l < p)
    (hc : ∀ l, wc l < p) (hd : ∀ l, wd l < p)
    (h1 : a ≠ b ∧ Sep B (a - b) wa wb) (h2 : a ≠ c ∧ Sep B (a - c) wa wc)
    (h3 : a ≠ d ∧ Sep B (a - d) wa wd) (h4 : b ≠ c ∧ Sep B (b - c) wb wc)
    (h5 : b ≠ d ∧ Sep B (b - d) wb wd) (h6 : c ≠ d ∧ Sep B (c - d) wc wd) : Pk B 4 := by
  refine ⟨![a, b, c, d], ![wa, wb, wc, wd], ?_, ?_⟩
  · intro i l; fin_cases i <;> [exact ha l; exact hb l; exact hc l; exact hd l]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 |
        exact absurd hij (by decide)

/-- The word with digit `i` at `r` and digit `j` at the position `u`, if it is finite. -/
def wd (r : ℕ) (u : Option ℕ) (i j : ℕ) : ℕ → ℕ :=
  fun l => if l = r then i else if u = some l then j else 0

lemma wd_lt (r : ℕ) (u : Option ℕ) {i j : ℕ} (hi : i < p) (hj : j < p) (l : ℕ) :
    wd r u i j l < p := by
  rw [wd]; split_ifs <;> first | assumption | exact hp.out.pos

lemma sep_top (hmax : ∀ l ∈ lev B, l ≤ r) {y : ZMod h} (hy : Us B (some r) y) (u : Option ℕ)
    {i j i' j' : ℕ} (hij : i ≠ i') : Sep B y (wd r u i j) (wd r u i' j') :=
  Or.inl ⟨r, hy, by simpa [wd] using hij, fun l hl h1 => absurd (hmax l hl) (not_le.2 h1)⟩

lemma sep_low {u : Option ℕ} (hur : u ≠ some r) {y : ZMod h} (hy : Us B u y) (i : ℕ) {j j' : ℕ}
    (hj : j ≠ j') : Sep B y (wd r u i j) (wd r u i j') := by
  cases u with
  | none => exact Or.inr ⟨hy, fun l _ => by simp [wd]⟩
  | some l =>
    have hlr : l ≠ r := fun h => hur (by rw [h])
    refine Or.inl ⟨l, hy, by simpa [wd, hlr] using hj, fun l' _ h1 => ?_⟩
    simp [wd, h1.ne]

lemma sep_none {y : ZMod h} (hy : Us B none y) (w : ℕ → ℕ) : Sep B y w w :=
  Or.inr ⟨hy, fun _ _ => rfl⟩

lemma ne_of_rel {x a b : ZMod h} (hx : x ≠ 0) (H : Rel x (a - b)) : a ≠ b := by
  obtain ⟨u, hu⟩ := H
  rintro rfl
  rw [sub_self, eq_comm, Units.mul_right_eq_zero] at hu
  exact hx hu

lemma us_of_rel (hph : p.Coprime h) {u : Option ℕ} {x y : ZMod h} (H : Rel x y)
    (hx : Us B u x) : Us B u y := by
  obtain ⟨w, rfl⟩ := H; exact hx.unit hph w

/-- At the prime two, infinity is not usable without a packing of three labels. -/
lemma pk_three_none (hph : (2 : ℕ).Coprime h) (hp2 : p = 2) {x : ZMod h} (hx0 : x ≠ 0)
    (hx : Us B none x) : Pk B 3 := by
  have h2 : IsUnit (2 : ZMod h) := by
    have := (ZMod.isUnit_iff_coprime 2 h).2 hph
    exact_mod_cast this
  have r1 : Rel x (0 - x) := .of_unit isUnit_one.neg (by ring)
  have r2 : Rel x (0 - 2 * x) := .of_unit h2.neg (by ring)
  have r3 : Rel x (x - 2 * x) := .of_unit isUnit_one.neg (by ring)
  have hph' : p.Coprime h := hp2 ▸ hph
  have h0 : ∀ _ : ℕ, 0 < p := fun _ => hp.out.pos
  exact pk_three h0 h0 h0 ⟨ne_of_rel hx0 r1, sep_none (us_of_rel hph' r1 hx) _⟩
    ⟨ne_of_rel hx0 r2, sep_none (us_of_rel hph' r2 hx) _⟩
    ⟨ne_of_rel hx0 r3, sep_none (us_of_rel hph' r3 hx) _⟩

/-- At the prime two, two usable positions give a packing of three labels. -/
lemma pk_three_SS (hph : (2 : ℕ).Coprime h) (hp2 : p = 2) (hmax : ∀ l ∈ lev B, l ≤ r)
    {x : ZMod h} (hx : SS B r x) : Pk B 3 := by
  obtain ⟨hr, u, hu, hx⟩ := hx
  have hx0 : x ≠ 0 := by
    rintro rfl; exact (mem_lev.1 hr.1).2 hr.2.1
  have h2 : IsUnit (2 : ZMod h) := by
    have := (ZMod.isUnit_iff_coprime 2 h).2 hph
    exact_mod_cast this
  have r1 : Rel x (0 - x) := .of_unit isUnit_one.neg (by ring)
  have r2 : Rel x (0 - 2 * x) := .of_unit h2.neg (by ring)
  have r3 : Rel x (x - 2 * x) := .of_unit isUnit_one.neg (by ring)
  have hph' : p.Coprime h := hp2 ▸ hph
  have h0 := hp.out.pos
  have h1 := hp.out.one_lt
  exact pk_three (wd_lt r u h0 h0) (wd_lt r u h0 h1) (wd_lt r u h1 h0)
    ⟨ne_of_rel hx0 r1, sep_low hu (us_of_rel hph' r1 hx) 0 zero_ne_one⟩
    ⟨ne_of_rel hx0 r2, sep_top hmax (us_of_rel hph' r2 hr) u zero_ne_one⟩
    ⟨ne_of_rel hx0 r3, sep_top hmax (us_of_rel hph' r3 hr) u zero_ne_one⟩

/-- A triangle whose three differences admit infinity gives a packing of four labels. -/
lemma pk_four_none (hph : p.Coprime h) (h3 : ¬ 3 ∣ h) {x y z : ZMod h} (h0 : x + y + z = 0)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0) (hx : Us B none x) (hy : Us B none y)
    (hz : Us B none z) : Pk B 4 := by
  obtain ⟨a, b, c, d, r1, r2, r3, r4, r5, r6⟩ := real4_zmod h (NeZero.ne h) h3 x y z h0
  have hw : ∀ _ : ℕ, 0 < p := fun _ => hp.out.pos
  exact pk_four hw hw hw hw ⟨ne_of_rel hx0 r1, sep_none (us_of_rel hph r1 hx) _⟩
    ⟨ne_of_rel hy0 r3, sep_none (us_of_rel hph r3 hy) _⟩
    ⟨ne_of_rel hz0 r5, sep_none (us_of_rel hph r5 hz) _⟩
    ⟨ne_of_rel hz0 r6, sep_none (us_of_rel hph r6 hz) _⟩
    ⟨ne_of_rel hy0 r4, sep_none (us_of_rel hph r4 hy) _⟩
    ⟨ne_of_rel hx0 r2, sep_none (us_of_rel hph r2 hx) _⟩

/-- A triangle with two differences admitting `r` and the third admitting another position
gives a packing of four labels. -/
lemma pk_four_top (hph : p.Coprime h) (h3 : ¬ 3 ∣ h) (hmax : ∀ l ∈ lev B, l ≤ r)
    {x y z : ZMod h} (h0 : x + y + z = 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    {u : Option ℕ} (hu : u ≠ some r) (hx : Us B u x) (hy : Us B (some r) y)
    (hz : Us B (some r) z) : Pk B 4 := by
  obtain ⟨a, b, c, d, r1, r2, r3, r4, r5, r6⟩ := real4_zmod h (NeZero.ne h) h3 x y z h0
  have h0 := hp.out.pos
  have h1 := hp.out.one_lt
  exact pk_four (wd_lt r u h0 h0) (wd_lt r u h0 h1) (wd_lt r u h1 h0) (wd_lt r u h1 h1)
    ⟨ne_of_rel hx0 r1, sep_low hu (us_of_rel hph r1 hx) 0 zero_ne_one⟩
    ⟨ne_of_rel hy0 r3, sep_top hmax (us_of_rel hph r3 hy) u zero_ne_one⟩
    ⟨ne_of_rel hz0 r5, sep_top hmax (us_of_rel hph r5 hz) u zero_ne_one⟩
    ⟨ne_of_rel hz0 r6, sep_top hmax (us_of_rel hph r6 hz) u zero_ne_one⟩
    ⟨ne_of_rel hy0 r4, sep_top hmax (us_of_rel hph r4 hy) u zero_ne_one⟩
    ⟨ne_of_rel hx0 r2, sep_low hu (us_of_rel hph r2 hx) 1 zero_ne_one⟩

/-- Statement (5) of the written proof: without a packing of four labels no sum of a frequency
admitting `r` and one in `W` admits two positions. -/
lemma no_sum (hph : p.Coprime h) (h3 : ¬ 3 ∣ h) (hmax : ∀ l ∈ lev B, l ≤ r) (hPk : ¬ Pk B 4)
    (x y : ZMod h) (hx : Us B (some r) x) (hy : W B y) : ¬ SS B r (x + y) := by
  rintro ⟨hxy, u, hu, hxyu⟩
  have hx0 : x ≠ 0 := by rintro rfl; exact (mem_lev.1 hx.1).2 hx.2.1
  have hxy0 : -(x + y) ≠ 0 := by
    intro h0; rw [neg_eq_zero] at h0
    exact (mem_lev.1 hx.1).2 (h0 ▸ hxy.2.1)
  have neg : ∀ u, Us B u (x + y) → Us B u (-(x + y)) := fun u h1 => by
    have := h1.unit hph (-1)
    simpa only [Units.val_neg, Units.val_one, neg_one_mul] using this
  obtain ⟨hy0, u', hy⟩ := hy
  by_cases h1 : u' = some r
  · exact hPk (pk_four_top hph h3 hmax (x := -(x + y)) (y := x) (z := y) (by ring) hxy0 hx0 hy0 hu
      (neg u hxyu) hx (h1 ▸ hy))
  · exact hPk (pk_four_top hph h3 hmax (x := y) (y := x) (z := -(x + y)) (by ring) hy0 hx0 hxy0 h1
      hy hx (neg _ hxy))

/-- If `p` does not divide the size `s` and no two elements of `W` have their sum in `W`, then
the size is the number of labels. -/
lemma Setup.base (H : Setup A B 0 s) (hsh : (p : ℤ) ∣ s - h)
    (hW : ∀ x y, W B x → W B y → ¬ W B (x + y)) : h = s := by
  have hlev : lev B = ∅ := card_eq_zero.1 (Nat.le_zero.1 (card_lev_le H.hph H.card H.hs))
  have hdual : dual A = ∅ := by
    rw [← card_eq_zero, card_dual]
    exact Nat.le_zero.1 (card_lev_le H.hph (H.pair.1.trans H.card) H.hs)
  have inj : ∀ b ∈ B, ∀ b' ∈ B, b.2 = b'.2 → b = b' := by
    intro b hb b' hb' h2
    by_contra hne
    obtain ⟨l, hl, -⟩ := H.first hb hb' h2 hne
    simp [hdual] at hl
  have cnt01 : ∀ y, cnt B y = 0 ∨ cnt B y = 1 := by
    intro y
    by_cases h1 : ∃ b ∈ B, b.2 = y
    · obtain ⟨b, hb, h2⟩ := h1
      exact Or.inr (cnt_eq_one (fun b hb b' hb' h3 h4 => inj b hb b' hb' (h3.trans h4.symm)) hb h2)
    · push Not at h1; exact Or.inl (cnt_eq_zero h1)
  have hv : (lev B).card = 0 := by rw [hlev, card_empty]
  have h1 : ∀ x, ¬ W B x → Dv p (ft (cnt B - 1) x) := by
    intro x hx
    have := H.dv_full_one hv hsh (c := fun _ _ => 0) (fun _ _ => hp.out.pos) hx
    rwa [hlev, sel_empty] at this
  have hsq : (cnt B - 1) * (cnt B - 1) = -(cnt B - 1) := by
    funext y
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, Pi.one_apply]
    rcases cnt01 y with h2 | h2 <;> rw [h2] <;> norm_num
  have h2 : ∀ x, Dv p (ft (cnt B - 1) x) := by
    intro x
    by_cases hx : W B x
    · have h3 : Dv p (ft ((cnt B - 1) * (cnt B - 1)) x) := by
        refine dv_ft_mul H.hph _ _ x fun y => ?_
        by_cases hy : W B y
        · refine Or.inr (h1 _ fun h4 => hW y (x - y) hy h4 ?_)
          rwa [add_sub_cancel]
        · exact Or.inl (h1 y hy)
      rw [hsq, ft_neg] at h3
      simpa using h3.neg
    · exact h1 x hx
  have h3 : ∀ y, cnt B y = 1 := by
    intro y
    have h4 := dvd_of_ft H.hph _ h2 y
    rcases cnt01 y with h5 | h5
    · rw [Pi.sub_apply, Pi.one_apply, h5, zero_sub, dvd_neg] at h4
      have h6 := Int.le_of_dvd one_pos h4
      have := hp.out.one_lt
      omega
    · exact h5
  have h4 : ((B.card : ℕ) : ℤ) = ∑ y, cnt B y := by
    rw [card_eq_sum_card_fiberwise (f := fun b : G p n h => b.2) (t := univ)
      (fun _ _ => mem_coe.2 (mem_univ _))]
    push_cast; rfl
  have h5 := H.card
  simp only [h3, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h4
  rw [pow_zero, one_mul] at h5
  have : B.card = h := by exact_mod_cast h4
  omega

/-- The assertions of section 4 of the written proof: at the primes two and three the ratio of
the prime-to-`p` parts of the order and the size is `1` or `p + 1`, and there is a set of the
complementary size on whose nonzero differences the character sum of `B` does not vanish. -/
theorem small_prime (hph : p.Coprime h) (hs : ¬ p ∣ s) (hsh : (p : ℤ) ∣ s - h)
    (hq : h ≤ (p + 1) * s) (hp23 : p = 2 ∨ p = 3) (v : ℕ) : ∀ B : Finset (G p n h),
    B.card = p ^ v * s → (∃ A, Pair A B) →
    (∃ T, NZ B T ∧ p ^ n * h ≤ T.card * B.card) ∧ (h = s ∨ h = (p + 1) * s) := by
  classical
  have hp1 := hp.out.one_lt
  have hs0 : 0 < s := Nat.pos_of_ne_zero (fun h => hs (h ▸ dvd_zero _))
  induction v with
  | zero =>
    rintro B hB ⟨A, hAB⟩
    have H : Setup A B 0 s := ⟨hph, hAB, hB, hs⟩
    have hlev : (lev B).card = 0 := Nat.le_zero.1 (card_lev_le hph hB hs)
    by_cases hPk : Pk B (p + 1)
    · obtain ⟨T, h1, h2⟩ := hPk.exists_set hph
      have h3 := hPk.bound hph hAB hB hs
      rw [Nat.zero_sub, pow_zero, mul_one] at h3
      have h4 : h = (p + 1) * s := le_antisymm hq h3
      refine ⟨⟨T, h1, ?_⟩, Or.inr h4⟩
      rw [hlev, pow_zero, mul_one] at h2
      rw [h2, hB, h4]; exact le_of_eq (by ring)
    · have hnone : ∀ x, W B x → Us B none x := by
        rintro x ⟨-, u, hu⟩
        cases u with
        | none => exact hu
        | some l => exact absurd hu.1 (by rw [card_eq_zero.1 hlev]; exact notMem_empty _)
      have h1 : h = s := by
        refine H.base hsh fun x y hx hy hxy => hPk ?_
        rcases hp23 with h2 | h2
        · have := pk_three_none (B := B) (h2 ▸ hph) h2 hx.1 (hnone x hx)
          rwa [show p + 1 = 3 by omega]
        · have h3 : ¬ 3 ∣ h := by
            rw [← h2]; exact hp.out.coprime_iff_not_dvd.1 hph
          have := pk_four_none (B := B) hph h3 (x := x) (y := y) (z := -(x + y)) (by ring)
            hx.1 hy.1 (neg_ne_zero.2 hxy.1) (hnone x hx) (hnone y hy)
            (by simpa only [Units.val_neg, Units.val_one, neg_one_mul] using
              (hnone _ hxy).unit hph (-1))
          rwa [show p + 1 = 4 by omega]
      obtain ⟨T, h2, h3⟩ := (pk_one B).exists_set hph
      refine ⟨⟨T, h2, ?_⟩, Or.inl h1⟩
      rw [hlev, pow_zero, mul_one, one_mul] at h3
      rw [h3, hB, h1, pow_zero, one_mul]
  | succ v ih =>
    rintro B hB ⟨A, hAB⟩
    have H : Setup A B (v + 1) s := ⟨hph, hAB, hB, hs⟩
    have hBne : B.Nonempty := by
      rw [← card_pos, hB]; exact Nat.mul_pos (pow_pos hp.out.pos _) hs0
    have hle := card_lev_le hph hB hs
    by_cases hPk : Pk B (p + 1)
    · obtain ⟨T, h1, h2⟩ := hPk.exists_set hph
      have h3 := hPk.bound hph hAB hB hs
      have h4 : p ^ (v + 1 - (lev B).card) ≤ 1 := by
        have h5 := h3.trans hq
        rw [mul_right_comm] at h5
        exact Nat.le_of_mul_le_mul_left (by rwa [mul_one])
          (Nat.mul_pos (Nat.succ_pos p) hs0)
      have h5 : p ^ (v + 1 - (lev B).card) = 1 := le_antisymm h4 (pow_pos hp.out.pos _)
      have h6 : (lev B).card = v + 1 := by
        rcases Nat.pow_eq_one.1 h5 with h7 | h7 <;> omega
      rw [h5, mul_one] at h3
      have h7 : h = (p + 1) * s := le_antisymm hq h3
      refine ⟨⟨T, h1, ?_⟩, Or.inr h7⟩
      rw [hB, ← h6, ← mul_assoc, h2, h7]; exact le_of_eq (by ring)
    · -- the number of splitting positions equals the valuation
      have hlev : (lev B).card = v + 1 := by
        by_contra hne
        have h1 := (pk_one B).bound hph hAB hB hs
        have hlt : 1 ≤ v + 1 - (lev B).card := by omega
        have hWe : ∀ x, ¬ W B x := by
          intro x hx
          have h2 := (pk_two hph hx).bound hph hAB hB hs
          have h3 : p ^ 1 ≤ p ^ (v + 1 - (lev B).card) := Nat.pow_le_pow_right hp.out.pos hlt
          have h4 : 2 * p * s ≤ (p + 1) * s :=
            (Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 (by simpa using h3))).trans (h2.trans hq)
          have := Nat.le_of_mul_le_mul_right h4 hs0
          omega
        have ha : v + 1 - (lev B).card = 1 := by
          by_contra h2
          have h3 : p ^ 2 ≤ p ^ (v + 1 - (lev B).card) :=
            Nat.pow_le_pow_right hp.out.pos (by omega)
          have h4 : p ^ 2 * s ≤ (p + 1) * s := by
            refine (Nat.mul_le_mul_right s h3).trans ?_
            rw [one_mul] at h1; exact h1.trans hq
          have h5 := Nat.le_of_mul_le_mul_right h4 hs0
          nlinarith
        have hdvd : ∀ c : ℕ → ℕ → ℕ, (∀ l β, c l β < p) → ∀ y,
            (p : ℤ) ∣ cnt (sel B (lev B) c) y := by
          intro c hc y
          refine dvd_of_ft hph _ (fun x => ?_) y
          by_cases hx : x = 0
          · subst hx
            rw [ft_cnt_zero]
            refine Dv.int ?_
            have h2 := card_sel_mul hph hc (B := B) Subset.rfl
            have h3 : p ^ (lev B).card * (sel B (lev B) c).card = p ^ (lev B).card * (p * s) := by
              rw [h2, hB, ← mul_assoc, ← pow_succ]
              congr 2; omega
            rw [Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) h3]
            exact ⟨s, by push_cast; rfl⟩
          · exact dv_full hph hc fun u hu => hWe x ⟨hx, u, hu⟩
        obtain ⟨q, h2, h3, -⟩ := H.branch Subset.rfl
          (fun d => by have := H.cut d; omega) hdvd hBne
        exact h3 h2
      have hne : (lev B).Nonempty := card_pos.1 (by omega)
      obtain ⟨r, hr, hmax⟩ : ∃ r ∈ lev B, ∀ l ∈ lev B, l ≤ r :=
        ⟨_, max'_mem _ hne, fun l hl => le_max' _ l hl⟩
      have hE : (∀ x, ¬ SS B r x) ∨
          (3 ≤ p ∧ ∀ x y, Us B (some r) x → W B y → ¬ SS B r (x + y)) := by
        rcases hp23 with h2 | h2
        · left
          intro x hx
          have := pk_three_SS (B := B) (h2 ▸ hph) h2 hmax hx
          exact hPk (by rwa [show p + 1 = 3 by omega])
        · right
          have h3 : ¬ 3 ∣ h := by rw [← h2]; exact hp.out.coprime_iff_not_dvd.1 hph
          exact ⟨h2.ge, no_sum hph h3 hmax (by rwa [show p + 1 = 4 by omega] at hPk)⟩
      obtain ⟨q, hqB, hqP, hqA, rep⟩ := H.branch (erase_subset r (lev B)) (fun d => by
          have h1 := H.cut d
          have h2 : (lev B).filter (d ≤ ·) ⊆ insert r (((lev B).erase r).filter (d ≤ ·)) := by
            intro l hl
            obtain ⟨h3, h4⟩ := mem_filter.1 hl
            by_cases h5 : l = r
            · exact mem_insert.2 (Or.inl h5)
            · exact mem_insert.2 (Or.inr (mem_filter.2 ⟨mem_erase.2 ⟨h5, h3⟩, h4⟩))
          have h3 := (card_le_card h2).trans (card_insert_le _ _)
          omega)
        (fun c hc y => H.cnt_dvd hlev hsh hr hmax hE hc y) hBne
      have hqr : q = r := by
        by_contra h1; exact hqP (mem_erase.2 ⟨h1, hqB⟩)
      subst hqr
      have hqn := (mem_lev.1 hqB).1
      have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      have h0 : ∀ β : ℕ, (fun _ => 0 : ℕ → ℕ) β < p := fun _ => hp.out.pos
      have hdel := fun {z z' : ZMod (p ^ n)} => H.hat_del hlev hqB hmax rep h0 (z := z) (z' := z')
      have hpair := hAB.del hph hqB hqA h0 h0 fun a ha a' ha' h1 hne => by
        have h2 := hdel h1 (a.2 - a'.2)
        have h3 : hat B (a.1 - a'.1, a.2 - a'.2) = 0 := hAB.2 a ha a' ha' hne
        rw [h3] at h2
        exact (mul_eq_zero.1 h2).resolve_left hpc
      have hcard := card_del hph hqB h0
      have hB' : (del B q fun _ => 0).card = p ^ v * s := by
        apply Nat.eq_of_mul_eq_mul_left hp.out.pos
        rw [hcard, hB, pow_succ]; ring
      obtain ⟨⟨T, hT, hTc⟩, hratio⟩ := ih _ hB' ⟨_, hpair⟩
      refine ⟨?_, hratio⟩
      -- keep the most frequent digit of the packing at the deleted position
      obtain ⟨t, -, ht⟩ : ∃ t ∈ range p, T.card ≤
          p * (T.filter fun a => dig p (n - 1 - q) a.1.val = t).card := by
        by_contra h1
        push Not at h1
        have h2 := card_eq_sum_card_fiberwise (s := T)
          (f := fun a : G p n h => dig p (n - 1 - q) a.1.val) (t := range p)
          (fun a _ => by simp [dig_lt])
        have h3 : ∑ t ∈ range p, p * (T.filter fun a => dig p (n - 1 - q) a.1.val = t).card <
            ∑ t ∈ range p, T.card :=
          sum_lt_sum_of_nonempty ⟨0, mem_range.2 hp.out.pos⟩ h1
        rw [← mul_sum, ← h2, sum_const, card_range, smul_eq_mul] at h3
        exact lt_irrefl _ h3
      refine ⟨T.filter fun a => dig p (n - 1 - q) a.1.val = t, ?_, ?_⟩
      · intro a ha a' ha' hne
        obtain ⟨ha, h1⟩ := mem_filter.1 ha
        obtain ⟨ha', h1'⟩ := mem_filter.1 ha'
        have h2 := hT a ha a' ha' hne
        change hat (del B q _) (a.1 - a'.1, a.2 - a'.2) ≠ 0 at h2
        change hat B (a.1 - a'.1, a.2 - a'.2) ≠ 0
        by_cases h3 : pre p (n - q) a.1.val = pre p (n - q) a'.1.val
        · rw [← hdel h3]; exact mul_ne_zero hpc h2
        · obtain ⟨i, hi, h4⟩ := exists_first h3
          have hi' : i ≠ n - 1 - q := by rintro rfl; exact h4.2 (h1.trans h1'.symm)
          rw [hat_sub_iff hph (by omega) h4] at h2 ⊢
          exact F_del hph (by omega) (by omega) _ h2
      · calc p ^ n * h ≤ T.card * (del B q fun _ => 0).card := hTc
          _ ≤ p * (T.filter fun a => dig p (n - 1 - q) a.1.val = t).card *
              (del B q fun _ => 0).card := Nat.mul_le_mul_right _ ht
          _ = _ := by rw [← hcard]; ring

end FugledeCyclicDensity
