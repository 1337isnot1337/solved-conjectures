import Conjectures.Erdos1194PerfectDifferences.FarFwd

/-!
# Erdős #1194: short cross differences of a later level

Fix levels `l < k` with `k + 200000 < H(l) + 3`.  We count the pairs of endpoints of distinct
level-`k` labels whose difference has absolute value below `p^{H(l)+3}` (`ShortP`).  For such a
pair all digit differences vanish at positions `≥ H(l) + 4` (`short_digits`); the free slots
and the test coordinates there give the saving.  `short_bound`: the sum over `ω` of
`|ShortP|` is at most `|Om| q^{2l + l/21000 - sl k}`.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial
open scoped Classical

namespace Erdos1194PerfectDifferences

/-- The first slot of position at least `H(l) + 4`, and the first such slot in the window. -/
def cR (l : ℕ) : ℕ := slotCnt (Hc l + 4)
def c0 (k l : ℕ) : ℕ := max (cR l) (lo k)

/-- Free slots of the window at or above `c0`. -/
noncomputable def FSR (k l : ℕ) : Finset ℕ :=
  (range (hi k)).filter (fun c => c0 k l ≤ c ∧ testOf k c = 3)

/-- Test coordinates of letter `L` at or above `c0`. -/
noncomputable def JR (k l L : ℕ) : Finset (Fin (tM (act k L))) :=
  univ.filter (fun o => c0 k l ≤ tA (act k L) + (o : ℕ))

/-- The part of the region of letter `L` above `c0` outside the coordinates. -/
noncomputable def Xl (k l L : ℕ) : ℕ :=
  tA (act k L) + tS (act k L) - max (c0 k l) (tA (act k L) + tM (act k L))

theorem card_filter_fin (m a : ℕ) :
    (univ.filter (fun o : Fin m => a ≤ (o : ℕ))).card = m - a := by
  have : (univ.filter (fun o : Fin m => a ≤ (o : ℕ))).map Fin.valEmbedding = Ico a m := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨o, h, rfl⟩; exact ⟨h, o.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← card_map, this, Nat.card_Ico]

theorem card_JR (k l L : ℕ) :
    (JR k l L).card = tA (act k L) + tM (act k L) - max (c0 k l) (tA (act k L)) := by
  have h := card_filter_fin (tM (act k L)) (c0 k l - tA (act k L))
  have e : JR k l L = univ.filter (fun o : Fin (tM (act k L)) =>
      c0 k l - tA (act k L) ≤ (o : ℕ)) := by
    ext o; simp only [JR, mem_filter, mem_univ, true_and]; omega
  rw [e, h]; omega

theorem card_JR_le (k l L : ℕ) : (JR k l L).card ≤ tM (act k L) := by
  rw [card_JR]; omega

/-- The slots of the window above `c0` are free slots, test coordinates or the rest of the
test regions. -/
theorem card_window_le {k : ℕ} (_hk : k0s ≤ k) (l : ℕ) :
    hi k - c0 k l ≤ (FSR k l).card + ∑ L ∈ range 3, ((JR k l L).card + Xl k l L) := by
  set W := Ico (c0 k l) (hi k)
  have hF : FSR k l = W.filter (fun c => testOf k c = 3) := by
    ext c; simp only [FSR, W, mem_filter, mem_range, mem_Ico]
    have : lo k ≤ c0 k l := le_max_right _ _
    constructor
    · rintro ⟨a, b, d⟩; exact ⟨⟨b, a⟩, d⟩
    · rintro ⟨⟨a, b⟩, d⟩; exact ⟨b, a, d⟩
  have hsub : W.filter (fun c => ¬ testOf k c = 3) ⊆ (range 3).biUnion
      (fun L => Ico (max (c0 k l) (tA (act k L))) (tA (act k L) + tS (act k L))) := by
    intro c hc
    simp only [W, mem_filter, mem_Ico] at hc
    have hle := testOf_le k c
    obtain ⟨L, hL, a, b⟩ := testOf_lt_iff.mp (show testOf k c < 3 by omega)
    exact mem_biUnion.mpr ⟨L, mem_range.mpr hL, mem_Ico.mpr ⟨max_le hc.1.1 a, b⟩⟩
  have h1 := card_le_card hsub
  have h2 := card_biUnion_le (s := range 3)
    (t := fun L => Ico (max (c0 k l) (tA (act k L))) (tA (act k L) + tS (act k L)))
  have h3 : ∀ L ∈ range 3, (Ico (max (c0 k l) (tA (act k L))) (tA (act k L) + tS (act k L))).card
      ≤ (JR k l L).card + Xl k l L := by
    intro L _
    rw [Nat.card_Ico, card_JR]; unfold Xl
    have : tM (act k L) ≤ tS (act k L) := by unfold tS; omega
    omega
  have h4 := card_filter_add_card_filter_not (s := W) (fun c => testOf k c = 3)
  rw [Nat.card_Ico] at h4
  rw [hF]
  have := sum_le_sum h3
  omega

/-- The rest of a region is short, and vanishes when all regions lie below `c0`. -/
theorem Xl_le {k : ℕ} (hk : k0s ≤ k) (l : ℕ) {L : ℕ} (hL : L < 3) :
    10000 * Xl k l L ≤ 16 * k ∧ (tA (act k 2) + tS (act k 2) ≤ c0 k l → Xl k l L = 0) := by
  have hS := tS_le (act k L)
  have hb := Bk_act_le hk (L := L)
  have hd := act_disjoint hk
  have hm : tR (act k L) ≤ tM (act k L) := by unfold tM; omega
  unfold Xl
  constructor
  · omega
  · intro h
    interval_cases L <;> omega

/-- The tag length of an active test. -/
theorem tH_act_le {k : ℕ} (hk : k0s ≤ k) {L : ℕ} : 100000000 * tH (act k L) ≤ 105 * k := by
  have h1 := tH_le (act k L)
  have h2 := act_range hk (L := L)
  have h3 : Bk (act k L + 3) ≤ Bk (blkOf k + 3) := Bk_mono (by omega)
  have h4 := Bk_three (blkOf k)
  have h5 := Bk_blkOf_le (B0_le_of_k0s hk)
  omega

/-- Exponent arithmetic for `short_bound`. -/
theorem e_short (k l Hv Sv X0 X1 X2 A2 S2 R2 B2 : ℕ) (hB : 10 ^ 12 ≤ l) (hlk : l < k)
    (hkl : k + 200000 < Hc l + 3) (hHv : 100000000 * Hv ≤ 315 * k)
    (hW : hi k - c0 k l ≤ Sv + (X0 + X1 + X2))
    (hX0 : 10000 * X0 ≤ 16 * k) (hX1 : 10000 * X1 ≤ 16 * k) (hX2 : 10000 * X2 ≤ 16 * k)
    (hZ : A2 + S2 ≤ c0 k l → X0 = 0 ∧ X1 = 0 ∧ X2 = 0)
    (hA2 : 100 * A2 ≤ 235 * B2) (hS2 : 10000 * S2 ≤ 10000 * R2 + 16 * B2)
    (hR2 : 100 * R2 ≤ 53 * B2) (hB2 : B2 ≤ k) :
    sl k + (Hv + (1 + (k + k / 1000000 + 2) + (kap k + Hv)) + 1) ≤
      Sv + (2 * l + l / 21000) := by
  unfold sl kap c0 cR hi lo slotCnt bnd Hc at *
  have a1 := Nat.div_mul_le_self (29999 * k) 10000
  have a2 := Nat.lt_div_mul_add (a := 29999 * k) (b := 10000) (by norm_num)
  have a3 := Nat.div_mul_le_self (29999 * l) 10000
  have a4 := Nat.lt_div_mul_add (a := 29999 * l) (b := 10000) (by norm_num)
  have a5 := Nat.div_mul_le_self k 1000000
  have a6 := Nat.div_mul_le_self k 10000000
  have a7 := Nat.lt_div_mul_add (a := l) (b := 21000) (by norm_num)
  have a8 := Nat.div_mul_le_self k 100
  have a9 := Nat.lt_div_mul_add (a := k) (b := 100) (by norm_num)
  generalize 29999 * k / 10000 = hk at *
  generalize 29999 * l / 10000 = hl at *
  have b1 := Nat.div_mul_le_self hk 59998
  have b2 := Nat.lt_div_mul_add (a := hl + 4) (b := 59998) (by norm_num)
  have b3 := Nat.div_mul_le_self (hl + 4) 59998
  have b4 := Nat.lt_div_mul_add (a := k + k / 100 + 1) (b := 59998) (by norm_num)
  have b5 := Nat.div_mul_le_self (k + k / 100 + 1) 59998
  generalize k / 1000000 = c at *
  generalize k / 10000000 = d at *
  generalize l / 21000 = e at *
  generalize k / 100 = f at *
  generalize hk / 59998 = g at *
  generalize (hl + 4) / 59998 = h at *
  generalize (k + f + 1) / 59998 = i at *
  by_cases hc : A2 + S2 ≤ max (hl + 4 - 1 - h) (k + f + 1 - 1 - i)
  · obtain ⟨z0, z1, z2⟩ := hZ hc
    subst z0 z1 z2
    omega
  · omega

/-- Pairs of endpoints of distinct labels of level `k` at distance below `p^{H(l)+3}`. -/
noncomputable def ShortP (q : ℕ) [Fact q.Prime] (k l : ℕ) (ω : Om q k) :
    Finset ((ℕ × ℤ) × (ℕ × ℤ)) :=
  (EL q k ×ˢ EL q k).filter (fun ee => ee.1.1 ≠ ee.2.1 ∧
    |P q ω ee.1 - P q ω ee.2| < ((9 * q : ℕ) : ℤ) ^ (Hc l + 3))

section Main

variable {q : ℕ} [hqp : Fact q.Prime] (hq : 2 ^ Gq ≤ q)
include hq

/-- A short difference forces equal digits at positions `≥ H(l) + 4`. -/
theorem short_digits {k l : ℕ} (hkl : k ≤ Hc l + 3) (ω : Om q k) {n₁ n₂ : ℕ}
    (hn₁ : n₁ ∈ Lab q k) (hn₂ : n₂ ∈ Lab q k) {σ₁ σ₂ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1)
    (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h : |pt q ω n₁ σ₁ - pt q ω n₂ σ₂| < ((9 * q : ℕ) : ℤ) ^ (Hc l + 3)) :
    ∀ i, Hc l + 4 ≤ i → dig q ω n₁ i = dig q ω n₂ i := by
  set p : ℤ := ((9 * q : ℕ) : ℤ)
  have hp9 : (27 : ℤ) ≤ p := by
    have := three_le_q hq
    show ((27 : ℕ) : ℤ) ≤ ((9 * q : ℕ) : ℤ)
    exact_mod_cast (show 27 ≤ 9 * q by omega)
  set Lw := lowPart (q : ℤ) (kap k) σ₁ (tdig q n₁)
  set Lw' := lowPart (q : ℤ) (kap k) σ₂ (tdig q n₂)
  have hL := lowPart_lt hq hn₁ h₁
  have hL' := lowPart_lt hq hn₂ h₂
  set e : ℕ → ℤ := fun i => (dig q ω n₁ i : ℤ) - (dig q ω n₂ i : ℤ)
  have he : ∀ i, 4 * |e i| ≤ p - 1 := by
    intro i
    have a := dig_lt hq ω n₁ i
    have b := dig_lt hq ω n₂ i
    have a' : ((8 * dig q ω n₁ i : ℕ) : ℤ) < ((9 * q : ℕ) : ℤ) := by exact_mod_cast a
    have b' : ((8 * dig q ω n₂ i : ℕ) : ℤ) < ((9 * q : ℕ) : ℤ) := by exact_mod_cast b
    have hb : -p < 8 * e i ∧ 8 * e i < p := by
      simp only [e, p]; push_cast at a' b' ⊢; constructor <;> omega
    have h8 : |8 * e i| < p := abs_lt.mpr hb
    rw [abs_mul] at h8
    norm_num at h8
    linarith
  set Λ : ℤ := (pt q ω n₁ σ₁ - pt q ω n₂ σ₂) - (Lw - Lw')
  have hsum : ∑ i ∈ range (Hc k), e i * p ^ i = Λ := by
    simp only [Λ, pt, endpoint, e, Lw, Lw', sub_mul, sum_sub_distrib, p]
    ring
  have hΛ : 2 * |Λ| < p ^ (Hc l + 4) := by
    have h1 : |Λ| ≤ |pt q ω n₁ σ₁ - pt q ω n₂ σ₂| + (|Lw| + |Lw'|) := by
      have := abs_sub (pt q ω n₁ σ₁ - pt q ω n₂ σ₂) (Lw - Lw')
      have := abs_sub Lw Lw'
      simp only [Λ]; linarith
    have h2 : p ^ k ≤ p ^ (Hc l + 3) := pow_le_pow_right₀ (by linarith) hkl
    have h3 : p ^ (Hc l + 4) = p ^ (Hc l + 3) * p := pow_succ _ _
    have hX : (0 : ℤ) ≤ p ^ (Hc l + 3) := by positivity
    have hLp : |Lw| < 2 * p ^ k := hL
    have hLp' : |Lw'| < 2 * p ^ k := hL'
    have e2 : 27 * p ^ (Hc l + 3) ≤ p ^ (Hc l + 3) * p := by nlinarith
    linarith
  intro i hi
  by_cases hiH : i < Hc k
  · have hv := digits_vanish_of_sum_eq p (by linarith) e he Λ _ hΛ (Hc k) hsum i hi hiH
    have : (dig q ω n₁ i : ℤ) = dig q ω n₂ i := by simp only [e] at hv; linarith
    exact_mod_cast this
  · push Not at hiH
    rw [dig_eq_zero_of_ge ω _ hiH, dig_eq_zero_of_ge ω _ hiH]

/-- The count for one pair, with `NE` a set of separating letters. -/
theorem short_single {k l : ℕ} (hk : k0s ≤ k) (hkl : k ≤ Hc l + 3) {n₁ n₂ : ℕ}
    (hn₁ : n₁ ∈ Lab q k) (hn₂ : n₂ ∈ Lab q k) (hne : n₁ ≠ n₂) {σ₁ σ₂ : ℤ}
    (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (NE : Finset ℕ)
    (hNE : ∀ L ∈ NE, L < 3 ∧ proj q (act k L) (lp q n₁) ≠ proj q (act k L) (lp q n₂)) :
    (univ.filter (fun ω : Om q k =>
        |pt q ω n₁ σ₁ - pt q ω n₂ σ₂| < ((9 * q : ℕ) : ℤ) ^ (Hc l + 3))).card *
      q ^ ((FSR k l).card + ∑ L ∈ NE, (JR k l L).card) ≤
      q ^ (∑ L ∈ NE, tH (act k L)) * Fintype.card (Om q k) := by
  have : NeZero q := ⟨by have := q_pos hq; omega⟩
  have hc0 : ∀ c, c0 k l ≤ c → Hc l + 4 ≤ slotPos c := by
    intro c hc
    by_contra h; push Not at h
    have := (slotPos_lt_iff (show 1 ≤ Hc l + 4 by omega)).mp h
    unfold c0 cR at hc; omega
  have hpat := pattern_count hq (lab_lt hq hn₁) hne (FSR k l)
    (fun c hc => by simp only [FSR, mem_filter, mem_range] at hc; exact hc.1) NE hNE
    (fun L => JR k l L) (fun _ => 0) (fun _ _ => 0)
    (fun ω : Om q k => |pt q ω n₁ σ₁ - pt q ω n₂ σ₂| < ((9 * q : ℕ) : ℤ) ^ (Hc l + 3))
    (by
      intro ω hω
      have hd := short_digits hq hkl ω hn₁ hn₂ h₁ h₂ hω
      constructor
      · intro c hc
        simp only [FSR, mem_filter, mem_range] at hc
        have hlo : lo k ≤ c := le_trans (le_max_right _ _) hc.2.1
        have := hd (slotPos c) (hc0 c hc.2.1)
        rw [dig_free ω n₁ hlo hc.1 hc.2.2, dig_free ω n₂ hlo hc.1 hc.2.2] at this
        rw [this]; ring
      · intro L hL o ho
        have hL3 := (hNE L hL).1
        simp only [JR, mem_filter, mem_univ, true_and] at ho
        have hos : (o : ℕ) < tS (act k L) := by unfold tS; omega
        have := hd _ (hc0 _ ho)
        rw [dig_test hk hL3 ω n₁ o hos, dig_test hk hL3 ω n₂ o hos] at this
        unfold testDig at this
        simp only [o.2, ↓reduceDIte] at this
        rw [ZMod.val_injective _ this, sub_self])
  have hJ : ∀ L ∈ NE, rmax k - tR (act k L) + (tM (act k L) - (JR k l L).card) +
      (JR k l L).card = rmax k + tH (act k L) := by
    intro L hL
    have a := tR_le_rmax (k := k) (hNE L hL).1
    have b := card_JR_le k l L
    unfold tM at b ⊢; omega
  have hR : (∏ L ∈ NE, q ^ (rmax k - tR (act k L) + (tM (act k L) - (JR k l L).card))) *
      q ^ (∑ L ∈ NE, (JR k l L).card) = (∏ L ∈ NE, q ^ rmax k) * q ^ (∑ L ∈ NE, tH (act k L)) := by
    rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun L hL => by rw [← pow_add, ← pow_add, hJ L hL]
  have hpos : 0 < ∏ L ∈ NE, q ^ rmax k := prod_pos fun _ _ => pow_pos (q_pos hq) _
  set A := (univ.filter (fun ω : Om q k =>
        |pt q ω n₁ σ₁ - pt q ω n₂ σ₂| < ((9 * q : ℕ) : ℤ) ^ (Hc l + 3))).card
  have key : A * q ^ ((FSR k l).card + ∑ L ∈ NE, (JR k l L).card) * ∏ L ∈ NE, q ^ rmax k ≤
      q ^ (∑ L ∈ NE, tH (act k L)) * Fintype.card (Om q k) * ∏ L ∈ NE, q ^ rmax k := by
    calc A * q ^ ((FSR k l).card + ∑ L ∈ NE, (JR k l L).card) * ∏ L ∈ NE, q ^ rmax k
        = (A * (q ^ (FSR k l).card * ∏ L ∈ NE, q ^ rmax k)) * q ^ (∑ L ∈ NE, (JR k l L).card) := by
          rw [pow_add]; ring
      _ ≤ ((∏ L ∈ NE, q ^ (rmax k - tR (act k L) + (tM (act k L) - (JR k l L).card))) *
            Fintype.card (Om q k)) * q ^ (∑ L ∈ NE, (JR k l L).card) :=
          Nat.mul_le_mul_right _ hpat
      _ = ((∏ L ∈ NE, q ^ (rmax k - tR (act k L) + (tM (act k L) - (JR k l L).card))) *
            q ^ (∑ L ∈ NE, (JR k l L).card)) * Fintype.card (Om q k) := by ring
      _ = _ := by rw [hR]; ring
  exact Nat.le_of_mul_le_mul_right key hpos

/-- The total saving above `c0`, and the tag lengths. -/
noncomputable def SvR (k l : ℕ) : ℕ := (FSR k l).card + ∑ L ∈ range 3, (JR k l L).card
noncomputable def Hv (k : ℕ) : ℕ := ∑ L ∈ range 3, tH (act k L)

/-- **Expected number of short pairs.** -/
theorem short_expect {k l : ℕ} (hk : k0s ≤ k) (hkl : k ≤ Hc l + 3) :
    (∑ ω : Om q k, (ShortP q k l ω).card) * q ^ SvR k l ≤
      Fintype.card (Om q k) * q ^ Hv k *
        ((EL q k).card * (EL q k).card +
          ∑ L ∈ range 3, (PE q k (act k L)).card * q ^ tM (act k L)) := by
  set B2 := (EL q k ×ˢ EL q k).filter (fun ee : (ℕ × ℤ) × (ℕ × ℤ) => ee.1.1 ≠ ee.2.1)
  set f : (ℕ × ℤ) × (ℕ × ℤ) → ℕ := fun ee => (univ.filter (fun ω : Om q k =>
    |P q ω ee.1 - P q ω ee.2| < ((9 * q : ℕ) : ℤ) ^ (Hc l + 3))).card
  have h1 : ∑ ω : Om q k, (ShortP q k l ω).card = ∑ ee ∈ B2, f ee := by
    have : ∀ ω : Om q k, ShortP q k l ω = B2.filter
        (fun ee => |P q ω ee.1 - P q ω ee.2| < ((9 * q : ℕ) : ℤ) ^ (Hc l + 3)) := by
      intro ω; ext ee; simp [ShortP, B2, and_assoc]
    simp only [this]
    exact sum_card_filter_comm _ _
  rw [h1, sum_mul]
  have hHv : ∀ NE ⊆ range 3, ∑ L ∈ NE, tH (act k L) ≤ Hv k := fun NE h =>
    sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
  have hw : ∀ ee ∈ B2, f ee * q ^ SvR k l ≤ Fintype.card (Om q k) * q ^ Hv k *
      (1 + ∑ L ∈ range 3, (if ee ∈ PE q k (act k L) then q ^ tM (act k L) else 0)) := by
    intro ee hee
    simp only [B2, mem_filter, mem_product, EL] at hee
    obtain ⟨⟨⟨hn₁, hs₁⟩, ⟨hn₂, hs₂⟩⟩, hne⟩ := hee
    rw [mem_Sg] at hs₁ hs₂
    by_cases hall : ∀ L < 3, proj q (act k L) (lp q ee.1.1) ≠ proj q (act k L) (lp q ee.2.1)
    · have := short_single hq hk hkl hn₁ hn₂ hne hs₁ hs₂ (range 3)
        (fun L hL => ⟨mem_range.mp hL, hall L (mem_range.mp hL)⟩)
      refine le_trans this ?_
      rw [mul_comm (q ^ _)]
      refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (q_pos hq) (le_refl _))) ?_
      exact Nat.le_mul_of_pos_right _ (by omega)
    · push Not at hall
      obtain ⟨L₀, hL₀, hexc⟩ := hall
      have hNE : ∀ L ∈ (range 3).erase L₀, L < 3 ∧
          proj q (act k L) (lp q ee.1.1) ≠ proj q (act k L) (lp q ee.2.1) := by
        intro L hL
        obtain ⟨h1, h2⟩ := mem_erase.mp hL
        exact ⟨mem_range.mp h2, fun e =>
          exc_unique hq hk hn₁ hn₂ hne (mem_range.mp h2) hL₀ h1 e hexc⟩
      have hs := short_single hq hk hkl hn₁ hn₂ hne hs₁ hs₂ _ hNE
      have hsplit : SvR k l = ((FSR k l).card + ∑ L ∈ (range 3).erase L₀, (JR k l L).card) +
          (JR k l L₀).card := by
        unfold SvR; rw [add_assoc, sum_erase_add _ _ (mem_range.mpr hL₀)]
      have hPE : ee ∈ PE q k (act k L₀) := by
        simp only [PE, mem_filter, mem_product, EL, mem_Sg]
        exact ⟨⟨⟨hn₁, hs₁⟩, ⟨hn₂, hs₂⟩⟩, hexc⟩
      calc f ee * q ^ SvR k l = (f ee * q ^ ((FSR k l).card +
            ∑ L ∈ (range 3).erase L₀, (JR k l L).card)) * q ^ (JR k l L₀).card := by
            rw [hsplit, pow_add]; ring
        _ ≤ (q ^ (∑ L ∈ (range 3).erase L₀, tH (act k L)) * Fintype.card (Om q k)) *
              q ^ tM (act k L₀) :=
            Nat.mul_le_mul hs (Nat.pow_le_pow_right (q_pos hq) (card_JR_le k l L₀))
        _ ≤ (q ^ Hv k * Fintype.card (Om q k)) * q ^ tM (act k L₀) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_right (q_pos hq) (hHv _ (erase_subset _ _))))
        _ = Fintype.card (Om q k) * q ^ Hv k * q ^ tM (act k L₀) := by ring
        _ ≤ Fintype.card (Om q k) * q ^ Hv k *
              (1 + ∑ L ∈ range 3, (if ee ∈ PE q k (act k L) then q ^ tM (act k L) else 0)) := by
            apply Nat.mul_le_mul_left
            refine le_trans ?_ (Nat.le_add_left _ _)
            refine le_trans ?_ (single_le_sum (f := fun L => if ee ∈ PE q k (act k L) then
              q ^ tM (act k L) else 0) (fun _ _ => Nat.zero_le _) (mem_range.mpr hL₀))
            simp [hPE]
  refine le_trans (sum_le_sum hw) ?_
  rw [← mul_sum]
  apply Nat.mul_le_mul_left
  rw [sum_add_distrib, sum_comm]
  apply add_le_add
  · simp only [sum_const, smul_eq_mul, mul_one]
    refine le_trans (card_filter_le _ _) ?_
    rw [card_product]
  · refine sum_le_sum fun L _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    apply Nat.mul_le_mul_right
    refine card_le_card fun ee hee => ?_
    exact (mem_filter.mp hee).2

/-- **The short count.** -/
theorem short_bound {k l : ℕ} (hk : k0s ≤ k) (hl : k0s ≤ l) (hlk : l < k)
    (hkl : k + 200000 < Hc l + 3) :
    (∑ ω : Om q k, (ShortP q k l ω).card) * q ^ sl k ≤
      Fintype.card (Om q k) * q ^ (2 * l + l / 21000) := by
  have hE := short_expect hq hk (show k ≤ Hc l + 3 by omega)
  set E' := 1 + (k + k / 1000000 + 2) + (kap k + Hv k)
  have hEL := card_EL_le hq k
  have h3 := three_le_q hq
  have h4 : 4 ≤ q := le_trans (by norm_num) (q_ge hq 2 (by rw [Gq_def]; norm_num))
  have hstuff : (EL q k).card * (EL q k).card +
      ∑ L ∈ range 3, (PE q k (act k L)).card * q ^ tM (act k L) ≤ q ^ (E' + 1) := by
    have t1 : (EL q k).card * (EL q k).card ≤ q ^ E' :=
      le_pow_mono hq (mul_le_pow hEL hEL) (by simp only [E', kap]; omega)
    have t2 : ∀ L ∈ range 3, (PE q k (act k L)).card * q ^ tM (act k L) ≤ q ^ E' := by
      intro L hL
      have hr : tR (act k L) ≤ kap k := by have := tR_act_le hk (L := L); unfold kap; omega
      have htH : tH (act k L) ≤ Hv k := by
        unfold Hv
        exact single_le_sum (f := fun L => tH (act k L)) (fun _ _ => Nat.zero_le _) hL
      have hpow : q ^ (kap k - tR (act k L)) * q ^ tM (act k L) = q ^ (kap k + tH (act k L)) := by
        rw [← pow_add]; congr 1; unfold tM; omega
      calc (PE q k (act k L)).card * q ^ tM (act k L)
          ≤ 2 * q ^ (kap k - tR (act k L)) * (EL q k).card * q ^ tM (act k L) :=
            Nat.mul_le_mul_right _ (card_PE hq k _)
        _ = 2 * (EL q k).card * (q ^ (kap k - tR (act k L)) * q ^ tM (act k L)) := by ring
        _ = 2 * (EL q k).card * q ^ (kap k + tH (act k L)) := by rw [hpow]
        _ ≤ q ^ E' := mul_le_pow (mul_le_pow (show 2 ≤ q ^ 1 by simp; omega) hEL)
            (Nat.pow_le_pow_right (by omega) (by omega))
    calc _ ≤ q ^ E' + ∑ _L ∈ range 3, q ^ E' := add_le_add t1 (sum_le_sum t2)
      _ = 4 * q ^ E' := by simp; ring
      _ ≤ q * q ^ E' := Nat.mul_le_mul_right _ h4
      _ = q ^ (E' + 1) := by rw [pow_succ]; ring
  have hE2 : (∑ ω : Om q k, (ShortP q k l ω).card) * q ^ SvR k l ≤
      Fintype.card (Om q k) * q ^ (Hv k + (E' + 1)) := by
    rw [pow_add, ← mul_assoc]
    exact hE.trans (Nat.mul_le_mul_left _ hstuff)
  -- the exponent
  have hHv : 100000000 * Hv k ≤ 315 * k := by
    have a0 := tH_act_le hk (L := 0); have a1 := tH_act_le hk (L := 1)
    have a2 := tH_act_le hk (L := 2)
    simp only [Hv, sum_range_succ, sum_range_zero, zero_add]
    omega
  have hW := card_window_le hk l
  simp only [sum_add_distrib] at hW
  have hW' : hi k - c0 k l ≤ SvR k l + (Xl k l 0 + Xl k l 1 + Xl k l 2) := by
    unfold SvR; simp only [sum_range_succ, sum_range_zero, zero_add] at hW ⊢; omega
  have x0 := Xl_le hk l (show 0 < 3 by norm_num)
  have x1 := Xl_le hk l (show 1 < 3 by norm_num)
  have x2 := Xl_le hk l (show 2 < 3 by norm_num)
  have m2 := act_mod hk (show 2 < 3 by norm_num)
  have hB := B0_le_of_k0s hl
  unfold B0 at hB
  have hexp := e_short k l (Hv k) (SvR k l) (Xl k l 0) (Xl k l 1) (Xl k l 2) (tA (act k 2))
    (tS (act k 2)) (tR (act k 2)) (Bk (act k 2)) hB hlk hkl hHv hW' x0.1 x1.1 x2.1
    (fun h => ⟨x0.2 h, x1.2 h, x2.2 h⟩) ((tA_bounds (act k 2)).2.2 m2).1 (tS_le _)
    ((tR_bounds (act k 2)).1 m2).1 (Bk_act_le hk)
  have hq0 : 0 < q ^ SvR k l := pow_pos (q_pos hq) _
  refine Nat.le_of_mul_le_mul_right ?_ hq0
  calc (∑ ω : Om q k, (ShortP q k l ω).card) * q ^ sl k * q ^ SvR k l
      = (∑ ω : Om q k, (ShortP q k l ω).card) * q ^ SvR k l * q ^ sl k := by ring
    _ ≤ Fintype.card (Om q k) * q ^ (Hv k + (E' + 1)) * q ^ sl k := Nat.mul_le_mul_right _ hE2
    _ = Fintype.card (Om q k) * q ^ (sl k + (Hv k + (E' + 1))) := by rw [pow_add]; ring
    _ ≤ Fintype.card (Om q k) * q ^ (SvR k l + (2 * l + l / 21000)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (q_pos hq) hexp)
    _ = Fintype.card (Om q k) * q ^ (2 * l + l / 21000) * q ^ SvR k l := by rw [pow_add]; ring

end Main

end Erdos1194PerfectDifferences
