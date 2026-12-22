import Conjectures.Erdos1194PerfectDifferences.Pattern

/-!
# Erdős #1194: the saving of one level and the count for one prescribed difference

* `allFree k`: the free slots of the window of level `k`; `Sk k` is their number plus the
  ordinary rows of the three tests (the full saving of codes.md/counts.md §2).
* `diff_digits_eq`: two equal endpoint differences of the same labels and signs have the same
  digit differences (the low parts do not depend on `ω`).
* `far_single`: for distinct labels `n₁, n₂` of level `k` and any integer `X`, at most
  `|Om| q^{-(free slots) - Σ_{L ∈ NE} r_L}` points give `pt n₁ σ₁ - pt n₂ σ₂ = X`, where `NE`
  is any set of letters whose projections separate `n₁, n₂`.
* `exc_unique`: two different letters cannot both fail to separate `n₁ ≠ n₂`.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial
open scoped Classical

namespace Erdos1194PerfectDifferences

/-- The free slots of the window of level `k`. -/
noncomputable def allFree (k : ℕ) : Finset ℕ :=
  (range (hi k)).filter (fun c => lo k ≤ c ∧ testOf k c = 3)

/-- The total saving of one level. -/
noncomputable def Sk (k : ℕ) : ℕ :=
  (allFree k).card + (tR (act k 0) + tR (act k 1) + tR (act k 2))

theorem card_allFree {k : ℕ} (hk : k0s ≤ k) :
    (allFree k).card + (tS (act k 0) + tS (act k 1) + tS (act k 2)) = hi k - lo k := by
  set W := (range (hi k)).filter (fun c => lo k ≤ c)
  have hW : W.card = hi k - lo k := by
    have : W = Ico (lo k) (hi k) := by ext c; simp [W, and_comm]
    rw [this, Nat.card_Ico]
  have hA : allFree k = W.filter (fun c => testOf k c = 3) := by
    ext c; simp [allFree, W, and_assoc]
  have hT : W.filter (fun c => ¬ testOf k c = 3) =
      (Ico (tA (act k 0)) (tA (act k 0) + tS (act k 0)) ∪
        Ico (tA (act k 1)) (tA (act k 1) + tS (act k 1))) ∪
        Ico (tA (act k 2)) (tA (act k 2) + tS (act k 2)) := by
    have w0 := act_window hk (show 0 < 3 by norm_num)
    have w1 := act_window hk (show 1 < 3 by norm_num)
    have w2 := act_window hk (show 2 < 3 by norm_num)
    ext c
    simp only [W, mem_filter, mem_range, mem_union, mem_Ico]
    have hle := testOf_le k c
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨L, hL, a, b⟩ := testOf_lt_iff.mp (show testOf k c < 3 by omega)
      interval_cases L
      · exact Or.inl (Or.inl ⟨a, b⟩)
      · exact Or.inl (Or.inr ⟨a, b⟩)
      · exact Or.inr ⟨a, b⟩
    · intro h
      have hlt : testOf k c < 3 := by
        rcases h with (h | h) | h
        · exact testOf_lt_iff.mpr ⟨0, by norm_num, h⟩
        · exact testOf_lt_iff.mpr ⟨1, by norm_num, h⟩
        · exact testOf_lt_iff.mpr ⟨2, by norm_num, h⟩
      refine ⟨⟨?_, ?_⟩, by omega⟩ <;> rcases h with (h | h) | h <;> omega
  have hd := act_disjoint hk
  have hcard : (W.filter (fun c => ¬ testOf k c = 3)).card =
      tS (act k 0) + tS (act k 1) + tS (act k 2) := by
    rw [hT, card_union_of_disjoint, card_union_of_disjoint, Nat.card_Ico, Nat.card_Ico,
      Nat.card_Ico]
    · omega
    · rw [disjoint_left]; intro c h1 h2; simp only [mem_Ico] at h1 h2; omega
    · rw [disjoint_left]; intro c h1 h2; simp only [mem_union, mem_Ico] at h1 h2; omega
  rw [hA, ← hcard, card_filter_add_card_filter_not, hW]

/-- The total saving is about `1.985 k`. -/
theorem Sk_ge {k : ℕ} (hk : k0s ≤ k) : 19850 * k ≤ 10000 * Sk k + 100000 := by
  have hc := card_allFree hk
  have s0 := tS_le (act k 0); have s1 := tS_le (act k 1); have s2 := tS_le (act k 2)
  have b0 := Bk_act_le hk (L := 0); have b1 := Bk_act_le hk (L := 1)
  have b2 := Bk_act_le hk (L := 2)
  have hB := B0_le_of_k0s hk
  have hl := lo_le k
  have hh := hi_ge k (by unfold B0 at hB; omega)
  unfold Sk
  omega

section Digits

variable {q : ℕ} [hqp : Fact q.Prime] (hq : 2 ^ Gq ≤ q)
include hq

/-- Equal differences of the endpoints of the same labels and signs have equal digit
differences. -/
theorem diff_digits_eq {k : ℕ} (ω ω' : Om q k) (n₁ n₂ : ℕ) (σ₁ σ₂ : ℤ)
    (h : pt q ω n₁ σ₁ - pt q ω n₂ σ₂ = pt q ω' n₁ σ₁ - pt q ω' n₂ σ₂) :
    ∀ i, (dig q ω n₁ i : ℤ) - dig q ω n₂ i = dig q ω' n₁ i - dig q ω' n₂ i := by
  set p : ℤ := ((9 * q : ℕ) : ℤ)
  have hq0 := q_pos hq
  have hp : (9 : ℤ) ≤ p := by
    show ((9 : ℕ) : ℤ) ≤ ((9 * q : ℕ) : ℤ); exact_mod_cast (show 9 ≤ 9 * q by omega)
  set e : ℕ → ℤ := fun i => ((dig q ω n₁ i : ℤ) - dig q ω n₂ i) -
    ((dig q ω' n₁ i : ℤ) - dig q ω' n₂ i)
  have he : ∀ i, 4 * |e i| ≤ p - 1 := by
    intro i
    have a := dig_lt hq ω n₁ i; have b := dig_lt hq ω n₂ i
    have c := dig_lt hq ω' n₁ i; have d := dig_lt hq ω' n₂ i
    have a' : ((8 * dig q ω n₁ i : ℕ) : ℤ) < ((9 * q : ℕ) : ℤ) := by exact_mod_cast a
    have b' : ((8 * dig q ω n₂ i : ℕ) : ℤ) < ((9 * q : ℕ) : ℤ) := by exact_mod_cast b
    have c' : ((8 * dig q ω' n₁ i : ℕ) : ℤ) < ((9 * q : ℕ) : ℤ) := by exact_mod_cast c
    have d' : ((8 * dig q ω' n₂ i : ℕ) : ℤ) < ((9 * q : ℕ) : ℤ) := by exact_mod_cast d
    push_cast at a' b' c' d'
    have : |e i| ≤ (p - 1) / 4 := by
      rw [abs_le]; simp only [e, p]; push_cast; constructor <;> omega
    omega
  have hsum : ∑ i ∈ range (Hc k), e i * p ^ i = 0 := by
    unfold pt endpoint at h
    simp only [e, sub_mul, sum_sub_distrib]
    linarith
  intro i
  by_cases hi : i < Hc k
  · have := digits_vanish_of_sum_eq p (by linarith) e he 0 0 (by simp) (Hc k) hsum i
      (Nat.zero_le _) hi
    simp only [e] at this; linarith
  · push Not at hi
    simp [dig_eq_zero_of_ge ω _ hi, dig_eq_zero_of_ge ω' _ hi]

/-- Digit differences at the window positions give the free-slot and test events. -/
theorem events_of_digits {k : ℕ} (hk : k0s ≤ k) (ω : Om q k) (n₁ n₂ : ℕ) (t : ℕ → ℤ)
    (h : ∀ i, (dig q ω n₁ i : ℤ) - dig q ω n₂ i = t i) :
    (∀ c ∈ allFree k, (free q ω n₁ c : ℤ) - free q ω n₂ c = t (slotPos c)) ∧
      (∀ L ∈ range 3, ∀ o ∈ (univ : Finset (Fin (tM (act k L)))),
        crd q (act k L) k (shift q ω L) (lp q n₁) o - crd q (act k L) k (shift q ω L) (lp q n₂) o =
          ((t (slotPos (tA (act k L) + o)) : ℤ) : ZMod q)) := by
  have : NeZero q := ⟨by have := q_pos hq; omega⟩
  constructor
  · intro c hc
    simp only [allFree, mem_filter, mem_range] at hc
    have := h (slotPos c)
    rwa [dig_free ω n₁ hc.2.1 hc.1 hc.2.2, dig_free ω n₂ hc.2.1 hc.1 hc.2.2] at this
  · intro L hL o _
    have hL3 : L < 3 := mem_range.mp hL
    have ho : (o : ℕ) < tS (act k L) := by unfold tS; omega
    have := h (slotPos (tA (act k L) + o))
    rw [dig_test hk hL3 ω n₁ o ho, dig_test hk hL3 ω n₂ o ho] at this
    unfold testDig at this
    simp only [o.2, ↓reduceDIte] at this
    rw [← this]
    push_cast
    simp

/-- **One prescribed difference.** -/
theorem far_single {k : ℕ} (hk : k0s ≤ k) {n₁ n₂ : ℕ} (hn₁ : n₁ ∈ Lab q k) (hne : n₁ ≠ n₂)
    (σ₁ σ₂ X : ℤ) (NE : Finset ℕ)
    (hNE : ∀ L ∈ NE, L < 3 ∧ proj q (act k L) (lp q n₁) ≠ proj q (act k L) (lp q n₂)) :
    (univ.filter (fun ω : Om q k => pt q ω n₁ σ₁ - pt q ω n₂ σ₂ = X)).card *
      q ^ ((allFree k).card + ∑ L ∈ NE, tR (act k L)) ≤ Fintype.card (Om q k) := by
  rcases (univ.filter (fun ω : Om q k => pt q ω n₁ σ₁ - pt q ω n₂ σ₂ = X)).eq_empty_or_nonempty
    with hE | ⟨ω₀, hω₀⟩
  · rw [hE, card_empty, zero_mul]; exact Nat.zero_le _
  simp only [mem_filter, mem_univ, true_and] at hω₀
  set t : ℕ → ℤ := fun i => (dig q ω₀ n₁ i : ℤ) - dig q ω₀ n₂ i
  have hpat := pattern_count hq (lab_lt hq hn₁) hne (allFree k)
    (fun c hc => by simp only [allFree, mem_filter, mem_range] at hc; exact hc.1) NE hNE
    (fun _ => univ) (fun c => t (slotPos c)) (fun L o => ((t (slotPos (tA (act k L) + o)) : ℤ) : ZMod q))
    (fun ω => pt q ω n₁ σ₁ - pt q ω n₂ σ₂ = X)
    (by
      intro ω hω
      have hd := diff_digits_eq hq ω ω₀ n₁ n₂ σ₁ σ₂ (by rw [hω, hω₀])
      obtain ⟨a, b⟩ := events_of_digits hq hk ω n₁ n₂ t hd
      refine ⟨a, fun L hL o ho => b L (mem_range.mpr (hNE L hL).1) o ho⟩)
  simp only [card_univ, Fintype.card_fin, Nat.sub_self, add_zero] at hpat
  have hsplit : ∏ L ∈ NE, q ^ rmax k =
      (∏ L ∈ NE, q ^ (rmax k - tR (act k L))) * q ^ ∑ L ∈ NE, tR (act k L) := by
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun L hL => ?_
    rw [← pow_add, Nat.sub_add_cancel (tR_le_rmax (hNE L hL).1)]
  rw [hsplit] at hpat
  have hpos : 0 < ∏ L ∈ NE, q ^ (rmax k - tR (act k L)) :=
    prod_pos fun L _ => pow_pos (q_pos hq) _
  rw [pow_add]
  have : (univ.filter (fun ω : Om q k => pt q ω n₁ σ₁ - pt q ω n₂ σ₂ = X)).card *
      (q ^ (allFree k).card * q ^ ∑ L ∈ NE, tR (act k L)) *
        ∏ L ∈ NE, q ^ (rmax k - tR (act k L)) ≤
      Fintype.card (Om q k) * ∏ L ∈ NE, q ^ (rmax k - tR (act k L)) := by
    calc _ = (univ.filter (fun ω : Om q k => pt q ω n₁ σ₁ - pt q ω n₂ σ₂ = X)).card *
          (q ^ (allFree k).card * ((∏ L ∈ NE, q ^ (rmax k - tR (act k L))) *
            q ^ ∑ L ∈ NE, tR (act k L))) := by ring
      _ ≤ _ := hpat
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right this hpos

/-- Two different letters cannot both fail to separate two distinct labels. -/
theorem exc_unique {k : ℕ} (hk : k0s ≤ k) {n₁ n₂ : ℕ} (hn₁ : n₁ ∈ Lab q k) (hn₂ : n₂ ∈ Lab q k)
    (hne : n₁ ≠ n₂) {L L' : ℕ} (hL : L < 3) (hL' : L' < 3) (hLL : L ≠ L')
    (h1 : proj q (act k L) (lp q n₁) = proj q (act k L) (lp q n₂))
    (h2 : proj q (act k L') (lp q n₁) = proj q (act k L') (lp q n₂)) : False := by
  have hdeg : (lp q n₁ - lp q n₂).degree < (kap k : WithBot ℕ) :=
    lt_of_le_of_lt (degree_sub_le _ _) (max_lt (degree_lp_lt hq hn₁) (degree_lp_lt hq hn₂))
  have e1 : proj q (act k L) (lp q n₁ - lp q n₂) = 0 := by
    unfold proj at h1 ⊢; rw [sub_modByMonic, h1, sub_self]
  have e2 : proj q (act k L') (lp q n₁ - lp q n₂) = 0 := by
    unfold proj at h2 ⊢; rw [sub_modByMonic, h2, sub_self]
  have := eq_zero_of_letters hq hk hdeg hL hL' hLL e1 e2
  apply hne
  have := poly_injective (three_le_q hq) (q_odd hq) (sub_eq_zero.mp this)
  exact_mod_cast this

/-- No letter fails: the full saving. -/
theorem far_single_none {k : ℕ} (hk : k0s ≤ k) {n₁ n₂ : ℕ} (hn₁ : n₁ ∈ Lab q k)
    (hne : n₁ ≠ n₂) (σ₁ σ₂ X : ℤ)
    (hall : ∀ L < 3, proj q (act k L) (lp q n₁) ≠ proj q (act k L) (lp q n₂)) :
    (univ.filter (fun ω : Om q k => pt q ω n₁ σ₁ - pt q ω n₂ σ₂ = X)).card * q ^ Sk k ≤
      Fintype.card (Om q k) := by
  have := far_single hq hk hn₁ hne σ₁ σ₂ X (range 3)
    (fun L hL => ⟨mem_range.mp hL, hall L (mem_range.mp hL)⟩)
  simp only [sum_range_succ, sum_range_zero, zero_add] at this
  unfold Sk; simpa [add_assoc] using this

/-- One letter fails: the saving without its rows. -/
theorem far_single_exc {k : ℕ} (hk : k0s ≤ k) {n₁ n₂ : ℕ} (hn₁ : n₁ ∈ Lab q k)
    (hn₂ : n₂ ∈ Lab q k) (hne : n₁ ≠ n₂) (σ₁ σ₂ X : ℤ) {L₀ : ℕ} (hL₀ : L₀ < 3)
    (hexc : proj q (act k L₀) (lp q n₁) = proj q (act k L₀) (lp q n₂)) :
    (univ.filter (fun ω : Om q k => pt q ω n₁ σ₁ - pt q ω n₂ σ₂ = X)).card * q ^ Sk k ≤
      Fintype.card (Om q k) * q ^ tR (act k L₀) := by
  have hNE : ∀ L ∈ (range 3).erase L₀, L < 3 ∧
      proj q (act k L) (lp q n₁) ≠ proj q (act k L) (lp q n₂) := by
    intro L hL
    obtain ⟨h1, h2⟩ := mem_erase.mp hL
    exact ⟨mem_range.mp h2, fun e => exc_unique hq hk hn₁ hn₂ hne (mem_range.mp h2) hL₀ h1 e hexc⟩
  have h := far_single hq hk hn₁ hne σ₁ σ₂ X _ hNE
  have hs : ∑ L ∈ (range 3).erase L₀, tR (act k L) + tR (act k L₀) =
      tR (act k 0) + tR (act k 1) + tR (act k 2) := by
    rw [sum_erase_add _ _ (mem_range.mpr hL₀)]
    simp [sum_range_succ]
  calc _ = (univ.filter (fun ω : Om q k => pt q ω n₁ σ₁ - pt q ω n₂ σ₂ = X)).card *
        q ^ ((allFree k).card + ∑ L ∈ (range 3).erase L₀, tR (act k L)) * q ^ tR (act k L₀) := by
        rw [mul_assoc, ← pow_add]; unfold Sk; rw [← hs]; ring_nf
    _ ≤ _ := Nat.mul_le_mul_right _ h

end Digits

end Erdos1194PerfectDifferences
