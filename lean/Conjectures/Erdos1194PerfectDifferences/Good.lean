import Conjectures.Erdos1194PerfectDifferences.Short

/-!
# Erdős #1194: choosing the free digits level by level

`Good k h x` says that the point `x : Om q k` of level `k`, given the points `h l` of the
lower levels, satisfies

* the far count: `q^{S_k} Σ_l |BadQ k l| ≤ q^{sl k} Σ_l Wt k l` over the far levels `l < k`;
* the short counts: `|ShortP k l x| ≤ q^{2l + l/21000}` for the lower levels `l` with
  `k + 200000 < H(l) + 3`;
* the forward bounds `FwdOK k' k x` for the later levels `k'` for which `k` is far and narrow.

`exists_good` finds such a point by Markov's inequality and the union bound, and `omSeq`
chooses one at every level by strong recursion.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace Erdos1194PerfectDifferences

/-- Far lower levels. -/
noncomputable def farL (k : ℕ) : Finset ℕ := (range k).filter (fun l => IsFar k l)

/-- Lower levels for the short count. -/
noncomputable def shortL (k : ℕ) : Finset ℕ :=
  (range k).filter (fun l => k0s ≤ l ∧ k + 200000 < Hc l + 3)

/-- Later levels `k'` for which `k` is far and narrow. -/
noncomputable def fwdL (k : ℕ) : Finset ℕ :=
  (range (2 * k + 2)).filter (fun k' => IsFar k' k ∧ 98 * k' < 100 * k)

/-- The conditions on the point of level `k`. -/
def Good {q : ℕ} [Fact q.Prime] (k : ℕ) (h : ∀ l, Om q l) (x : Om q k) : Prop :=
  q ^ Sk k * ∑ l ∈ farL k, (BadQ q k l x (h l)).card ≤ q ^ sl k * ∑ l ∈ farL k, Wt q k l (h l) ∧
  (∀ l ∈ shortL k, (ShortP q k l x).card ≤ q ^ (2 * l + l / 21000)) ∧
  (∀ k' ∈ fwdL k, FwdOK q k' k x)

/-- Markov's inequality in the form used below. -/
theorem markov_pow {Ω : Type*} [Fintype Ω] (Y : Ω → ℕ) (W M : ℕ)
    (h : ∑ x, Y x ≤ Fintype.card Ω * W) :
    (univ.filter (fun x => M * W < Y x)).card * M ≤ Fintype.card Ω := by
  rcases Nat.eq_zero_or_pos W with hW | hW
  · subst hW
    have hY : ∀ x, Y x = 0 := by
      intro x
      have := single_le_sum (f := Y) (fun _ _ => Nat.zero_le _) (mem_univ x)
      simp only [mul_zero] at h
      omega
    have : univ.filter (fun x => M * 0 < Y x) = ∅ := by
      rw [filter_eq_empty_iff]; intro x _; simp [hY x]
    rw [this]; simp
  · have h1 := card_gt_mul_le Y (M * W)
    have h2 : (univ.filter (fun x => M * W < Y x)).card * M * W ≤ Fintype.card Ω * W := by
      calc _ = (univ.filter (fun x => M * W < Y x)).card * (M * W) := by ring
        _ ≤ _ := h1
        _ ≤ _ := h
    exact Nat.le_of_mul_le_mul_right h2 hW

theorem mem_farL {k l : ℕ} : l ∈ farL k ↔ IsFar k l := by
  rw [farL, mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

theorem fwdL_zs {k k' : ℕ} (h : k' ∈ fwdL k) : ∀ c ∈ Zs k', c < hi k := by
  rw [fwdL, mem_filter] at h
  obtain ⟨-, ⟨hl, hlt, hfar⟩, hnar⟩ := h
  exact fun c hc => (Zs_free hl hlt hfar hnar hc).2.1

section Choice

variable {q : ℕ} [hqp : Fact q.Prime] (hq : 2 ^ Gq ≤ q)
include hq

theorem events_lt (k : ℕ) : 7 * k + 7 < q ^ sl k := by
  have h1 := two_pow_mul_le hq (sl k)
  have hn : 100 * k + 40 ≤ Gq * sl k := by
    rw [Gq_def]; unfold sl; omega
  have h2 := mul_le_two_pow (show 40 ≤ Gq * sl k by omega)
  have h3 : 2 ^ (Gq * sl k) ≤ q ^ sl k := h1
  omega

theorem card_Om_pos (k : ℕ) : 0 < Fintype.card (Om q k) :=
  Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, q_pos hq⟩⟩

/-- **A good point exists.** -/
theorem exists_good (k : ℕ) (h : ∀ l, Om q l) : ∃ x : Om q k, Good k h x := by
  set M := q ^ sl k
  set N := Fintype.card (Om q k)
  -- the far count
  set Y1 : Om q k → ℕ := fun x => q ^ Sk k * ∑ l ∈ farL k, (BadQ q k l x (h l)).card
  set W1 := ∑ l ∈ farL k, Wt q k l (h l)
  have hY1 : ∑ x, Y1 x ≤ N * W1 := by
    simp only [Y1, ← mul_sum]
    rw [sum_comm, mul_sum, mul_sum]
    refine sum_le_sum fun l hl => ?_
    obtain ⟨hl0, hlk, -⟩ := mem_farL.mp hl
    rw [mul_comm]
    exact far_expect hq (le_trans hl0 hlk.le) (h l)
  set B1 := univ.filter (fun x => M * W1 < Y1 x)
  have hB1 : B1.card * M ≤ N := markov_pow Y1 W1 M hY1
  -- the short counts
  set B2 : ℕ → Finset (Om q k) := fun l =>
    univ.filter (fun x => q ^ (2 * l + l / 21000) < (ShortP q k l x).card)
  have hB2 : ∀ l ∈ shortL k, (B2 l).card * M ≤ N := by
    intro l hl
    rw [shortL, mem_filter, mem_range] at hl
    obtain ⟨hlk, hl0, hkl⟩ := hl
    have hs := short_bound hq (le_trans hl0 hlk.le) hl0 hlk hkl
    have hm := card_gt_mul_le (fun x => (ShortP q k l x).card) (q ^ (2 * l + l / 21000))
    have hpos : 0 < q ^ (2 * l + l / 21000) := pow_pos (q_pos hq) _
    have : (B2 l).card * M * q ^ (2 * l + l / 21000) ≤ N * q ^ (2 * l + l / 21000) := by
      calc (B2 l).card * M * q ^ (2 * l + l / 21000)
          = (B2 l).card * q ^ (2 * l + l / 21000) * M := by ring
        _ ≤ (∑ x : Om q k, (ShortP q k l x).card) * M := Nat.mul_le_mul_right _ hm
        _ ≤ _ := hs
    exact Nat.le_of_mul_le_mul_right this hpos
  -- the forward bounds
  set B3 : ℕ × ℕ → Finset (Om q k) := fun kL =>
    univ.filter (fun x => M * (F0 q kL.1 k kL.2).card <
      (Fwd q kL.1 k kL.2 x).card * q ^ (Zs kL.1).card)
  have hB3 : ∀ kL ∈ fwdL k ×ˢ range 3, (B3 kL).card * M ≤ N := by
    intro kL hkL
    have hk' := (mem_product.mp hkL).1
    refine markov_pow (fun x => (Fwd q kL.1 k kL.2 x).card * q ^ (Zs kL.1).card) _ M ?_
    rw [← sum_mul]
    exact fwd_expect hq (fwdL_zs hk')
  -- the union bound
  set U := B1 ∪ (shortL k).biUnion B2 ∪ (fwdL k ×ˢ range 3).biUnion B3
  have hU : U.card * M ≤ (1 + (shortL k).card + (fwdL k ×ˢ range 3).card) * N := by
    have c1 : U.card ≤ B1.card + ∑ l ∈ shortL k, (B2 l).card +
        ∑ kL ∈ fwdL k ×ˢ range 3, (B3 kL).card :=
      (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
        (add_le_add le_rfl card_biUnion_le)) card_biUnion_le)
    calc U.card * M ≤ (B1.card + ∑ l ∈ shortL k, (B2 l).card +
          ∑ kL ∈ fwdL k ×ˢ range 3, (B3 kL).card) * M := Nat.mul_le_mul_right _ c1
      _ = B1.card * M + ∑ l ∈ shortL k, (B2 l).card * M +
          ∑ kL ∈ fwdL k ×ˢ range 3, (B3 kL).card * M := by rw [add_mul, add_mul, sum_mul, sum_mul]
      _ ≤ N + ∑ _l ∈ shortL k, N + ∑ _kL ∈ fwdL k ×ˢ range 3, N :=
          add_le_add (add_le_add hB1 (sum_le_sum hB2)) (sum_le_sum hB3)
      _ = _ := by simp only [sum_const, smul_eq_mul]; ring
  have hcount : 1 + (shortL k).card + (fwdL k ×ˢ range 3).card < M := by
    have a : (shortL k).card ≤ k := (card_filter_le _ _).trans (by rw [card_range])
    have b : (fwdL k).card ≤ 2 * k + 2 := (card_filter_le _ _).trans (by rw [card_range])
    have := events_lt hq k
    rw [card_product, card_range]
    omega
  have hN := card_Om_pos hq k
  have hlt : U.card < N := by
    by_contra hc; push Not at hc
    have : M * N ≤ (1 + (shortL k).card + (fwdL k ×ˢ range 3).card) * N := by
      calc M * N ≤ U.card * M := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hc
        _ ≤ _ := hU
    have := Nat.le_of_mul_le_mul_right this hN
    omega
  obtain ⟨x, hx⟩ : ∃ x, x ∉ U := by
    by_contra hc; push Not at hc
    have : U = univ := eq_univ_of_forall hc
    rw [this, card_univ] at hlt
    exact lt_irrefl _ hlt
  simp only [U, mem_union, mem_biUnion, not_or, not_exists, not_and] at hx
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  refine ⟨x, ?_, ?_, ?_⟩
  · have := h1; simp only [B1, mem_filter, mem_univ, true_and, not_lt] at this; exact this
  · intro l hl
    have := h2 l hl; simp only [B2, mem_filter, mem_univ, true_and, not_lt] at this; exact this
  · intro k' hk' L hL
    have := h3 (k', L) (mem_product.mpr ⟨hk', mem_range.mpr hL⟩)
    simp only [B3, mem_filter, mem_univ, true_and, not_lt] at this
    exact this

/-- A default point. -/
noncomputable def dflt (l : ℕ) : Om q l := fun _ => ⟨0, q_pos hq⟩

end Choice

/-- **The points of all levels**, chosen by strong recursion. -/
noncomputable def omSeq {q : ℕ} [Fact q.Prime] (hq : 2 ^ Gq ≤ q) : (k : ℕ) → Om q k
  | k => Classical.choose (exists_good hq k (fun l => if _h : l < k then omSeq hq l else dflt hq l))
termination_by k => k

section Seq

variable {q : ℕ} [hqp : Fact q.Prime] (hq : 2 ^ Gq ≤ q)

theorem omSeq_good (k : ℕ) :
    Good k (fun l => if _h : l < k then omSeq hq l else dflt hq l) (omSeq hq k) := by
  rw [omSeq]
  exact Classical.choose_spec (exists_good hq k _)

/-- The conditions with the actual lower points. -/
theorem omSeq_far (k : ℕ) :
    q ^ Sk k * ∑ l ∈ farL k, (BadQ q k l (omSeq hq k) (omSeq hq l)).card ≤
      q ^ sl k * ∑ l ∈ farL k, Wt q k l (omSeq hq l) := by
  have h := (omSeq_good hq k).1
  have e1 : ∑ l ∈ farL k, (BadQ q k l (omSeq hq k)
      ((fun l => if _h : l < k then omSeq hq l else dflt hq l) l)).card =
      ∑ l ∈ farL k, (BadQ q k l (omSeq hq k) (omSeq hq l)).card := by
    refine sum_congr rfl fun l hl => ?_
    have hlk : l < k := (mem_farL.mp hl).2.1
    simp [hlk]
  have e2 : ∑ l ∈ farL k, Wt q k l ((fun l => if _h : l < k then omSeq hq l else dflt hq l) l) =
      ∑ l ∈ farL k, Wt q k l (omSeq hq l) := by
    refine sum_congr rfl fun l hl => ?_
    have hlk : l < k := (mem_farL.mp hl).2.1
    simp [hlk]
  rw [← e1, ← e2]
  exact h

theorem omSeq_short (k : ℕ) :
    ∀ l ∈ shortL k, (ShortP q k l (omSeq hq k)).card ≤ q ^ (2 * l + l / 21000) :=
  (omSeq_good hq k).2.1

theorem omSeq_fwd (k : ℕ) : ∀ k' ∈ fwdL k, FwdOK q k' k (omSeq hq k) :=
  (omSeq_good hq k).2.2

end Seq

end Erdos1194PerfectDifferences
