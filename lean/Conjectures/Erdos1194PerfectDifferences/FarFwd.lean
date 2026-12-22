import Conjectures.Erdos1194PerfectDifferences.FarSat

/-!
# Erdős #1194: the forward condition and the weight of the satisfiable quadruples

For levels `l < k` that are not close (`l < 100 (k - l + 1)`):

* `F0 k l L`: quadruples of distinct labels in each pair, whose first pair is not separated
  by the letter `L` at level `k` and which satisfy the congruence modulo `p^{b(l)}`;
  `card_F0` bounds their number.
* `Fwd k l L ωl ⊆ F0`: those whose lower labels have equal free digits at level `l` on the
  slots `Zs k` (positions `k + 2 ≤ i < b(k)`).  When `98 k < 100 l` every satisfiable
  quadruple with failing letter `L` lies in `Fwd` (`sat_exc_sub_fwd`), and the sum of
  `|Fwd|` over `ωl` is at most `|Om| q^{-|Zs|} |F0|` (`fwd_expect`).
* `far_W_le`: the weighted number of satisfiable quadruples of `far_expect` is at most
  `q^{S_k + k - k/500 + 1}`, provided that the forward bound holds for `ωl`.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial
open scoped Classical

namespace Erdos1194PerfectDifferences

/-- `filter_subset` with an explicit decidability instance. -/
theorem filter_sub' {α : Type*} (p : α → Prop) (inst : DecidablePred p) (s : Finset α) :
    @Finset.filter α p inst s ⊆ s := fun _ h => (@Finset.mem_filter α p inst _ _).mp h |>.1

/-- The slots of positions `k + 2 ≤ i < b(k)`. -/
def Zs (k : ℕ) : Finset ℕ := Ico (slotCnt (k + 2)) (lo k)

theorem card_Zs (k : ℕ) : (Zs k).card = lo k - slotCnt (k + 2) := by
  unfold Zs; rw [Nat.card_Ico]

theorem Zs_pos {k c : ℕ} (hc : c ∈ Zs k) : k + 2 ≤ slotPos c ∧ slotPos c < bnd k := by
  simp only [Zs, mem_Ico] at hc
  constructor
  · by_contra h; push Not at h
    have := (slotPos_lt_iff (show 1 ≤ k + 2 by omega)).mp h; omega
  · exact (slotPos_lt_iff (show 1 ≤ bnd k by unfold bnd; omega)).mpr hc.2

/-- The congruence modulo `p^{b(l)}` of the low parts. -/
def Cong (q k l : ℕ) (Q : Quad) : Prop :=
  ((9 * q : ℕ) : ℤ) ^ bnd l ∣ (LP q k Q.1.1 - LP q k Q.1.2) - (LP q l Q.2.1 - LP q l Q.2.2)

section Defs

variable (q : ℕ) [Fact q.Prime]

noncomputable def F0 (k l L : ℕ) : Finset Quad :=
  (base q k l).filter (fun Q => Dist Q ∧ Exc q k L Q ∧ Cong q k l Q)

noncomputable def Fwd (k l L : ℕ) (ωl : Om q l) : Finset Quad :=
  (F0 q k l L).filter (fun Q => ∀ c ∈ Zs k, free q ωl Q.2.1.1 c = free q ωl Q.2.2.1 c)

/-- The weighted number of satisfiable quadruples (right side of `far_expect`). -/
noncomputable def Wt (k l : ℕ) (ωl : Om q l) : ℕ :=
  ((Sat q k l ωl).filter (fun Q => ∀ L < 3, ¬ Exc q k L Q)).card +
    ∑ L ∈ range 3, ((Sat q k l ωl).filter (Exc q k L)).card * q ^ tR (act k L)

end Defs

/-- The slack of the Markov steps. -/
def sl (k : ℕ) : ℕ := k / 10000000 + 1

/-- Far pairs of levels. -/
def IsFar (k l : ℕ) : Prop := k0s ≤ l ∧ l < k ∧ l < 100 * (k - l + 1)

/-- The forward bound for `ωl`. -/
def FwdOK (q : ℕ) [Fact q.Prime] (k l : ℕ) (ωl : Om q l) : Prop :=
  ∀ L < 3, (Fwd q k l L ωl).card * q ^ (Zs k).card ≤ q ^ sl l * (F0 q k l L).card

section Slots

theorem Zs_free {k l : ℕ} (hl : k0s ≤ l) (hlk : l < k) (hfar : l < 100 * (k - l + 1))
    (hnar : 98 * k < 100 * l) {c : ℕ} (hc : c ∈ Zs k) :
    lo l ≤ c ∧ c < hi l ∧ testOf l c = 3 := by
  have hb := act_Bk_bounds hl (L := 0)
  have hA := (tA_bounds (act l 0)).1 (act_mod hl (show 0 < 3 by norm_num))
  have hw0 := act_window hl (show 0 < 3 by norm_num)
  have hd := act_disjoint hl
  have hlo := lo_le k
  have hB := B0_le_Bk (act l 0)
  unfold B0 at hB
  simp only [Zs, mem_Ico] at hc
  have h1 : lo l ≤ slotCnt (k + 2) := by unfold lo slotCnt bnd; omega
  have h2 : c < tA (act l 0) := by omega
  refine ⟨by omega, by omega, ?_⟩
  unfold testOf
  split_ifs <;> omega

end Slots

section Main

variable {q : ℕ} [hqp : Fact q.Prime] (hq : 2 ^ Gq ≤ q)
include hq

/-- Digits of a four-term equality between two levels at positions `≥ k + 2`. -/
theorem far_dig_four {k l : ℕ} (hlk : l ≤ k) (ωk : Om q k) (ωl : Om q l) {n₁ n₂ n₃ n₄ : ℕ}
    (hn₁ : n₁ ∈ Lab q k) (hn₂ : n₂ ∈ Lab q k) (hn₃ : n₃ ∈ Lab q l) (hn₄ : n₄ ∈ Lab q l)
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    (h : pt q ωk n₁ σ₁ + pt q ωl n₄ σ₄ = pt q ωk n₂ σ₂ + pt q ωl n₃ σ₃) :
    ∀ i, k + 2 ≤ i → i < Hc k →
      dig q ωk n₁ i + dig q ωl n₄ i = dig q ωk n₂ i + dig q ωl n₃ i := by
  have hp : 8 < 9 * q := by have := q_pos hq; omega
  have hHc : Hc l ≤ Hc k := Hc_mono hlk
  have hpk : ((9 * q : ℕ) : ℤ) ^ l ≤ ((9 * q : ℕ) : ℤ) ^ k :=
    pow_le_pow_right₀ (by have := q_pos hq; push_cast; omega) hlk
  have e3 : pt q ωl n₃ σ₃ = endpoint (9 * q) (Hc k) (lowPart (q : ℤ) (kap l) σ₃ (tdig q n₃))
      (dig q ωl n₃) := (endpoint_extend _ hHc _ _ fun i hi => dig_eq_zero_of_ge ωl _ hi).symm
  have e4 : pt q ωl n₄ σ₄ = endpoint (9 * q) (Hc k) (lowPart (q : ℤ) (kap l) σ₄ (tdig q n₄))
      (dig q ωl n₄) := (endpoint_extend _ hHc _ _ fun i hi => dig_eq_zero_of_ge ωl _ hi).symm
  rw [e3, e4] at h
  exact four_endpoint_digits_eq (9 * q) k (Hc k) hp _ _ _ _ _ _ _ _
    (lowPart_lt hq hn₁ h₁) (lowPart_lt hq hn₂ h₂)
    (lt_of_lt_of_le (lowPart_lt hq hn₃ h₃) (by linarith))
    (lt_of_lt_of_le (lowPart_lt hq hn₄ h₄) (by linarith))
    (dig_lt hq ωk n₁) (dig_lt hq ωk n₂) (dig_lt hq ωl n₃) (dig_lt hq ωl n₄) h

theorem sat_exc_sub_F0 {k l L : ℕ} (hl : k0s ≤ l) (hlk : l ≤ k) (ωl : Om q l) :
    (Sat q k l ωl).filter (Exc q k L) ⊆ F0 q k l L := by
  intro Q hQ
  obtain ⟨hS, hE⟩ := mem_filter.mp hQ
  have hk : k0s ≤ k := le_trans hl hlk
  simp only [F0, mem_filter]
  exact ⟨Sat_mem hq hS, (mem_filter.mp hS).2.1, hE, Sat_cong_l hq hk hl hlk hS⟩

/-- In the narrow range, satisfiable quadruples with a failing letter lie in `Fwd`. -/
theorem sat_exc_sub_fwd {k l L : ℕ} (hl : k0s ≤ l) (hlk : l < k) (hfar : l < 100 * (k - l + 1))
    (hnar : 98 * k < 100 * l) (ωl : Om q l) :
    (Sat q k l ωl).filter (Exc q k L) ⊆ Fwd q k l L ωl := by
  intro Q hQ
  have h0 := sat_exc_sub_F0 hq hl hlk.le ωl hQ
  simp only [Fwd, mem_filter]
  refine ⟨h0, fun c hc => ?_⟩
  obtain ⟨hS, -⟩ := mem_filter.mp hQ
  obtain ⟨hb, -, ωk, heq⟩ := mem_filter.mp hS
  obtain ⟨⟨hn₁, h₁⟩, ⟨hn₂, h₂⟩, ⟨hn₃, h₃⟩, ⟨hn₄, h₄⟩⟩ := mem_base.mp hb
  have hs : pt q ωk Q.1.1.1 Q.1.1.2 + pt q ωl Q.2.2.1 Q.2.2.2 =
      pt q ωk Q.1.2.1 Q.1.2.2 + pt q ωl Q.2.1.1 Q.2.1.2 := by
    unfold Eqn P at heq; linarith
  obtain ⟨hz1, hz2⟩ := Zs_pos hc
  have hk : k0s ≤ k := le_trans hl hlk.le
  have hB := B0_le_of_k0s hk
  have hHc : bnd k ≤ Hc k := by unfold bnd Hc; omega
  have hd := far_dig_four hq hlk.le ωk ωl hn₁ hn₂ hn₃ hn₄ h₁ h₂ h₃ h₄ hs (slotPos c) hz1
    (by omega)
  have hk' : 100000 ≤ k := by unfold B0 at hB; omega
  rw [dig_eq_zero_of_lt hk' ωk _ hz2, dig_eq_zero_of_lt hk' ωk _ hz2] at hd
  obtain ⟨a, b, t⟩ := Zs_free hl hlk hfar hnar hc
  rw [dig_free ωl _ a b t, dig_free ωl _ a b t] at hd
  omega

/-- **Expected size of the forward set.** -/
theorem fwd_expect {k l L : ℕ} (hZ : ∀ c ∈ Zs k, c < hi l) :
    (∑ ωl : Om q l, (Fwd q k l L ωl).card) * q ^ (Zs k).card ≤
      Fintype.card (Om q l) * (F0 q k l L).card := by
  have h1 : ∑ ωl : Om q l, (Fwd q k l L ωl).card = ∑ Q ∈ F0 q k l L,
      (univ.filter (fun ωl : Om q l => ∀ c ∈ Zs k, free q ωl Q.2.1.1 c = free q ωl Q.2.2.1 c)).card := by
    unfold Fwd
    exact sum_card_filter_comm _ _
  rw [h1, sum_mul]
  have h2 : ∀ Q ∈ F0 q k l L, (univ.filter (fun ωl : Om q l =>
      ∀ c ∈ Zs k, free q ωl Q.2.1.1 c = free q ωl Q.2.2.1 c)).card * q ^ (Zs k).card ≤
      Fintype.card (Om q l) := by
    intro Q hQ
    simp only [F0, mem_filter] at hQ
    obtain ⟨hb, ⟨-, hd⟩, -⟩ := hQ
    obtain ⟨-, -, ⟨hn₃, -⟩, -⟩ := mem_base.mp hb
    have := pattern_count hq (lab_lt hq hn₃) hd (Zs k) hZ ∅ (by simp) (fun _ => ∅) (fun _ => 0)
      (fun _ _ => 0) (fun ωl : Om q l => ∀ c ∈ Zs k, free q ωl Q.2.1.1 c = free q ωl Q.2.2.1 c)
      (fun ω hω => ⟨fun c hc => by rw [hω c hc]; ring, by simp⟩)
    simpa using this
  calc ∑ Q ∈ F0 q k l L, _ ≤ ∑ _Q ∈ F0 q k l L, Fintype.card (Om q l) := sum_le_sum h2
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **The quadruples with a failing letter.** -/
theorem card_F0 {k l L : ℕ} :
    (F0 q k l L).card ≤ 2 ^ kap l * ((2 * q ^ (kap k - tR (act k L)) * (EL q k).card) *
      ((EL q l).card * 2)) := by
  have h := card_le_mul_card_image_of_maps_to (s := F0 q k l L)
    (f := fun Q : Quad => (Q.1, Q.2.1, Q.2.2.2))
    (t := PE q k (act k L) ×ˢ EL q l ×ˢ Sg) ?_ (2 ^ kap l) ?_
  · refine le_trans h (Nat.mul_le_mul_left _ ?_)
    rw [card_product, card_product, card_Sg]
    exact Nat.mul_le_mul_right _ (card_PE hq k (act k L)) |>.trans (by ring_nf; rfl)
  · intro Q hQ
    simp only [F0, mem_filter] at hQ
    obtain ⟨hb, -, hE, -⟩ := hQ
    simp only [base, mem_product] at hb
    simp only [mem_product, PE, mem_filter]
    refine ⟨⟨⟨hb.1.1, hb.1.2⟩, hE⟩, hb.2.1, ?_⟩
    have := hb.2.2; simp only [EL, mem_product] at this; exact this.2
  · intro b _
    refine fiber_n4 hq (k := k) _ (fun Q hQ => ?_) b
    simp only [F0, mem_filter] at hQ
    obtain ⟨hb, -, -, hc⟩ := hQ
    obtain ⟨-, -, -, ⟨hn₄, h₄⟩⟩ := mem_base.mp hb
    exact ⟨hn₄, h₄, hc⟩

end Main

/-! ## Exponent arithmetic -/

theorem e_none (k l S : ℕ) (hS : 19850 * k ≤ 10000 * S + 100000) (hB : 10 ^ 12 ≤ l) (hlk : l < k)
    (hfar : l < 100 * (k - l + 1)) :
    (k + k / 1000000 + 2) / 1000000000 + 1 + ((k + k / 1000000 + 2) +
        (1 + ((l + l / 1000000 + 2) + (l + l / 1000000 + 2)))) ≤ S + k - k / 500 := by
  have h1 := Nat.div_mul_le_self k 1000000
  have h2 := Nat.div_mul_le_self l 1000000
  have h3 := Nat.div_mul_le_self (k + k / 1000000 + 2) 1000000000
  have h4 := Nat.div_mul_le_self k 500
  generalize k / 1000000 = a at *
  generalize l / 1000000 = b at *
  generalize (k + a + 2) / 1000000000 = c at *
  generalize k / 500 = d at *
  omega

theorem e_wide (k l S : ℕ) (hS : 19850 * k ≤ 10000 * S + 100000) (hB : 10 ^ 12 ≤ l) (_hlk : l < k)
    (hw : ¬ 98 * k < 100 * l) :
    kap l / 1000000000 + 1 + ((1 + kap k + (k + k / 1000000 + 2)) +
        ((l + l / 1000000 + 2) + 1)) ≤ S + k - k / 500 := by
  unfold kap
  have h1 := Nat.div_mul_le_self k 1000000
  have h2 := Nat.div_mul_le_self l 1000000
  have h3 := Nat.div_mul_le_self (l + l / 1000000 + 2) 1000000000
  have h4 := Nat.div_mul_le_self k 500
  generalize k / 1000000 = a at *
  generalize l / 1000000 = b at *
  generalize (l + b + 2) / 1000000000 = c at *
  generalize k / 500 = d at *
  omega

theorem e_nar (k l S : ℕ) (hS : 19850 * k ≤ 10000 * S + 100000) (hB : 10 ^ 12 ≤ l) (hlk : l < k)
    (hfar : l < 100 * (k - l + 1)) :
    lo k - slotCnt (k + 2) ≤ sl l + (kap l / 1000000000 + 1 + ((1 + kap k + (k + k / 1000000 + 2)) +
        ((l + l / 1000000 + 2) + 1))) ∧
    sl l + (kap l / 1000000000 + 1 + ((1 + kap k + (k + k / 1000000 + 2)) +
        ((l + l / 1000000 + 2) + 1))) - (lo k - slotCnt (k + 2)) ≤ S + k - k / 500 := by
  unfold kap sl lo slotCnt bnd
  have h1 := Nat.div_mul_le_self k 1000000
  have h2 := Nat.div_mul_le_self l 1000000
  have h3 := Nat.div_mul_le_self (l + l / 1000000 + 2) 1000000000
  have h4 := Nat.div_mul_le_self k 500
  have h5 := Nat.div_mul_le_self l 10000000
  have h6 := Nat.lt_div_mul_add (a := k) (b := 100) (by norm_num)
  have h7 := Nat.div_mul_le_self (k + k / 100 + 1) 59998
  have h8 := Nat.lt_div_mul_add (a := k + 2) (b := 59998) (by norm_num)
  have h9 := Nat.div_mul_le_self k 100
  have h10 := Nat.div_mul_le_self (k + 2) 59998
  generalize k / 1000000 = a at *
  generalize l / 1000000 = b at *
  generalize (l + b + 2) / 1000000000 = c at *
  generalize k / 500 = d at *
  generalize l / 10000000 = e at *
  generalize k / 100 = f at *
  generalize (k + f + 1) / 59998 = g at *
  generalize (k + 2) / 59998 = h at *
  omega

/-! ## Size bounds as powers of `q` -/

theorem mul_le_pow {q x y a b : ℕ} (hx : x ≤ q ^ a) (hy : y ≤ q ^ b) : x * y ≤ q ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

section Sizes

variable {q : ℕ} [hqp : Fact q.Prime] (hq : 2 ^ Gq ≤ q)
include hq

theorem card_Lab_le (k : ℕ) : (Lab q k).card ≤ (9 * q) ^ k := by
  unfold Lab levelSet
  refine (card_filter_le _ _).trans ((card_filter_le _ _).trans ?_)
  rw [card_range]

theorem card_EL_le (k : ℕ) : (EL q k).card ≤ q ^ (k + k / 1000000 + 2) := by
  rw [card_EL]
  have h1 := card_Lab_le hq k
  have h2 := nine_pow_le hq k
  have h3 := three_le_q hq
  rw [show k + k / 1000000 + 2 = (k + k / 1000000 + 1) + 1 by ring, pow_succ]
  calc 2 * (Lab q k).card ≤ 2 * q ^ (k + k / 1000000 + 1) := by omega
    _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)

theorem two_pow_le' (x : ℕ) : 2 ^ x ≤ q ^ (x / 1000000000 + 1) := by
  have := two_pow_le_q_pow hq x
  rwa [Gq_def] at this

omit hqp in
theorem le_pow_mono {x a b : ℕ} (hx : x ≤ q ^ a) (hab : a ≤ b) : x ≤ q ^ b :=
  hx.trans (Nat.pow_le_pow_right (by have := three_le_q hq; omega) hab)

omit hqp in
theorem le_pow_of_mul {x Z E : ℕ} (h : x * q ^ Z ≤ q ^ E) (hZ : Z ≤ E) : x ≤ q ^ (E - Z) := by
  have hq0 : 0 < q ^ Z := pow_pos (by have := three_le_q hq; omega) _
  rw [show E = (E - Z) + Z by omega, pow_add] at h
  exact Nat.le_of_mul_le_mul_right h hq0

/-- The quadruples with no failing letter. -/
theorem far_none_le {k l : ℕ} (hk : k0s ≤ k) (ωl : Om q l) (A : Finset Quad)
    (hA : A ⊆ Sat q k l ωl) : A.card ≤
      q ^ (kap k / 1000000000 + 1 + ((k + k / 1000000 + 2) +
        (1 + ((l + l / 1000000 + 2) + (l + l / 1000000 + 2))))) := by
  refine (card_Sat_le hq hk ωl _ hA).trans ?_
  refine mul_le_pow (two_pow_le' hq _) (mul_le_pow (card_EL_le hq k) (mul_le_pow ?_
    (mul_le_pow (card_EL_le hq l) (card_EL_le hq l))))
  have := three_le_q hq; simp; omega

/-- The quadruples with a failing letter, weighted. -/
theorem F0_weight_le {k l L : ℕ} (hk : k0s ≤ k) (_hL : L < 3) :
    (F0 q k l L).card * q ^ tR (act k L) ≤
      q ^ (kap l / 1000000000 + 1 + ((1 + kap k + (k + k / 1000000 + 2)) +
        ((l + l / 1000000 + 2) + 1))) := by
  have hr : tR (act k L) ≤ kap k := by have := tR_act_le hk (L := L); unfold kap; omega
  have h := card_F0 hq (k := k) (l := l) (L := L)
  have h3 := three_le_q hq
  calc (F0 q k l L).card * q ^ tR (act k L)
      ≤ 2 ^ kap l * ((2 * q ^ (kap k - tR (act k L)) * (EL q k).card) * ((EL q l).card * 2)) *
          q ^ tR (act k L) := Nat.mul_le_mul_right _ h
    _ = 2 ^ kap l * ((2 * (q ^ (kap k - tR (act k L)) * q ^ tR (act k L)) * (EL q k).card) *
          ((EL q l).card * 2)) := by ring
    _ = 2 ^ kap l * ((2 * q ^ kap k * (EL q k).card) * ((EL q l).card * 2)) := by
          rw [← pow_add, Nat.sub_add_cancel hr]
    _ ≤ _ := by
          refine mul_le_pow (two_pow_le' hq _) (mul_le_pow (mul_le_pow (mul_le_pow ?_ le_rfl)
            (card_EL_le hq k)) (mul_le_pow (card_EL_le hq l) ?_))
          · simp; omega
          · simp; omega

/-- **The weight of the satisfiable quadruples for a far pair of levels.** -/
theorem far_W_le {k l : ℕ} (hf : IsFar k l) (ωl : Om q l) (hfwd : 98 * k < 100 * l → FwdOK q k l ωl) :
    Wt q k l ωl ≤ q ^ (Sk k + k - k / 500 + 1) := by
  obtain ⟨hl, hlk, hfar⟩ := hf
  have hk : k0s ≤ k := le_trans hl hlk.le
  have hS := Sk_ge hk
  have hB := B0_le_of_k0s hl
  unfold B0 at hB
  have h3 := three_le_q hq
  set T := Sk k + k - k / 500
  have hnone : ((Sat q k l ωl).filter (fun Q => ∀ L < 3, ¬ Exc q k L Q)).card ≤ q ^ T := by
    refine le_pow_mono hq (far_none_le hq hk ωl _ (filter_sub' _ _ _)) ?_
    unfold kap; exact e_none k l (Sk k) hS (by omega) hlk hfar
  have hexc : ∀ L ∈ range 3, ((Sat q k l ωl).filter (Exc q k L)).card * q ^ tR (act k L) ≤
      q ^ T := by
    intro L hL
    have hL3 := mem_range.mp hL
    have hw := F0_weight_le hq (l := l) hk hL3
    by_cases hnar : 98 * k < 100 * l
    · have hF := hfwd hnar L hL3
      have hsub := card_le_card (sat_exc_sub_fwd hq (L := L) hl hlk hfar hnar ωl)
      have hZ := card_Zs k
      have h1 : ((Sat q k l ωl).filter (Exc q k L)).card * q ^ tR (act k L) * q ^ (Zs k).card ≤
          q ^ (sl l + (kap l / 1000000000 + 1 + ((1 + kap k + (k + k / 1000000 + 2)) +
            ((l + l / 1000000 + 2) + 1)))) := by
        calc _ = ((Sat q k l ωl).filter (Exc q k L)).card * q ^ (Zs k).card * q ^ tR (act k L) := by
              ring
          _ ≤ (Fwd q k l L ωl).card * q ^ (Zs k).card * q ^ tR (act k L) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsub)
          _ ≤ q ^ sl l * (F0 q k l L).card * q ^ tR (act k L) := Nat.mul_le_mul_right _ hF
          _ = q ^ sl l * ((F0 q k l L).card * q ^ tR (act k L)) := by ring
          _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ hw
      have hE := e_nar k l (Sk k) hS (by omega) hlk hfar
      refine le_pow_mono hq (le_pow_of_mul hq h1 ?_) ?_
      · rw [hZ]; exact hE.1
      · rw [hZ]; exact hE.2
    · refine le_trans (Nat.mul_le_mul_right _ (card_le_card (sat_exc_sub_F0 hq hl hlk.le ωl)))
        (le_pow_mono hq hw ?_)
      exact e_wide k l (Sk k) hS (by omega) hlk hnar
  unfold Wt
  calc _ ≤ q ^ T + ∑ _L ∈ range 3, q ^ T := add_le_add hnone (sum_le_sum hexc)
    _ = 4 * q ^ T := by simp; ring
    _ ≤ q * q ^ T := Nat.mul_le_mul_right _ (le_trans (by norm_num) (q_ge hq 2 (by rw [Gq_def]; norm_num)))
    _ = q ^ (T + 1) := by rw [pow_succ]; ring

end Sizes

end Erdos1194PerfectDifferences
