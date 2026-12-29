import Conjectures.QueffelecContinuedFractionNormal.MorseHedlund
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# The word lemma

Let `z` be a sequence of integers with finitely many values, infinitely many nonzero entries,
arbitrarily long zero runs and at most `3 n / 2 + C` blocks of length `n` for every `n`. Then a tail
of `z` consists of copies of one word separated by zeros, and the end positions `m i` of the copies
satisfy `m (i + 1) - 2 * m i → ∞`.

The counts use only finitely many blocks at a time, so no result on two-sided sequences is needed.
-/

namespace QueffelecContinuedFractionNormal

open Finset Filter

/-- A nonzero entry at `p` with at least `L` zeros directly before it. -/
def PreL (z : ℕ → ℤ) (L p : ℕ) : Prop := L ≤ p ∧ z p ≠ 0 ∧ ∀ q, p ≤ q + L → q < p → z q = 0

theorem PreL.mono {z : ℕ → ℤ} {L L' p : ℕ} (h : PreL z L p) (hL : L' ≤ L) : PreL z L' p :=
  ⟨hL.trans h.1, h.2.1, fun q h1 h2 => h.2.2 q (by omega) h2⟩

/-- The standing assumptions on the sequence. -/
structure Word (z : ℕ → ℤ) (C : ℕ) : Prop where
  fin : (Set.range z).Finite
  inf : ∀ N, ∃ i, N ≤ i ∧ z i ≠ 0
  run : ∀ L, ∃ i, ∀ k < L, z (i + k) = 0
  low : ∀ n, 2 * bc z n ≤ 3 * n + 2 * C

variable {z : ℕ → ℤ} {C : ℕ}

theorem Word.finite (H : Word z C) (n : ℕ) : (Set.range (blk z n)).Finite :=
  finite_blocks H.fin (fun i => ⟨i, rfl⟩) n

theorem Word.exists_pre (H : Word z C) (L : ℕ) : ∃ p, PreL z L p := by
  classical
  obtain ⟨i, hi⟩ := H.run L
  have hex := H.inf i
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have h3 : i + L ≤ Nat.find hex := by
    by_contra h
    refine h2 ?_
    have := hi (Nat.find hex - i) (by omega)
    rwa [Nat.add_sub_cancel' h1] at this
  refine ⟨_, by omega, h2, fun q hq1 hq2 => ?_⟩
  by_contra h
  exact Nat.find_min hex hq2 ⟨by omega, h⟩

/-- A nonzero entry at a position at least `L` followed by `L` zeros. -/
theorem Word.exists_post (H : Word z C) (L : ℕ) :
    ∃ q, L ≤ q ∧ z q ≠ 0 ∧ ∀ k, 0 < k → k ≤ L → z (q + k) = 0 := by
  classical
  obtain ⟨q0, h0, h0'⟩ := H.inf L
  obtain ⟨i, hi⟩ := H.run (q0 + 1 + L)
  have hq0 : q0 < i := by
    by_contra h
    refine h0' ?_
    have := hi (q0 - i) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  set q := Nat.findGreatest (fun q => z q ≠ 0) (i + q0) with hq
  have h1 : z q ≠ 0 := Nat.findGreatest_spec (P := fun q => z q ≠ 0) (by omega : q0 ≤ i + q0) h0'
  have h2 : q0 ≤ q := Nat.le_findGreatest (by omega) h0'
  have h3 : q ≤ i + q0 := Nat.findGreatest_le _
  have h4 : q < i := by
    by_contra h
    refine h1 ?_
    have := hi (q - i) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  refine ⟨q, by omega, h1, fun k hk1 hk2 => ?_⟩
  by_contra h
  rcases le_or_gt (q + k) (i + q0) with h5 | h5
  · exact Nat.findGreatest_is_greatest (P := fun q => z q ≠ 0) (by omega : q < q + k) h5 h
  · refine h ?_
    have := hi (q + k - i) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this

/-- `Y` is a limit of the words that start after long zero runs. -/
def IsLim (z Y : ℕ → ℤ) : Prop := ∀ n L, ∃ p, PreL z L p ∧ ∀ k < n, z (p + k) = Y k

theorem Word.exists_lim (H : Word z C) : ∃ Y, IsLim z Y := by
  choose p hp using H.exists_pre
  set U : Ultrafilter ℕ := hyperfilter ℕ
  have h1 : ∀ k, ∃ a, ∀ᶠ i in (U : Filter ℕ), z (p i + k) = a := by
    intro k
    have h2 : ∀ᶠ i in (U : Filter ℕ), ∃ a ∈ Set.range z, z (p i + k) = a :=
      Eventually.of_forall fun i => ⟨_, ⟨p i + k, rfl⟩, rfl⟩
    obtain ⟨a, _, ha⟩ := (Ultrafilter.eventually_exists_mem_iff H.fin).1 h2
    exact ⟨a, ha⟩
  choose Y hY using h1
  refine ⟨Y, fun n L => ?_⟩
  have h3 : ∀ᶠ i in (U : Filter ℕ), ∀ k ∈ range n, z (p i + k) = Y k :=
    (eventually_all_finset _).2 fun k _ => hY k
  have h4 : ∀ᶠ i in (U : Filter ℕ), L ≤ i :=
    (Nat.hyperfilter_le_atTop) (eventually_ge_atTop L)
  obtain ⟨i, h5, h6⟩ := (h3.and h4).exists
  exact ⟨p i, (hp i).mono h6, fun k hk => h5 k (mem_range.2 hk)⟩

theorem IsLim.ne_zero {Y : ℕ → ℤ} (hY : IsLim z Y) : Y 0 ≠ 0 := by
  obtain ⟨p, h1, h2⟩ := hY 1 0
  rw [← h2 0 one_pos]; exact h1.2.1

/-- The padded prefixes of the limit together with words that leave the limit at known places. -/
theorem Word.count (H : Word z C) {Y : ℕ → ℤ} (hY : IsLim z Y) (n : ℕ) (E : Finset (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 + e.2 < n ∧ ∃ p, PreL z e.1 p ∧ (∀ k < e.2, z (p + k) = Y k) ∧
      z (p + e.2) ≠ Y e.2) : 2 * (n + #E) ≤ 3 * n + 2 * C := by
  classical
  obtain ⟨p0, hp0, hp0'⟩ := hY n n
  choose! hp1 p hp2 hp3 hp4 using hE
  set I : Finset (ℕ ⊕ (ℕ × ℕ)) := (range n).disjSum E with hI
  set start : ℕ ⊕ (ℕ × ℕ) → ℕ := Sum.elim (fun t => p0 - t) fun e => p e - e.1 with hst
  have hc : #I = n + #E := by rw [hI, card_disjSum, card_range]
  -- the first nonzero letter
  have first : ∀ {q t t'}, PreL z t q → t' < t → z (q - t + t') = 0 := fun h ht =>
    h.2.2 _ (by have := h.1; omega) (by have := h.1; omega)
  have at' : ∀ {q t}, t ≤ q → ∀ k, z (q - t + (t + k)) = z (q + k) := fun h k => by
    congr 1; omega
  have same : ∀ {q t q' t'}, PreL z t q → PreL z t' q' → t < n → t' < n →
      blk z n (q - t) = blk z n (q' - t') → t = t' := by
    intro q t q' t' h h' ht ht' he
    have e : ∀ i < n, z (q - t + i) = z (q' - t' + i) := fun i hi => congrFun he ⟨i, hi⟩
    rcases lt_trichotomy t t' with h1 | h1 | h1
    · have := e t ht
      rw [first h' h1] at this
      have h2 := at' h.1 0
      rw [add_zero, add_zero] at h2
      exact absurd (h2.symm.trans this) h.2.1
    · exact h1
    · have := e t' ht'
      rw [first h h1] at this
      have h2 := at' h'.1 0
      rw [add_zero, add_zero] at h2
      exact absurd (h2.symm.trans this.symm) h'.2.1
  have hinj : Set.InjOn (fun e => blk z n (start e)) (I : Set _) := by
    have cross : ∀ t < n, ∀ e ∈ E, blk z n (p0 - t) ≠ blk z n (p e - e.1) := by
      intro t ht e he h
      have h1 := hp1 e he
      have h2 := same (hp0.mono ht.le) (hp2 e he) ht (by omega) h
      have h3 : z (p0 - t + (t + e.2)) = z (p e - e.1 + (t + e.2)) :=
        congrFun h ⟨t + e.2, by omega⟩
      rw [at' (ht.le.trans hp0.1), h2, at' (hp2 e he).1, hp0' _ (by omega)] at h3
      exact hp4 e he h3.symm
    rintro (t | e) he (t' | e') he' h
    · have h1 := mem_range.1 (inl_mem_disjSum.1 (mem_coe.1 he))
      have h2 := mem_range.1 (inl_mem_disjSum.1 (mem_coe.1 he'))
      rw [same (hp0.mono h1.le) (hp0.mono h2.le) h1 h2 h]
    · exact absurd h (cross t (mem_range.1 (inl_mem_disjSum.1 (mem_coe.1 he))) e'
        (inr_mem_disjSum.1 (mem_coe.1 he')))
    · exact absurd h.symm (cross t' (mem_range.1 (inl_mem_disjSum.1 (mem_coe.1 he'))) e
        (inr_mem_disjSum.1 (mem_coe.1 he)))
    · have a1 := inr_mem_disjSum.1 (mem_coe.1 he)
      have a2 := inr_mem_disjSum.1 (mem_coe.1 he')
      have b1 := hp1 e a1
      have b2 := hp1 e' a2
      have h1 := same (hp2 e a1) (hp2 e' a2) (by omega) (by omega) h
      have h2 : ∀ k, e.1 + k < n → z (p e + k) = z (p e' + k) := fun k hk => by
        have : z (p e - e.1 + (e.1 + k)) = z (p e' - e'.1 + (e.1 + k)) :=
          congrFun h ⟨e.1 + k, hk⟩
        rwa [at' (hp2 e a1).1, h1, at' (hp2 e' a2).1] at this
      congr 1
      refine Prod.ext h1 ?_
      rcases lt_trichotomy e.2 e'.2 with h3 | h3 | h3
      · exact absurd ((h2 _ b1).trans (hp3 e' a2 _ h3)) (hp4 e a1)
      · exact h3
      · exact absurd ((h2 _ (by omega)).symm.trans (hp3 e a1 _ h3)) (hp4 e' a2)
  have h1 := le_bc (H.finite n) start hinj
  have h2 := H.low n
  omega

/-- After a long zero run the sequence follows the limit for a long time. -/
theorem Word.follow (H : Word z C) {Y : ℕ → ℤ} (hY : IsLim z Y) (n : ℕ) {p : ℕ}
    (hp : PreL z (2 * n + 2 * C + 1) p) : ∀ k < n, z (p + k) = Y k := by
  classical
  by_contra h
  push Not at h
  have h1 := Nat.find_spec h
  set k := Nat.find h
  have h2 : ∀ k' < k, z (p + k') = Y k' := fun k' hk' => by
    by_contra h3; exact Nat.find_min h hk' ⟨by omega, h3⟩
  set N := 2 * n + 2 * C + 1 with hN
  have := H.count hY N ((range (N - k)).image fun t => (t, k)) (by
    intro e he
    obtain ⟨t, ht, rfl⟩ := mem_image.1 he
    have ht := mem_range.1 ht
    exact ⟨by show t + k < N; omega, p, hp.mono (by show t ≤ N; omega), h2, h1.2⟩)
  rw [card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).1), card_range] at this
  omega

/-- Prefixes of the limit contain long zero runs. -/
theorem Word.run_lim (H : Word z C) {Y : ℕ → ℤ} (hY : IsLim z Y) {n T : ℕ}
    (hn : 2 * T + 2 * C < n) : ∃ u, u + T ≤ n ∧ ∀ k < T, Y (u + k) = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨p0, hp0, hp0'⟩ := hY n n
  obtain ⟨q, hq1, hq2, hq3⟩ := H.exists_post n
  set I : Finset (ℕ ⊕ ℕ) := (range n).disjSum (range (n - T)) with hI
  set start : ℕ ⊕ ℕ → ℕ := Sum.elim (fun t => p0 - t) fun i => q - i with hst
  have a1 : ∀ t ≤ n, ∀ i < t, z (p0 - t + i) = 0 := fun t ht i hi =>
    hp0.2.2 _ (by have := hp0.1; omega) (by have := hp0.1; omega)
  have a2 : ∀ t ≤ n, ∀ k < n, z (p0 - t + (t + k)) = Y k := fun t ht k hk => by
    rw [← hp0' k hk]; congr 1; have := hp0.1; omega
  have b1 : ∀ i ≤ n, z (q - i + i) ≠ 0 := fun i hi => by
    rwa [show q - i + i = q by omega]
  have b2 : ∀ i ≤ n, ∀ j, i < j → j < n → z (q - i + j) = 0 := fun i hi j h1 h2 => by
    rw [show q - i + j = q + (j - i) by omega]; exact hq3 _ (by omega) (by omega)
  have hY0 := hY.ne_zero
  have cross : ∀ t < n, ∀ i < n - T, blk z n (p0 - t) ≠ blk z n (q - i) := by
    intro t ht i hi h
    have e : ∀ j < n, z (p0 - t + j) = z (q - i + j) := fun j hj => congrFun h ⟨j, hj⟩
    rcases le_or_gt T (n - t) with h1 | h1
    · obtain ⟨k, hk, hk'⟩ := hcon (n - t - T) (by omega)
      refine hk' ?_
      rw [← a2 t ht.le _ (by omega), e _ (by omega)]
      exact b2 i (by omega) _ (by omega) (by omega)
    · refine hY0 ?_
      rw [← a2 t ht.le 0 (by omega), e _ (by omega)]
      exact b2 i (by omega) _ (by omega) (by omega)
  have hinj : Set.InjOn (fun e => blk z n (start e)) (I : Set _) := by
    rintro (t | i) he (t' | i') he' h
    · have h1 := mem_range.1 (inl_mem_disjSum.1 (mem_coe.1 he))
      have h2 := mem_range.1 (inl_mem_disjSum.1 (mem_coe.1 he'))
      have e : ∀ j < n, z (p0 - t + j) = z (p0 - t' + j) := fun j hj => congrFun h ⟨j, hj⟩
      rcases lt_trichotomy t t' with h3 | h3 | h3
      · refine absurd ?_ hY0
        rw [← a2 t h1.le 0 (by omega), e _ (by omega)]; exact a1 t' h2.le _ (by omega)
      · rw [h3]
      · refine absurd ?_ hY0
        rw [← a2 t' h2.le 0 (by omega), ← e _ (by omega)]; exact a1 t h1.le _ (by omega)
    · exact absurd h (cross t (mem_range.1 (inl_mem_disjSum.1 (mem_coe.1 he))) i'
        (mem_range.1 (inr_mem_disjSum.1 (mem_coe.1 he'))))
    · exact absurd h.symm (cross t' (mem_range.1 (inl_mem_disjSum.1 (mem_coe.1 he'))) i
        (mem_range.1 (inr_mem_disjSum.1 (mem_coe.1 he))))
    · have h1 := mem_range.1 (inr_mem_disjSum.1 (mem_coe.1 he))
      have h2 := mem_range.1 (inr_mem_disjSum.1 (mem_coe.1 he'))
      have e : ∀ j < n, z (q - i + j) = z (q - i' + j) := fun j hj => congrFun h ⟨j, hj⟩
      rcases lt_trichotomy i i' with h3 | h3 | h3
      · exact absurd ((e i' (by omega)).symm.trans (b2 i (by omega) i' h3 (by omega)))
          (b1 i' (by omega))
      · rw [h3]
      · exact absurd ((e i (by omega)).trans (b2 i' (by omega) i h3 (by omega))) (b1 i (by omega))
  have h1 := le_bc (H.finite n) start hinj
  have h2 := H.low n
  rw [hI, card_disjSum, card_range, card_range] at h1
  omega

/-- The limit is a finite word followed by zeros. -/
theorem Word.lim_zero (H : Word z C) {Y : ℕ → ℤ} (hY : IsLim z Y) :
    ∃ l, Y l ≠ 0 ∧ ∀ k, l < k → Y k = 0 := by
  classical
  have hY0 := hY.ne_zero
  by_cases hinf : ∃ N, ∀ k, N < k → Y k = 0
  · obtain ⟨N, hN⟩ := hinf
    refine ⟨Nat.findGreatest (fun k => Y k ≠ 0) N,
      Nat.findGreatest_spec (P := fun k => Y k ≠ 0) (Nat.zero_le N) hY0, fun k hk => ?_⟩
    rcases le_or_gt k N with h | h
    · by_contra h1
      exact Nat.findGreatest_is_greatest (P := fun k => Y k ≠ 0) hk h h1
    · exact hN k h
  exfalso
  push Not at hinf
  -- first long run
  have hex : ∀ T, ∃ u, ∀ k < T, Y (u + k) = 0 := fun T => by
    obtain ⟨u, _, h⟩ := H.run_lim hY (Nat.lt_succ_self (2 * T + 2 * C)); exact ⟨u, h⟩
  have hu : ∀ T, Nat.find (hex T) ≤ T + 2 * C + 1 := fun T => by
    obtain ⟨u, h1, h2⟩ := H.run_lim hY (Nat.lt_succ_self (2 * T + 2 * C))
    exact (Nat.find_min' (hex T) h2).trans (by omega)
  have key : ∀ T, Nat.find (hex T) ≤ 2 * C + 2 := by
    intro T
    set u := Nat.find (hex T) with hudef
    have h1 := Nat.find_spec (hex T)
    have hex2 : ∃ k, Y (u + k) ≠ 0 := by
      obtain ⟨k, hk1, hk2⟩ := hinf u
      exact ⟨k - u, by rwa [Nat.add_sub_cancel' hk1.le]⟩
    set M := Nat.find hex2 with hM
    have h2 : Y (u + M) ≠ 0 := Nat.find_spec hex2
    have h3 : T ≤ M := by
      by_contra h; exact h2 (h1 _ (by omega))
    have h4 := Nat.find_spec (hex (M + 1))
    have h5 := hu (M + 1)
    set u' := Nat.find (hex (M + 1))
    have h6 : u ≤ u' := Nat.find_min' (hex T) fun k hk => h4 k (by omega)
    have h7 : u + M < u' := by
      by_contra h
      refine h2 ?_
      have := h4 (u + M - u') (by omega)
      rwa [Nat.add_sub_cancel' (by omega)] at this
    omega
  -- a run longer than the distance to a nonzero letter behind all starts
  obtain ⟨k, hk1, hk2⟩ := hinf (2 * C + 2)
  have h1 := key (k + 1)
  refine hk2 ?_
  have := Nat.find_spec (hex (k + 1)) (k - Nat.find (hex (k + 1))) (by omega)
  rwa [Nat.add_sub_cancel' (by omega)] at this

/-- A copy of the word `Y 0 … Y l` at `p` followed by exactly `h` zeros. -/
def Copy (z Y : ℕ → ℤ) (l p h : ℕ) : Prop :=
  (∀ k < l + 1 + h, z (p + k) = Y k) ∧ z (p + (l + 1 + h)) ≠ 0

theorem Word.exists_copy (H : Word z C) {Y : ℕ → ℤ} (hY : IsLim z Y) {l : ℕ}
    (hl2 : ∀ k, l < k → Y k = 0) (n : ℕ) {p : ℕ}
    (hp : PreL z (2 * (l + 1 + n) + 2 * C + 1) p) : ∃ h, n ≤ h ∧ Copy z Y l p h := by
  classical
  have h1 := H.follow hY (l + 1 + n) hp
  have hex : ∃ h, z (p + (l + 1 + h)) ≠ 0 := by
    obtain ⟨i, hi1, hi2⟩ := H.inf (p + (l + 1))
    exact ⟨i - (p + (l + 1)), by rwa [← add_assoc, Nat.add_sub_cancel' hi1]⟩
  refine ⟨Nat.find hex, ?_, fun k hk => ?_, Nat.find_spec hex⟩
  · by_contra h
    refine Nat.find_spec hex ?_
    rw [h1 _ (by omega), hl2 _ (by omega)]
  · rcases le_or_gt (l + 1) k with h | h
    · have := Nat.find_min hex (by omega : k - (l + 1) < Nat.find hex)
      rw [not_not, Nat.add_sub_cancel' h] at this
      rw [this, hl2 _ (by omega)]
    · exact h1 k (by omega)

/-- Many copies with different numbers of zeros behind them. -/
theorem Word.exists_copies (H : Word z C) {Y : ℕ → ℤ} (hY : IsLim z Y) {l : ℕ}
    (hl2 : ∀ k, l < k → Y k = 0) (D : ℕ) : ∃ (S : Finset ℕ) (B : ℕ), #S = D ∧ ∀ h ∈ S, h < B ∧
      ∃ p, z p ≠ 0 ∧ Copy z Y l p h := by
  classical
  induction D with
  | zero => exact ⟨∅, 0, rfl, by simp⟩
  | succ D ih =>
    obtain ⟨S, B, hS, h⟩ := ih
    obtain ⟨p, hp⟩ := H.exists_pre (2 * (l + 1 + B) + 2 * C + 1)
    obtain ⟨h', h1, h2⟩ := H.exists_copy hY hl2 B hp
    refine ⟨insert h' S, h' + 1, ?_, ?_⟩
    · rw [card_insert_of_notMem, hS]
      intro hm; have := (h _ hm).1; omega
    · intro e he
      rcases mem_insert.1 he with rfl | he
      · exact ⟨by omega, p, hp.2.1, h2⟩
      · obtain ⟨h3, h4⟩ := h e he
        exact ⟨by omega, h4⟩

/-- After a long zero run there is a copy, and the next zero run is longer. -/
theorem Word.grow (H : Word z C) {Y : ℕ → ℤ} (hY : IsLim z Y) {l : ℕ}
    (hl2 : ∀ k, l < k → Y k = 0) : ∃ L, ∀ G p, L ≤ G → PreL z G p → ∃ h, G < h ∧ Copy z Y l p h := by
  classical
  obtain ⟨S, B, hS, hB⟩ := H.exists_copies hY hl2 (l + 1 + C)
  refine ⟨2 * (l + 1 + B) + 2 * C + 1, fun G p hG hp => ?_⟩
  obtain ⟨h, h1, h2⟩ := H.exists_copy hY hl2 B (hp.mono hG)
  refine ⟨h, ?_, h2⟩
  have hinj : Function.Injective fun t : ℕ => (t, l + 1 + h) := fun _ _ e => (Prod.mk.inj e).1
  have hinj2 : Function.Injective fun h' : ℕ => (0, l + 1 + h') := fun _ _ e => by
    have := (Prod.mk.inj e).2; omega
  have := H.count hY (G + l + 1 + h + 1)
    ((range (G + 1)).image (fun t => (t, l + 1 + h)) ∪ S.image fun h' => (0, l + 1 + h')) (by
    intro e he
    rcases mem_union.1 he with he | he
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 he
      have ht := mem_range.1 ht
      refine ⟨by show t + (l + 1 + h) < _; omega, p, hp.mono (by show t ≤ G; omega), h2.1, ?_⟩
      rw [hl2 _ (by show l < l + 1 + h; omega)]; exact h2.2
    · obtain ⟨h', hh', rfl⟩ := mem_image.1 he
      obtain ⟨c1, p', c2, c3⟩ := hB h' hh'
      refine ⟨by show 0 + (l + 1 + h') < _; omega, p',
        ⟨Nat.zero_le _, c2, fun q h3 h4 => by simp at h3; omega⟩, c3.1, ?_⟩
      rw [hl2 _ (by show l < l + 1 + h'; omega)]; exact c3.2)
  rw [card_union_of_disjoint, card_image_of_injective _ hinj, card_image_of_injective _ hinj2,
    card_range, hS] at this
  · omega
  · rw [disjoint_left]
    intro e he he'
    obtain ⟨t, ht, rfl⟩ := mem_image.1 he
    obtain ⟨h', hh', h3⟩ := mem_image.1 he'
    have := (Prod.mk.inj h3).2
    have := (hB h' hh').1
    omega

/-- The word lemma. A tail of `z` consists of copies of the word `w 0 … w l`, which starts and ends
with a nonzero letter, at the positions `s i`, and zeros elsewhere. The positions `s i + l + 1`
directly behind the copies, which are the end positions counted from one, satisfy display (3). -/
theorem Word.structure (H : Word z C) : ∃ (l : ℕ) (w : ℕ → ℤ) (s : ℕ → ℕ), w 0 ≠ 0 ∧ w l ≠ 0 ∧
    (∀ i, s i + l < s (i + 1)) ∧ (∀ i, ∀ k ≤ l, z (s i + k) = w k) ∧
    (∀ i q, s i + l < q → q < s (i + 1) → z q = 0) ∧
    ∀ B : ℕ, ∀ᶠ i in atTop, 2 * (s i + l + 1) + B ≤ s (i + 1) + l + 1 := by
  classical
  obtain ⟨Y, hY⟩ := H.exists_lim
  obtain ⟨l, hl1, hl2⟩ := H.lim_zero hY
  obtain ⟨L, hL⟩ := H.grow hY hl2
  obtain ⟨p0, hp0⟩ := H.exists_pre L
  have hstep : ∀ c : {c : ℕ × ℕ // L ≤ c.1 ∧ PreL z c.1 c.2}, ∃ c' : {c : ℕ × ℕ // L ≤ c.1 ∧
      PreL z c.1 c.2}, c.1.1 < c'.1.1 ∧ Copy z Y l c.1.2 c'.1.1 ∧
        c'.1.2 = c.1.2 + (l + 1 + c'.1.1) := by
    rintro ⟨⟨G, p⟩, h1, h2⟩
    obtain ⟨h, h3, h4⟩ := hL G p h1 h2
    refine ⟨⟨(h, p + (l + 1 + h)), by show L ≤ h; have : L ≤ G := h1; omega, ?_⟩, h3, h4, rfl⟩
    refine ⟨by show h ≤ p + (l + 1 + h); omega, h4.2, fun q hq1 hq2 => ?_⟩
    have hq1 : p + (l + 1 + h) ≤ q + h := hq1
    have hq2 : q < p + (l + 1 + h) := hq2
    have := h4.1 (q - p) (by omega)
    rw [Nat.add_sub_cancel' (by omega)] at this
    rw [this, hl2 _ (by omega)]
  choose nx hn1 hn2 hn3 using hstep
  let st : ℕ → {c : ℕ × ℕ // L ≤ c.1 ∧ PreL z c.1 c.2} := fun n =>
    Nat.rec ⟨(L, p0), le_rfl, hp0⟩ (fun _ c => nx c) n
  set G : ℕ → ℕ := fun i => (st i).1.1
  set s : ℕ → ℕ := fun i => (st i).1.2
  have g1 : ∀ i, G i < G (i + 1) := fun i => hn1 (st i)
  have g2 : ∀ i, Copy z Y l (s i) (G (i + 1)) := fun i => hn2 (st i)
  have g3 : ∀ i, s (i + 1) = s i + (l + 1 + G (i + 1)) := fun i => hn3 (st i)
  have g4 : ∀ i, PreL z (G i) (s i) := fun i => (st i).2.2
  have g5 : StrictMono G := strictMono_nat_of_lt_succ g1
  have sum1 : ∀ j, ∑ i ∈ range (j + 1), (G i + 1) + s 0 + j * l = s j + G 0 + 1 := by
    intro j
    induction j with
    | zero => simp; ring
    | succ j ih => rw [sum_range_succ, g3 j]; linarith
  have quad : ∀ j, j * j ≤ 2 * s j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := g3 j
      have h1 : j + 1 ≤ G (j + 1) := g5.id_le (j + 1)
      have h2 : (j + 1) * (j + 1) = j * j + 2 * j + 1 := by ring
      omega
  -- the final count
  have cnt : ∀ j, 2 * s (j + 1) + s j ≤ s (j + 2) + 2 * s 0 + 2 * ((j + 1) * l) + 2 * C + 1 := by
    intro j
    have hdis : ((range (j + 1 + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint fun i =>
        (range (G i + 1)).image fun t => (t, l + 1 + G (i + 1)) := by
      intro i _ i' _ hne
      rw [Function.onFun, disjoint_left]
      intro e he he'
      obtain ⟨t, _, rfl⟩ := mem_image.1 he
      obtain ⟨t', _, h3⟩ := mem_image.1 he'
      have := (Prod.mk.inj h3).2
      have := g5.injective (a₁ := i' + 1) (a₂ := i + 1) (by omega)
      omega
    have := H.count hY (G (j + 1) + l + 1 + G (j + 2) + 1) ((range (j + 1 + 1)).biUnion fun i =>
        (range (G i + 1)).image fun t => (t, l + 1 + G (i + 1))) (by
      intro e he
      obtain ⟨i, hi, he⟩ := mem_biUnion.1 he
      obtain ⟨t, ht, rfl⟩ := mem_image.1 he
      have hi := mem_range.1 hi
      have ht := mem_range.1 ht
      have h1 := g5.monotone (by omega : i ≤ j + 1)
      have h2 := g5.monotone (by omega : i + 1 ≤ j + 2)
      refine ⟨by show t + (l + 1 + G (i + 1)) < _; omega, s i,
        (g4 i).mono (by show t ≤ G i; omega), (g2 i).1, ?_⟩
      rw [hl2 _ (by show l < l + 1 + G (i + 1); omega)]; exact (g2 i).2)
    rw [card_biUnion hdis] at this
    have hc : ∀ i, #((range (G i + 1)).image fun t => (t, l + 1 + G (i + 1))) = G i + 1 := fun i => by
      rw [card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).1), card_range]
    simp only [hc] at this
    have h1 := sum1 (j + 1)
    have h2 := g3 j
    have h3 := g3 (j + 1)
    have h3 : s (j + 2) = s (j + 1) + (l + 1 + G (j + 2)) := h3
    omega
  refine ⟨l, Y, s, hY.ne_zero, hl1, fun i => by rw [g3 i]; omega, fun i k hk =>
    (g2 i).1 k (by omega), fun i q h1 h2 => ?_, fun B => ?_⟩
  · rw [g3 i] at h2
    have := (g2 i).1 (q - s i) (by omega)
    rw [Nat.add_sub_cancel' (by omega)] at this
    rw [this, hl2 _ (by omega)]
  · set K := 2 * s 0 + 2 * l + 2 * C + 1 + l + 1 + B
    filter_upwards [eventually_ge_atTop (4 * l + K + K + 1)] with i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i)
    have h1 := cnt j
    have h2 := quad j
    have h3 : j * l * 4 + 2 * K ≤ j * j := by
      have : j * (4 * l + K + K) ≤ j * j := Nat.mul_le_mul_left _ (by omega)
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0; omega
      · have : K ≤ j * K := Nat.le_mul_of_pos_left _ h0
        nlinarith
    have h4 : (j + 1) * l = j * l + l := by ring
    show 2 * (s (j + 1) + l + 1) + B ≤ s (j + 2) + l + 1
    omega

end QueffelecContinuedFractionNormal
