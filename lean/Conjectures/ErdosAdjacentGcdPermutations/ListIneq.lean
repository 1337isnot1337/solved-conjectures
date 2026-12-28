import Conjectures.ErdosAdjacentGcdPermutations.Weights
import Mathlib.Data.List.Chain
import Mathlib.Data.List.TakeWhile

/-!
# The finite inequality of Appendix A.1

For a list of distinct positive integers with smallest adjacent gcd `d` the sum of `d / b` over
the entries `b` is at most `13 / 24` times one more than the length.
-/

namespace ErdosAdjacentGcdPermutations

/-- The smallest adjacent gcd of a list, or its only entry if it has length one. -/
def blockGcd : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | [x, y] => Nat.gcd x y
  | x :: y :: z :: l => min (Nat.gcd x y) (blockGcd (y :: z :: l))

/-- The weight of an entry. -/
noncomputable def wt (d a : ℕ) : ℝ := (d : ℝ) / a

/-- Total weight of a list. -/
noncomputable def wsum (d : ℕ) (l : List ℕ) : ℝ := (l.map (wt d)).sum

/-- Amount charged at the peak `b` to the side with neighbour `o`. -/
noncomputable def tau (d b : ℕ) (o : Option ℕ) : ℝ := tt (wt d b) (o.elim 0 (· / b))

/-- Consecutive entries have gcd at least `d`. -/
abbrev Lk (d : ℕ) (l : List ℕ) : Prop := l.IsChain fun a b => d ≤ Nat.gcd a b

/-- Lists of distinct entries that are at least `d`, with adjacent gcds at least `d`. -/
structure Good (d : ℕ) (l : List ℕ) : Prop where
  chain : Lk d l
  nodup : l.Nodup
  ge : ∀ b ∈ l, d ≤ b

@[simp] lemma wsum_nil (d : ℕ) : wsum d [] = 0 := rfl

@[simp] lemma wsum_cons (d a : ℕ) (l : List ℕ) : wsum d (a :: l) = wt d a + wsum d l := by
  simp [wsum]

lemma wsum_append (d : ℕ) (l l' : List ℕ) : wsum d (l ++ l') = wsum d l + wsum d l' := by
  simp [wsum]

lemma Good.left {d : ℕ} {l l' : List ℕ} (h : Good d (l ++ l')) : Good d l :=
  ⟨(List.isChain_append.1 h.chain).1, (List.nodup_append.1 h.nodup).1,
    fun b hb => h.ge b (List.mem_append_left _ hb)⟩

lemma Good.right {d : ℕ} {l l' : List ℕ} (h : Good d (l ++ l')) : Good d l' :=
  ⟨(List.isChain_append.1 h.chain).2.1, (List.nodup_append.1 h.nodup).2.1,
    fun b hb => h.ge b (List.mem_append_right _ hb)⟩

lemma Good.reverse {d : ℕ} {l : List ℕ} (h : Good d l) : Good d l.reverse := by
  refine ⟨?_, List.nodup_reverse.2 h.nodup, fun b hb => h.ge b (List.mem_reverse.1 hb)⟩
  rw [Lk, List.isChain_reverse]
  exact h.chain.imp fun a b hab => by
    rw [Nat.gcd_comm]
    exact hab

lemma Good.adj {d a b : ℕ} {l : List ℕ} (h : Good d (a :: b :: l)) : d ≤ Nat.gcd a b ∧ a ≠ b := by
  refine ⟨(List.isChain_cons_cons.1 h.chain).1, ?_⟩
  have := (List.nodup_cons.1 h.nodup).1
  rintro rfl
  exact this List.mem_cons_self

section

variable {d : ℕ}

lemma wt_le_one {a : ℕ} (hd : 0 < d) (h : d ≤ a) : wt d a ≤ 1 := by
  have : (0 : ℝ) < a := by exact_mod_cast hd.trans_le h
  exact (div_le_one this).2 (by exact_mod_cast h)

lemma wt_pos {a : ℕ} (hd : 0 < d) (h : d ≤ a) : 0 < wt d a := by
  have h1 : (0 : ℝ) < a := by exact_mod_cast hd.trans_le h
  have h2 : (0 : ℝ) < d := by exact_mod_cast hd
  exact div_pos h2 h1

lemma wt_half {a : ℕ} (hd : 0 < d) (h : 2 * d ≤ a) : wt d a ≤ 1 / 2 := by
  have : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  rw [wt, div_le_div_iff₀ this (by norm_num)]
  exact_mod_cast (by omega : d * 2 ≤ 1 * a)

lemma wt_mul {a n : ℕ} (hn : 0 < n) : wt d a = n * wt d (n * a) := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [wt, wt]
  push_cast
  rw [mul_div_assoc', mul_div_mul_left _ _ this]

lemma wt_inj {a b : ℕ} (hd : 0 < d) (ha : d ≤ a) (hb : d ≤ b) (h : wt d a = wt d b) : a = b := by
  have h1 : (0 : ℝ) < a := by exact_mod_cast hd.trans_le ha
  have h2 : (0 : ℝ) < b := by exact_mod_cast hd.trans_le hb
  have h3 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [wt, wt, div_eq_div_iff h1.ne' h2.ne'] at h
  exact_mod_cast (mul_left_cancel₀ h3 h).symm

lemma pair_sum {a b : ℕ} (hd : 0 < d) {l : List ℕ} (h : Good d (a :: b :: l)) (ha : 2 * d ≤ a)
    (hb : 2 * d ≤ b) : wt d a + wt d b ≤ 5 / 6 := by
  obtain ⟨p, q, hpq⟩ := exists_lnk (by omega) (by omega) h.adj.2 h.adj.1
  exact two_sum hpq (wt_half hd ha) (wt_half hd hb)

lemma triple_sum {a b c : ℕ} (hd : 0 < d) {l : List ℕ} (h : Good d (a :: b :: c :: l))
    (ha : 2 * d ≤ a) (hb : 2 * d ≤ b) (hc : 2 * d ≤ c) : wt d a + wt d b + wt d c ≤ 7 / 6 := by
  have h' : Good d (b :: c :: l) := Good.right (l := [a]) h
  obtain ⟨p, q, hpq⟩ := exists_lnk (by omega) (by omega) h.adj.2 h.adj.1
  obtain ⟨r, t, hrt⟩ := exists_lnk (by omega) (by omega) h'.adj.2 h'.adj.1
  refine three_sum hpq hrt (fun he => ?_) (wt_pos hd (by omega)) (wt_half hd ha) (wt_half hd hb)
    (wt_half hd hc)
  have := wt_inj hd (by omega) (by omega) he
  subst this
  exact (List.nodup_cons.1 h.nodup).1 (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Pairing consecutive nonpeaks. -/
lemma nonpeak_sum (hd : 0 < d) : ∀ (n : ℕ) (u : List ℕ), u.length = n → Good d u →
    (∀ b ∈ u, 2 * d ≤ b) → wsum d u ≤ 5 / 12 * n + (n % 2 : ℕ) / 12
  | 0, u, hn, _, _ => by
    rw [List.length_eq_zero_iff.1 hn]
    simp
  | 1, u, hn, _, hu => by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hn
    have := wt_half hd (hu a (by simp))
    norm_num
    linarith
  | n + 2, u, hn, h, hu => by
    match u, hn with
    | a :: b :: l, hn =>
      have h1 := pair_sum hd h (hu a (by simp)) (hu b (by simp))
      have h2 := nonpeak_sum hd n l (by simpa using hn) (Good.right (l := [a, b]) h)
        fun c hc => hu c (by simp [hc])
      rw [Nat.add_mod_right]
      push_cast
      simp only [wsum_cons]
      linarith

lemma nonpeak_half (hd : 0 < d) (u : List ℕ) (hu : ∀ b ∈ u, 2 * d ≤ b) :
    wsum d u ≤ u.length / 2 := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have h1 := wt_half hd (hu a (by simp))
    have h2 := ih fun b hb => hu b (by simp [hb])
    rw [wsum_cons, List.length_cons]
    push_cast
    linarith

lemma tau_half (hd : 0 < d) {b : ℕ} (hb : d ≤ b) (o : Option ℕ) :
    wt d b / 2 + tau d b o ≤ 1 / 2 := tt_half (wt_le_one hd hb) _

/-- A tail: one peak followed by nonpeaks only. -/
lemma tail_bound (hd : 0 < d) {x : ℕ} (hx : d ≤ x) (o : Option ℕ) (u : List ℕ)
    (hu : ∀ b ∈ u, 2 * d ≤ b) :
    wt d x / 2 + tau d x o + wsum d u ≤ 13 / 24 * (u.length + 1) := by
  have h1 := tau_half hd hx o
  have h2 := nonpeak_half hd u hu
  have h3 : (0 : ℝ) ≤ u.length := Nat.cast_nonneg _
  linarith

/-- A gap between consecutive peaks `x` and `y`. -/
lemma gap_bound (hd : 0 < d) {x y : ℕ} {u : List ℕ} (h : Good d (x :: (u ++ [y])))
    (hx : x < 2 * d) (hy : y < 2 * d) (hu : ∀ b ∈ u, 2 * d ≤ b) (hu0 : u ≠ []) :
    wt d x / 2 + tau d x u.head? + wsum d u + (wt d y / 2 + tau d y u.getLast?) ≤
      13 / 24 * (u.length + 1) := by
  have hdx : d ≤ x := h.ge x (by simp)
  have hdy : d ≤ y := h.ge y (by simp)
  have h1 := tau_half hd hdx u.head?
  have h2 := tau_half hd hdy u.getLast?
  have hxy : x ≠ y := by
    rintro rfl
    exact (List.nodup_cons.1 h.nodup).1 (by simp)
  match u, hu0 with
  | [U], _ =>
    have hU := hu U (by simp)
    have a1 := h.adj
    have a2 := (Good.right (l := [x]) h).adj
    obtain ⟨m, hm, e1⟩ := peak_mult (by omega) (by omega) a1.2 a1.1 hx
    obtain ⟨n, hn, e2⟩ := peak_mult (by omega) (by omega) a2.2.symm (Nat.gcd_comm U y ▸ a2.1) hy
    have hmn : m ≠ n := by
      rintro rfl
      exact hxy (Nat.eq_of_mul_eq_mul_left (by omega) (e1.symm.trans e2))
    have e3 : wt d x = m * wt d U := by rw [e1]; exact wt_mul (by omega)
    have e4 : wt d y = n * wt d U := by rw [e2]; exact wt_mul (by omega)
    have := gap_one hm hn hmn (wt_pos hd (by omega : d ≤ U)) e3 e4 (wt_le_one hd hdx)
      (wt_le_one hd hdy)
    have t1 : tau d x (some U) = tt (wt d x) m := by
      rw [tau, Option.elim_some, e1, Nat.mul_div_cancel _ (by omega)]
    have t2 : tau d y (some U) = tt (wt d y) n := by
      rw [tau, Option.elim_some, e2, Nat.mul_div_cancel _ (by omega)]
    simp only [List.head?_cons, List.getLast?_singleton, t1, t2, wsum_cons, wsum_nil,
      List.length_singleton]
    push_cast
    linarith
  | [U, V], _ =>
    have hU := hu U (by simp)
    have hV := hu V (by simp)
    have h' : Good d (U :: V :: [y]) := Good.right (l := [x]) h
    have a1 := h.adj
    have a2 := (Good.right (l := [x, U]) h).adj
    obtain ⟨m, hm, e1⟩ := peak_mult (by omega) (by omega) a1.2 a1.1 hx
    obtain ⟨n, hn, e2⟩ := peak_mult (by omega) (by omega) a2.2.symm (Nat.gcd_comm V y ▸ a2.1) hy
    obtain ⟨p, q, hpq⟩ := exists_lnk (by omega) (by omega) h'.adj.2 h'.adj.1
    have e3 : wt d x = m * wt d U := by rw [e1]; exact wt_mul (by omega)
    have e4 : wt d y = n * wt d V := by rw [e2]; exact wt_mul (by omega)
    have := gap_two hpq hm hn (wt_pos hd (by omega : d ≤ U)) (wt_pos hd (by omega : d ≤ V))
      (wt_half hd hU) (wt_half hd hV) e3 e4 (wt_le_one hd hdx) (wt_le_one hd hdy)
      fun he => hxy (wt_inj hd hdx hdy he)
    have t1 : tau d x (some U) = tt (wt d x) m := by
      rw [tau, Option.elim_some, e1, Nat.mul_div_cancel _ (by omega)]
    have t2 : tau d y (some V) = tt (wt d y) n := by
      rw [tau, Option.elim_some, e2, Nat.mul_div_cancel _ (by omega)]
    have t3 : [U, V].getLast? = some V := rfl
    simp only [List.head?_cons, t3, t1, t2, wsum_cons, wsum_nil, List.length_cons, List.length_nil]
    push_cast
    unfold wt at *
    linarith
  | [U, V, Y], _ =>
    have h' : Good d (U :: V :: Y :: [y]) := Good.right (l := [x]) h
    have h3 := triple_sum hd h' (hu U (by simp)) (hu V (by simp)) (hu Y (by simp))
    simp only [wsum_cons, wsum_nil, List.length_cons, List.length_nil] at *
    push_cast
    linarith
  | a :: b :: c :: e :: u, _ =>
    have h' : Good d (a :: b :: c :: e :: u) := (Good.right (l := [x]) h).left
    have h3 := nonpeak_sum hd _ _ rfl h' hu
    set k := (a :: b :: c :: e :: u).length with hk
    have h4 : 4 ≤ k := by simp [hk]
    have h5 : (4 : ℝ) ≤ k := by exact_mod_cast h4
    rcases Nat.mod_two_eq_zero_or_one k with h6 | h6
    · rw [h6] at h3
      push_cast at h3
      linarith
    · have h7 : (5 : ℝ) ≤ k := by exact_mod_cast (by omega : 5 ≤ k)
      rw [h6] at h3
      push_cast at h3
      linarith

/-- A list splits at its first peak. -/
lemma split_peak (d : ℕ) (l : List ℕ) : ∃ u rest, l = u ++ rest ∧ (∀ b ∈ u, 2 * d ≤ b) ∧
    (rest = [] ∨ ∃ y l', rest = y :: l' ∧ y < 2 * d) := by
  induction l with
  | nil => exact ⟨[], [], rfl, by simp, Or.inl rfl⟩
  | cons a l ih =>
    by_cases ha : a < 2 * d
    · exact ⟨[], a :: l, rfl, by simp, Or.inr ⟨a, l, rfl, ha⟩⟩
    · obtain ⟨u, rest, rfl, hu, hr⟩ := ih
      refine ⟨a :: u, rest, rfl, fun b hb => ?_, hr⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · omega
      · exact hu b hb

/-- The two sides of a peak are not both undercharged, since its neighbours differ. -/
lemma tau_add {y : ℕ} {u l : List ℕ} (h : Good d (u ++ y :: l)) (hy : y < 2 * d) :
    0 ≤ tau d y u.getLast? + tau d y l.head? := by
  have hdy : d ≤ y := h.ge y (by simp)
  refine tt_add ?_
  rintro ⟨h1, h2⟩
  rcases u.eq_nil_or_concat with rfl | ⟨u', U, hU⟩
  · simp at h2
  · rw [List.concat_eq_append] at hU
    subst hU
    match l with
    | [] => rw [h1] at h2; simp at h2
    | V :: l =>
      rw [List.append_assoc] at h
      have h3 : Good d (U :: y :: V :: l) := h.right
      have a1 := h3.adj
      have a2 := (Good.right (l := [U]) h3).adj
      obtain ⟨m, -, e1⟩ := peak_mult (by omega) (by have := h3.ge U (by simp); omega)
        a1.2.symm (Nat.gcd_comm U y ▸ a1.1) hy
      obtain ⟨n, -, e2⟩ := peak_mult (by omega) (by have := h3.ge V (by simp); omega) a2.2 a2.1 hy
      simp only [List.getLast?_concat, List.head?_cons, Option.elim_some] at h1
      rw [e1, e2, Nat.mul_div_cancel _ (by omega), Nat.mul_div_cancel _ (by omega)] at h1
      subst h1
      exact (List.nodup_cons.1 h3.nodup).1 (by simp [e1, e2])

/-- The part of a list from a peak `x` on, charging half of `x`. -/
lemma from_peak (hd : 0 < d) : ∀ (n : ℕ) (l : List ℕ) (x : ℕ), l.length ≤ n → x < 2 * d →
    Good d (x :: l) → wt d x / 2 + tau d x l.head? + wsum d l ≤ 13 / 24 * (l.length + 1) := by
  intro n
  induction n with
  | zero =>
    intro l x hl _ h
    rw [List.length_eq_zero_iff.1 (by omega : l.length = 0)]
    exact tail_bound hd (h.ge x (by simp)) none [] (by simp)
  | succ n ih =>
    intro l x hl hx h
    obtain ⟨u, rest, rfl, hu, rfl | ⟨y, l', rfl, hy⟩⟩ := split_peak d l
    · rw [List.append_nil] at h ⊢
      exact tail_bound hd (h.ge x (by simp)) _ u hu
    · have hu0 : u ≠ [] := by
        rintro rfl
        have a1 := h.adj
        have h1 : d ≤ y := h.ge y (by simp)
        obtain ⟨m, hm, e⟩ := peak_mult (by have := h.ge x (by simp); omega) (by omega) a1.2 a1.1 hx
        have h2 : d ≤ x := h.ge x (by simp)
        have : 2 * x ≤ m * x := Nat.mul_le_mul_right _ hm
        omega
      have hg : Good d ((x :: (u ++ [y])) ++ l') := by simpa using h
      have h1 := gap_bound hd hg.left hx hy hu hu0
      have h2 := ih l' y (by simp at hl; omega) hy (Good.right (l := x :: u) h)
      have h3 := tau_add (Good.right (l := [x]) h) hy
      have h4 : (u ++ y :: l').head? = u.head? := by
        cases u with
        | nil => exact absurd rfl hu0
        | cons a u => rfl
      rw [h4, wsum_append, wsum_cons, List.length_append, List.length_cons]
      push_cast
      linarith

/-- **Finite inequality**, with the smallest adjacent gcd replaced by any lower bound `d`. -/
theorem good_sum (hd : 0 < d) (l : List ℕ) (h : Good d l) :
    wsum d l ≤ 13 / 24 * (l.length + 1) := by
  obtain ⟨u, rest, rfl, hu, rfl | ⟨y, l', rfl, hy⟩⟩ := split_peak d l
  · rw [List.append_nil]
    have h1 := nonpeak_half hd u hu
    have h2 : (0 : ℝ) ≤ u.length := Nat.cast_nonneg _
    linarith
  · have h1 := tail_bound hd (h.ge y (by simp)) u.getLast? u hu
    have h2 := from_peak hd _ l' y le_rfl hy h.right
    have h3 := tau_add h hy
    rw [wsum_append, wsum_cons, List.length_append, List.length_cons]
    push_cast
    linarith

end

lemma blockGcd_cons {x y : ℕ} {l : List ℕ} (hy : 0 < y) :
    blockGcd (x :: y :: l) = min (Nat.gcd x y) (blockGcd (y :: l)) := by
  cases l with
  | nil => exact (min_eq_left (Nat.le_of_dvd hy (Nat.gcd_dvd_right x y))).symm
  | cons z l => rfl

/-- A positive list is linked at level `d` and bounded below by `d` exactly when
`d ≤ blockGcd l`. -/
lemma le_blockGcd {d : ℕ} : ∀ {l : List ℕ}, l ≠ [] → (∀ b ∈ l, 0 < b) →
    (d ≤ blockGcd l ↔ Lk d l ∧ ∀ b ∈ l, d ≤ b)
  | [x], _, _ => by simp [blockGcd]
  | x :: y :: l, _, h => by
    have hx := h x (by simp)
    have hy := h y (by simp)
    rw [blockGcd_cons hy, le_min_iff, le_blockGcd (l := y :: l) (by simp)
      fun b hb => h b (List.mem_cons_of_mem _ hb), Lk, Lk, List.isChain_cons_cons]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h1.trans (Nat.le_of_dvd hx (Nat.gcd_dvd_left _ _))
      · exact h3 b hb
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun b hb => h3 b (List.mem_cons_of_mem _ hb)⟩

lemma blockGcd_pos : ∀ {l : List ℕ}, l ≠ [] → (∀ b ∈ l, 0 < b) → 0 < blockGcd l
  | [x], _, h => h x (by simp)
  | x :: y :: l, _, h => by
    rw [blockGcd_cons (h y (by simp))]
    exact lt_min (Nat.gcd_pos_of_pos_left _ (h x (by simp)))
      (blockGcd_pos (l := y :: l) (by simp) fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- **Appendix A.1.**  For a nonempty list of distinct positive integers `b` with smallest
adjacent gcd `d`, or `d` the only entry, the sum of `d / b` is at most `13 / 24 * (length + 1)`. -/
theorem finite_inequality (l : List ℕ) (hl : l ≠ []) (hpos : ∀ b ∈ l, 0 < b) (hnd : l.Nodup) :
    (l.map fun b : ℕ => ((blockGcd l : ℕ) : ℝ) / (b : ℝ)).sum ≤ 13 / 24 * (l.length + 1) := by
  have h := (le_blockGcd (d := blockGcd l) hl hpos).1 le_rfl
  exact good_sum (blockGcd_pos hl hpos) l ⟨h.1, hnd, h.2⟩

end ErdosAdjacentGcdPermutations
