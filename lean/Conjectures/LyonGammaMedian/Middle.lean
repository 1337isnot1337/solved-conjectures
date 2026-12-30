import Conjectures.LyonGammaMedian.Tails
import Conjectures.LyonGammaMedian.Cert0
import Conjectures.LyonGammaMedian.Cert1
import Conjectures.LyonGammaMedian.Cert2
import Conjectures.LyonGammaMedian.Cert3
import Conjectures.LyonGammaMedian.Cert4
import Conjectures.LyonGammaMedian.Cert5
import Conjectures.LyonGammaMedian.Cert6
import Conjectures.LyonGammaMedian.Cert7
import Conjectures.LyonGammaMedian.Cert8

/-!
# The middle range `[1/10, 7]`: the criterion (7), the partition and the covering
-/

namespace LyonGammaMedian

open Real Set

/-- Criterion (7): certified brackets at `a < b < c` give `v'(x) < 1` on all of `[a, b]`. -/
theorem criterion {a b c la lb uc x : ℝ} (ha : 0 < a) (hbc : b < c)
    (hla : la < med a) (hlb : lb < med b) (huc : med c < uc)
    (h7 : (uc - lb) / (c - b) < exp (-(log 2) / a) + log 2 * la / b ^ 2)
    (hax : a ≤ x) (hxb : x ≤ b) : v' x < 1 := by
  have x0 : 0 < x := ha.trans_le hax
  have b0 : 0 < b := x0.trans_le hxb
  have c0 : 0 < c := b0.trans hbc
  have medmono : MonotoneOn med (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := med') (convex_Ioi 0)
      (fun t ht => (hasDerivAt_med ht).continuousAt.continuousWithinAt)
      (fun t ht => (hasDerivAt_med (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => (med'_pos (interior_subset ht)).le)
  have med'mono : MonotoneOn med' (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := med'') (convex_Ioi 0)
      (fun t ht => (hasDerivAt_med' ht).continuousAt.continuousWithinAt)
      (fun t ht => (hasDerivAt_med' (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => (med''_pos (interior_subset ht)).le)
  have secant : med' b ≤ (med c - med b) / (c - b) := by
    obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope med med' hbc
      (fun t ht => (hasDerivAt_med (b0.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => hasDerivAt_med (b0.trans ht.1))
    rw [← e]
    exact med'mono b0 (b0.trans ht.1 : 0 < t) ht.1.le
  have h1 : med' x < exp (-(log 2) / a) + log 2 * la / b ^ 2 := by
    refine lt_of_le_of_lt ((med'mono x0 b0 hxb).trans (secant.trans ?_)) h7
    exact div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hbc).le
  have l := log_pos (one_lt_two (α := ℝ))
  have h2 : exp (-(log 2) / a) ≤ exp (-(log 2) / x) := by
    refine exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left l.le ha hax
  have h3 : log 2 * la / b ^ 2 ≤ log 2 * med x / x ^ 2 := by
    have h4 : la ≤ med x := hla.le.trans (medmono ha x0 hax)
    exact div_le_div₀ (mul_nonneg l.le (med_pos x0).le)
      (mul_le_mul_of_nonneg_left h4 l.le) (pow_pos x0 2) (pow_le_pow_left₀ x0.le hxb 2)
  rw [v'_lt_one_iff]
  linarith

/-- The parameter `a_i = N_i / 10⁶` of a certificate entry. -/
noncomputable def par (e : Entry) : ℝ := (e.1:ℝ) / 1000000

lemma bracket {e : Entry} (h : nodeCheck e = true) :
    0 < par e ∧ (e.2.1:ℝ) / 1000000000000 < med (par e) ∧
      med (par e) < (e.2.2:ℝ) / 1000000000000 := by
  obtain ⟨N, L, U⟩ := e
  have s := nodeCheck_sound h
  unfold nodeCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have N0 : 0 < N := h.1.1.1.1.1.1.1.1
  have a0 : (0:ℝ) < (N:ℝ) / 1000000 := by
    have : (0:ℝ) < N := by exact_mod_cast N0
    positivity
  refine ⟨a0, ?_, ?_⟩
  · exact (lt_med_iff a0 (by positivity)).2 s.2.2.2.1
  · exact (med_lt_iff a0 (by positivity)).2 s.2.2.2.2

lemma triple {e f g : Entry} (ne : nodeCheck e = true) (nf : nodeCheck f = true)
    (ng : nodeCheck g = true) (t : tripleCheck e f g = true) {x : ℝ}
    (h1 : par e ≤ x) (h2 : x ≤ par f) : v' x < 1 := by
  have c := tripleCheck_sound t
  have be := bracket ne
  have bf := bracket nf
  have bg := bracket ng
  have fg : par f < par g := by
    unfold par
    exact div_lt_div_of_pos_right (by exact_mod_cast c.2.2.1) (by norm_num)
  refine criterion (la := (e.2.1:ℝ) / 1000000000000) (lb := (f.2.1:ℝ) / 1000000000000)
    (uc := (g.2.2:ℝ) / 1000000000000) be.1 fg be.2.1 bf.2.1 bg.2.2 ?_ h1 h2
  have := c.2.2.2
  unfold par
  linarith

/-- The first component of the last but one entry. -/
def penult : List Entry → ℕ
  | [] => 0
  | [_] => 0
  | [e, _] => e.1
  | _ :: f :: g :: l => penult (f :: g :: l)

lemma cover_aux (x : ℝ) : ∀ (l : List Entry) (e f g : Entry),
    (∀ y ∈ e :: f :: g :: l, nodeCheck y = true) → checkTriples (e :: f :: g :: l) = true →
    par e ≤ x → x ≤ (penult (e :: f :: g :: l) : ℝ) / 1000000 → v' x < 1
  | l, e, f, g, hn, ht, h1, h2 => by
    rw [checkTriples, Bool.and_eq_true] at ht
    rcases le_or_gt x (par f) with h | h
    · exact triple (hn e (by simp)) (hn f (by simp)) (hn g (by simp)) ht.1 h1 h
    · match l, hn, ht, h2 with
      | [], _, _, h2 => exact absurd h2 (not_le.2 h)
      | k :: l, hn, ht, h2 =>
        exact cover_aux x l f g k (fun y hy => hn y (List.mem_cons_of_mem _ hy)) ht.2 h.le h2

lemma cover {l : List Entry} (hc : checkChunk l = true) (h3 : 3 ≤ l.length) {x : ℝ}
    (h1 : ((l.headD (0, 0, 0)).1 : ℝ) / 1000000 ≤ x) (h2 : x ≤ (penult l : ℝ) / 1000000) :
    v' x < 1 := by
  rw [checkChunk, Bool.and_eq_true, List.all_eq_true] at hc
  match l, hc, h3, h1, h2 with
  | e :: f :: g :: l, hc, _, h1, h2 => exact cover_aux x l e f g hc.1 hc.2 h1 h2

/-! ### The partition -/

/-- The integer recurrence for the nodes. -/
def nextNode (N : ℕ) : ℕ := if N < 7000000 then min 7000000 (N + N / 1000) else N + N / 1000

/-- The certificate blocks, in order. -/
def chunks : List (List Entry) :=
  [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7,
    chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15,
    chunk16, chunk17, chunk18, chunk19, chunk20, chunk21, chunk22, chunk23,
    chunk24, chunk25, chunk26, chunk27, chunk28, chunk29, chunk30, chunk31,
    chunk32, chunk33, chunk34, chunk35, chunk36, chunk37, chunk38, chunk39,
    chunk40, chunk41, chunk42]

lemma chunks_ok : ∀ c ∈ chunks, checkChunk c = true :=
  List.forall_mem_cons.2 ⟨chunk0_ok, List.forall_mem_cons.2 ⟨chunk1_ok, List.forall_mem_cons.2
    ⟨chunk2_ok, List.forall_mem_cons.2 ⟨chunk3_ok, List.forall_mem_cons.2 ⟨chunk4_ok,
    List.forall_mem_cons.2 ⟨chunk5_ok, List.forall_mem_cons.2 ⟨chunk6_ok, List.forall_mem_cons.2
    ⟨chunk7_ok, List.forall_mem_cons.2 ⟨chunk8_ok, List.forall_mem_cons.2 ⟨chunk9_ok,
    List.forall_mem_cons.2 ⟨chunk10_ok, List.forall_mem_cons.2 ⟨chunk11_ok, List.forall_mem_cons.2
    ⟨chunk12_ok, List.forall_mem_cons.2 ⟨chunk13_ok, List.forall_mem_cons.2 ⟨chunk14_ok,
    List.forall_mem_cons.2 ⟨chunk15_ok, List.forall_mem_cons.2 ⟨chunk16_ok, List.forall_mem_cons.2
    ⟨chunk17_ok, List.forall_mem_cons.2 ⟨chunk18_ok, List.forall_mem_cons.2 ⟨chunk19_ok,
    List.forall_mem_cons.2 ⟨chunk20_ok, List.forall_mem_cons.2 ⟨chunk21_ok, List.forall_mem_cons.2
    ⟨chunk22_ok, List.forall_mem_cons.2 ⟨chunk23_ok, List.forall_mem_cons.2 ⟨chunk24_ok,
    List.forall_mem_cons.2 ⟨chunk25_ok, List.forall_mem_cons.2 ⟨chunk26_ok, List.forall_mem_cons.2
    ⟨chunk27_ok, List.forall_mem_cons.2 ⟨chunk28_ok, List.forall_mem_cons.2 ⟨chunk29_ok,
    List.forall_mem_cons.2 ⟨chunk30_ok, List.forall_mem_cons.2 ⟨chunk31_ok, List.forall_mem_cons.2
    ⟨chunk32_ok, List.forall_mem_cons.2 ⟨chunk33_ok, List.forall_mem_cons.2 ⟨chunk34_ok,
    List.forall_mem_cons.2 ⟨chunk35_ok, List.forall_mem_cons.2 ⟨chunk36_ok, List.forall_mem_cons.2
    ⟨chunk37_ok, List.forall_mem_cons.2 ⟨chunk38_ok, List.forall_mem_cons.2 ⟨chunk39_ok,
    List.forall_mem_cons.2 ⟨chunk40_ok, List.forall_mem_cons.2 ⟨chunk41_ok, List.forall_mem_cons.2
    ⟨chunk42_ok, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Join the blocks, dropping the two entries that each shares with the next. -/
def joinBlocks : List (List Entry) → List Entry
  | [] => []
  | [c] => c
  | c :: d :: l => c.take 100 ++ joinBlocks (d :: l)

/-- The whole certificate. -/
def entries : List Entry := joinBlocks chunks

/-- The first coordinates of the certificate entries. -/
def nodes : List ℕ := entries.map Prod.fst

def overlapping : List (List Entry) → Bool
  | c :: d :: l => (c.drop 100 == d.take 2) && ((c.drop 100).length == 2) && overlapping (d :: l)
  | _ => true

lemma checkTriples_glue (x y : Entry) (r : List Entry) (h2 : checkTriples (x :: y :: r) = true) :
    ∀ a : List Entry, checkTriples (a ++ [x, y]) = true → checkTriples (a ++ x :: y :: r) = true
  | [], _ => h2
  | [p], h => by
    simp only [List.cons_append, List.nil_append, checkTriples, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, h2⟩
  | p :: q :: a, h => by
    have ih := checkTriples_glue x y r h2 (q :: a)
    cases a with
    | nil =>
      simp only [List.cons_append, List.nil_append, checkTriples, Bool.and_eq_true] at h ih ⊢
      exact ⟨h.1, ih h.2⟩
    | cons s a =>
      simp only [List.cons_append, checkTriples, Bool.and_eq_true] at h ih ⊢
      exact ⟨h.1, ih h.2⟩

lemma join_ok : ∀ (l : List (List Entry)) (c : List Entry), (∀ d ∈ c :: l, checkChunk d = true) →
    overlapping (c :: l) = true →
    (∀ e ∈ joinBlocks (c :: l), nodeCheck e = true) ∧
      checkTriples (joinBlocks (c :: l)) = true ∧ (joinBlocks (c :: l)).take 2 = c.take 2
  | [], c, hc, _ => by
    have h := hc c List.mem_cons_self
    rw [checkChunk, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1, h.2, rfl⟩
  | d :: l, c, hc, ho => by
    have h := hc c List.mem_cons_self
    rw [checkChunk, Bool.and_eq_true, List.all_eq_true] at h
    rw [overlapping, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ho
    obtain ⟨⟨o1, o2⟩, o3⟩ := ho
    obtain ⟨n, t, k⟩ := join_ok l d (fun y hy => hc y (List.mem_cons_of_mem _ hy)) o3
    have len : 100 ≤ c.length := by
      rw [List.length_drop] at o2; omega
    refine ⟨fun e he => ?_, ?_, ?_⟩
    · rw [joinBlocks, List.mem_append] at he
      rcases he with he | he
      · exact h.1 e (List.mem_of_mem_take he)
      · exact n e he
    · obtain ⟨x, y, e⟩ := List.length_eq_two.1 o2
      have j : joinBlocks (d :: l) = x :: y :: (joinBlocks (d :: l)).drop 2 := by
        conv_lhs => rw [← List.take_append_drop 2 (joinBlocks (d :: l)), k, ← o1, e]
        rfl
      rw [joinBlocks, j]
      refine checkTriples_glue x y _ (j ▸ t) _ ?_
      rw [← e, List.take_append_drop]; exact h.2
    · rw [joinBlocks, List.take_append_of_le_length (by rw [List.length_take]; omega),
        List.take_take]
      rfl

def followsRecurrence : List ℕ → Bool
  | a :: b :: l => (b == nextNode a) && followsRecurrence (b :: l)
  | _ => true

/-- **The certificate.** Its parameters are exactly the nodes of the written recurrence: `4258` of
them, starting at `100000`, the last but one being `7000000` and the last `7007000`. Every entry
passes `nodeCheck` (the median bracket) and every three consecutive entries pass `tripleCheck`
(the secant inequality), so there are `4256` checked cells. -/
theorem certificate :
    nodes.length = 4258 ∧ nodes.head? = some 100000 ∧ followsRecurrence nodes = true ∧
    nodes[4256]? = some 7000000 ∧ nodes[4257]? = some 7007000 ∧
    (∀ e ∈ entries, nodeCheck e = true) ∧ checkTriples entries = true := by
  have h := join_ok chunks.tail chunk0 chunks_ok (by decide +kernel)
  have k : nodes.length = 4258 ∧ nodes.head? = some 100000 ∧ followsRecurrence nodes = true ∧
      nodes[4256]? = some 7000000 ∧ nodes[4257]? = some 7007000 := by
    decide +kernel
  exact ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2, h.1, h.2.1⟩

/-- Consecutive blocks overlap without a gap, and the last one reaches `7`. -/
def linked : List (List Entry) → Bool
  | [] => false
  | [c] => decide (3 ≤ c.length) && (penult c == 7000000)
  | c :: d :: l => decide (3 ≤ c.length) && (penult c == (d.headD (0, 0, 0)).1) && linked (d :: l)

lemma cover_blocks {x : ℝ} (h7 : x ≤ 7) : ∀ (l : List (List Entry)) (c : List Entry),
    (∀ d ∈ c :: l, checkChunk d = true) → linked (c :: l) = true →
    ((c.headD (0, 0, 0)).1 : ℝ) / 1000000 ≤ x → v' x < 1
  | [], c, hc, hl, h1 => by
    rw [linked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
    refine cover (hc c List.mem_cons_self) hl.1 h1 ?_
    rw [hl.2]; push_cast; linarith
  | d :: l, c, hc, hl, h1 => by
    rw [linked, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
    rcases le_or_gt x ((penult c : ℝ) / 1000000) with h | h
    · exact cover (hc c List.mem_cons_self) hl.1.1 h1 h
    · refine cover_blocks h7 l d (fun y hy => hc y (List.mem_cons_of_mem _ hy)) hl.2 ?_
      rw [← hl.1.2]; exact h.le

lemma linked_chunks : linked chunks = true := by decide +kernel

lemma middle_range {x : ℝ} (h1 : 1 / 10 ≤ x) (h2 : x ≤ 7) : v' x < 1 := by
  refine cover_blocks h2 chunks.tail chunk0 chunks_ok linked_chunks ?_
  have e : (chunk0.headD (0, 0, 0)).1 = 100000 := by decide +kernel
  rw [e]; push_cast; linarith

end LyonGammaMedian
