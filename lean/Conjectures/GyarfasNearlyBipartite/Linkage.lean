import Conjectures.GyarfasNearlyBipartite.Medial
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Interval inequalities for disk linkages

`Linked cuts pairs` is the family of inequalities that Lam's criterion attaches to a partial matching
`pairs` of the boundary copies and the medial matching `medial cuts`. Only the inequalities are
defined here. The criterion itself, which turns them into disjoint paths, is not formalized.

The second part is a quick test for these inequalities. It adds one large number for each strand,
where the digits in base `64` count the strands across the intervals.
-/

namespace GyarfasNearlyBipartite

/-- The number of pairs with exactly one end in the interval of the positions `i, …, j - 1`. -/
def across (M : List (ℕ × ℕ)) (i j : ℕ) : ℕ :=
  M.countP fun e => (decide (i ≤ e.1) && decide (e.1 < j)) != (decide (i ≤ e.2) && decide (e.2 < j))

/-- The partner of a boundary copy, or the copy itself if it is a singleton. -/
def partnerIn (pairs : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  List.rec v (fun e _ ih => bif Nat.beq e.1 v then e.2 else bif Nat.beq e.2 v then e.1 else ih) pairs

/-- The matching that corresponds to the partition of `n` boundary copies into the given pairs and
singletons: the position after a copy is joined to the position before its partner. -/
def pairMatching (pairs : List (ℕ × ℕ)) (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map fun v => (2 * v + 1, 2 * partnerIn pairs v)

/-- The pairs are disjoint pairs of the `n` copies, and no two of them alternate. -/
def PairsValid (pairs : List (ℕ × ℕ)) (n : ℕ) : Prop :=
  (pairs.flatMap fun e => [e.1, e.2]).Nodup ∧ (∀ e ∈ pairs, e.1 < n ∧ e.2 < n) ∧
    ∀ e ∈ pairs, ∀ f ∈ pairs, alternates e f = false

instance (pairs : List (ℕ × ℕ)) (n : ℕ) : Decidable (PairsValid pairs n) := by
  unfold PairsValid; infer_instance

/-- The interval inequalities for the given pairs of boundary copies in the disk cut at `cuts`. All
other copies are singletons. -/
def Linked (cuts pairs : List (ℕ × ℕ)) : Prop :=
  PairsValid pairs (11 + cuts.length) ∧
    ∀ j ≤ 2 * (11 + cuts.length), ∀ i < j,
      across (pairMatching pairs (11 + cuts.length)) i j ≤ across (medial cuts) i j

/-! ### Digits of sums -/

theorem digit_of_sum {b : ℕ} (hb : 0 < b) : ∀ (K : ℕ) (f : ℕ → ℕ), (∀ k, f k < b) → ∀ k < K,
    (∑ i ∈ Finset.range K, f i * b ^ i) / b ^ k % b = f k := by
  intro K
  induction K with
  | zero => intro f _ k hk; omega
  | succ K ih =>
    intro f hf k hk
    have h : ∑ i ∈ Finset.range (K + 1), f i * b ^ i =
        f 0 + b * ∑ i ∈ Finset.range K, f (i + 1) * b ^ i := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    rw [h]
    cases k with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (hf 0), zero_add]
      exact ih (fun i => f (i + 1)) (fun i => hf (i + 1)) k (by omega)

theorem sum_digits_lt {b : ℕ} (K : ℕ) (f : ℕ → ℕ) (hf : ∀ k, f k < b) :
    ∑ i ∈ Finset.range K, f i * b ^ i < b ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have h1 : f K * b ^ K + b ^ K ≤ b * b ^ K := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (hf K)
    omega

/-- The number with digit `f i j` at place `64 i + j` in base `64`. -/
def table (f : ℕ → ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range 64, (∑ j ∈ Finset.range 64, f i j * 64 ^ j) * (64 ^ 64) ^ i

theorem testBit_table (f : ℕ → ℕ → ℕ) (hf : ∀ i j, f i j < 64) {i j : ℕ} (hi : i < 64)
    (hj : j < 64) : (table f).testBit (6 * (64 * i + j) + 5) = (f i j).testBit 5 := by
  have h1 : table f / (64 ^ 64) ^ i % 64 ^ 64 = ∑ j ∈ Finset.range 64, f i j * 64 ^ j :=
    digit_of_sum (Nat.pow_pos (by decide)) 64 (fun i => ∑ j ∈ Finset.range 64, f i j * 64 ^ j)
      (fun i => sum_digits_lt 64 _ (hf i)) i hi
  have h2 := digit_of_sum (b := 64) (by omega) 64 (f i) (hf i) j hj
  rw [← h1] at h2
  have e2 : (64 : ℕ) ^ 64 = 2 ^ 384 := by
    rw [show (64 : ℕ) ^ 64 = (2 ^ 6) ^ 64 from rfl, ← pow_mul]
  have e1 : ((64 : ℕ) ^ 64) ^ i = 2 ^ (384 * i) := by rw [e2, ← pow_mul]
  have e3 : (64 : ℕ) ^ j = 2 ^ (6 * j) := by rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul]
  rw [e1, e2, e3, show (64 : ℕ) = 2 ^ 6 by norm_num] at h2
  rw [← h2, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  have h3 : 5 + 6 * j < 384 := by omega
  rw [show 6 * (64 * i + j) + 5 = 5 + 6 * j + 384 * i by ring]
  simp [h3]

theorem table_add (f g : ℕ → ℕ → ℕ) : table f + table g = table fun i j => f i j + g i j := by
  simp only [table, add_mul, Finset.sum_add_distrib]

/-! ### The quick test -/

/-- `1 + b + ⋯ + b ^ (m - 1)`. -/
def repunit (b m : ℕ) : ℕ := (b ^ m - 1) / (b - 1)

/-- The table of the intervals with exactly one of the two positions. -/
def chordTable (e : ℕ × ℕ) : ℕ :=
  let u := repunit 64 (max e.1 e.2 + 1) - repunit 64 (min e.1 e.2 + 1)
  let v := repunit (64 ^ 64) (max e.1 e.2 + 1) - repunit (64 ^ 64) (min e.1 e.2 + 1)
  v * (repunit 64 64 - u) + (repunit (64 ^ 64) 64 - v) * u

/-- The sum of the tables of the pairs. -/
def sumTable (M : List (ℕ × ℕ)) : ℕ := List.rec 0 (fun e _ ih => chordTable e + ih) M

/-- All ends are below `63`. -/
def smallEnds (M : List (ℕ × ℕ)) : Bool := M.all fun e => Nat.blt e.1 63 && Nat.blt e.2 63

/-- The quick test for the interval inequalities. -/
def linkedTest (cuts pairs : List (ℕ × ℕ)) : Bool :=
  decide (PairsValid pairs (11 + cuts.length)) &&
  (smallEnds (medial cuts) && Nat.blt (medial cuts).length 32) &&
  (smallEnds (pairMatching pairs (11 + cuts.length)) && Nat.blt (11 + cuts.length) 31) &&
  Nat.beq (Nat.land (sumTable (medial cuts) + 32 * (repunit 64 64 * repunit (64 ^ 64) 64) -
    sumTable (pairMatching pairs (11 + cuts.length)))
      (32 * (repunit 64 64 * repunit (64 ^ 64) 64)))
    (32 * (repunit 64 64 * repunit (64 ^ 64) 64))

/-- Is the position `i` after exactly one of the two ends? -/
def between (e : ℕ × ℕ) (i : ℕ) : ℕ := if min e.1 e.2 < i ∧ i ≤ max e.1 e.2 then 1 else 0

theorem repunit_eq {b : ℕ} (hb : 2 ≤ b) (m : ℕ) : repunit b m = ∑ i ∈ Finset.range m, b ^ i :=
  (Nat.geomSum_eq hb m).symm

theorem repunit_sub {b : ℕ} (hb : 2 ≤ b) (e : ℕ × ℕ) (h1 : e.1 < 63) (h2 : e.2 < 63) :
    repunit b (max e.1 e.2 + 1) - repunit b (min e.1 e.2 + 1) =
      ∑ i ∈ Finset.range 64, between e i * b ^ i := by
  have hle : min e.1 e.2 + 1 ≤ max e.1 e.2 + 1 := by omega
  rw [repunit_eq hb, repunit_eq hb, ← Finset.sum_range_add_sum_Ico _ hle, Nat.add_sub_cancel_left]
  simp only [between, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
  omega

theorem repunit_sub_sub {b : ℕ} (hb : 2 ≤ b) (e : ℕ × ℕ) :
    repunit b 64 - ∑ i ∈ Finset.range 64, between e i * b ^ i =
      ∑ i ∈ Finset.range 64, (1 - between e i) * b ^ i := by
  rw [repunit_eq hb, Nat.sub_eq_iff_eq_add', ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul]
    have : between e i + (1 - between e i) = 1 := by unfold between; split <;> rfl
    rw [this, one_mul]
  · refine Finset.sum_le_sum fun i _ => ?_
    have : between e i ≤ 1 := by unfold between; split <;> omega
    exact (Nat.mul_le_mul_right _ this).trans (one_mul _).le

theorem sum_mul_sum_digits (b c n : ℕ) (f g : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, f i * c ^ i) * (∑ j ∈ Finset.range n, g j * b ^ j) =
      ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n, f i * g j * b ^ j) * c ^ i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_right_comm, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem table_mul (f g : ℕ → ℕ) : (∑ i ∈ Finset.range 64, f i * (64 ^ 64) ^ i) *
    (∑ j ∈ Finset.range 64, g j * 64 ^ j) = table fun i j => f i * g j :=
  sum_mul_sum_digits ..

/-- The digit of the table of one pair. -/
def chordDigit (e : ℕ × ℕ) (i j : ℕ) : ℕ :=
  between e i * (1 - between e j) + (1 - between e i) * between e j

theorem chordTable_eq (e : ℕ × ℕ) (h1 : e.1 < 63) (h2 : e.2 < 63) :
    chordTable e = table (chordDigit e) := by
  have hb : 2 ≤ 64 ^ 64 := by norm_num
  have hb' : 2 ≤ 64 := by norm_num
  rw [chordTable]
  rw [repunit_sub hb' e h1 h2, repunit_sub hb e h1 h2, repunit_sub_sub hb', repunit_sub_sub hb,
    table_mul, table_mul, table_add]
  have : chordDigit e = fun i j =>
      between e i * (1 - between e j) + (1 - between e i) * between e j := rfl
  rw [this]

theorem chordDigit_eq (e : ℕ × ℕ) {i j : ℕ} (hij : i < j) : chordDigit e i j =
    if (decide (i ≤ e.1) && decide (e.1 < j)) != (decide (i ≤ e.2) && decide (e.2 < j))
      then 1 else 0 := by
  have h : ((decide (i ≤ e.1) && decide (e.1 < j)) != (decide (i ≤ e.2) && decide (e.2 < j))) =
      true ↔ ¬((i ≤ e.1 ∧ e.1 < j) ↔ (i ≤ e.2 ∧ e.2 < j)) := by
    rw [bne_iff_ne, ne_eq, ← Bool.decide_and, ← Bool.decide_and, decide_eq_decide]
  refine Eq.trans ?_ (ite_congr (propext h) (fun _ => rfl) fun _ => rfl).symm
  unfold chordDigit between
  split_ifs <;> omega

/-- The digits of the sum of the tables. -/
def sumDigit (M : List (ℕ × ℕ)) (i j : ℕ) : ℕ := (M.map fun e => chordDigit e i j).sum

theorem sumTable_eq : ∀ M : List (ℕ × ℕ), smallEnds M = true → sumTable M = table (sumDigit M) := by
  intro M
  induction M with
  | nil => intro _; simp [sumTable, sumDigit, table]
  | cons e M ih =>
    intro h
    rw [smallEnds, List.all_cons, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at h
    change chordTable e + sumTable M = _
    rw [chordTable_eq e h.1.1 h.1.2, ih h.2, table_add]
    rfl

theorem chordDigit_le (e : ℕ × ℕ) (i j : ℕ) : chordDigit e i j ≤ 1 := by
  unfold chordDigit between
  split_ifs <;> omega

theorem sumDigit_le (M : List (ℕ × ℕ)) (i j : ℕ) : sumDigit M i j ≤ M.length := by
  induction M with
  | nil => simp [sumDigit]
  | cons e M ih =>
    have := chordDigit_le e i j
    simp only [sumDigit, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem sumDigit_eq (M : List (ℕ × ℕ)) {i j : ℕ} (hij : i < j) : sumDigit M i j = across M i j := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    simp only [sumDigit, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, chordDigit_eq e hij, across, across, List.countP_cons, add_comm]

theorem constant_table : 32 * (repunit 64 64 * repunit (64 ^ 64) 64) = table fun _ _ => 32 := by
  have h := table_mul (fun _ => 32) (fun _ => 1)
  simp only [one_mul, mul_one] at h
  rw [← h, ← Finset.mul_sum, repunit_eq (by norm_num), repunit_eq (by norm_num)]
  ring

theorem linked_of_linkedTest {cuts pairs : List (ℕ × ℕ)} (h : linkedTest cuts pairs = true) :
    Linked cuts pairs := by
  simp only [linkedTest, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨hv, hs, hl⟩, hs', hl'⟩, h⟩ := h
  refine ⟨hv, fun j hj i hij => ?_⟩
  rw [← sumDigit_eq _ hij, ← sumDigit_eq _ hij]
  have hM : ∀ i j, sumDigit (medial cuts) i j < 32 := fun i j => (sumDigit_le _ i j).trans_lt hl
  have hT : ∀ i j, sumDigit (pairMatching pairs (11 + cuts.length)) i j < 32 := fun i j =>
    (sumDigit_le _ i j).trans_lt (by rw [pairMatching, List.length_map, List.length_range]; omega)
  have hsub : sumTable (medial cuts) + 32 * (repunit 64 64 * repunit (64 ^ 64) 64) -
      sumTable (pairMatching pairs (11 + cuts.length)) = table fun i j =>
        sumDigit (medial cuts) i j + 32 - sumDigit (pairMatching pairs (11 + cuts.length)) i j := by
    rw [sumTable_eq _ hs, sumTable_eq _ hs', constant_table, table_add, Nat.sub_eq_iff_eq_add,
      table_add]
    · congr 1
      funext i j
      have := hT i j
      omega
    · refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Finset.sum_le_sum fun j _ =>
        Nat.mul_le_mul_right _ ?_)
      exact (hT i j).le.trans (Nat.le_add_left ..)
  rw [hsub, constant_table] at h
  have hb := congrArg (Nat.testBit · (6 * (64 * i + j) + 5)) h
  change Nat.testBit (_ &&& _) _ = _ at hb
  simp only [Nat.testBit_and] at hb
  rw [testBit_table _ (fun i j => by have := hM i j; omega) (by omega) (by omega),
    testBit_table _ (fun _ _ => by omega) (by omega) (by omega)] at hb
  have h5 : Nat.testBit 32 5 = true := by decide
  rw [h5, Bool.and_true] at hb
  have := Nat.ge_two_pow_of_testBit hb
  have := hT i j
  omega

/-! ### A faster form of the test

The numbers and lists that are used more than once are computed first. -/

/-- The table of a pair with the smaller end `lo` and the larger end `hi`. -/
def chordNumber (lo hi : ℕ) : ℕ :=
  force (repunit 64 (hi + 1) - repunit 64 (lo + 1)) fun u =>
    force (repunit (64 ^ 64) (hi + 1) - repunit (64 ^ 64) (lo + 1)) fun v =>
      v * (repunit 64 64 - u) + (repunit (64 ^ 64) 64 - v) * u

theorem chordNumber_eq (a b : ℕ) :
    (bif Nat.ble a b then chordNumber a b else chordNumber b a) = chordTable (a, b) := by
  have h : ∀ lo hi, lo ≤ hi → chordNumber lo hi = chordTable (lo, hi) := by
    intro lo hi h
    simp only [chordNumber, force_eq, chordTable, max_eq_right h, min_eq_left h]
  cases hab : Nat.ble a b with
  | true => exact h a b (Nat.ble_eq.mp hab)
  | false =>
    have hab : ¬a ≤ b := fun h => by rw [Nat.ble_eq.mpr h] at hab; exact absurd hab (by simp)
    rw [Bool.cond_false, h b a (by omega), chordTable, chordTable]
    simp only [max_comm, min_comm]

/-- Check the ends of the pairs, add their tables to `acc` and pass the sum on. -/
def sumThen (M : List (ℕ × ℕ)) : ℕ → (ℕ → Bool) → Bool :=
  List.rec (fun acc k => k acc) (fun e _ ih acc k => force e.1 fun a => force e.2 fun b =>
    Nat.blt a 63 && (Nat.blt b 63 && force
      (acc + bif Nat.ble a b then chordNumber a b else chordNumber b a) fun acc => ih acc k)) M

theorem sumThen_sound (k : ℕ → Bool) : ∀ (M : List (ℕ × ℕ)) (acc : ℕ), sumThen M acc k = true →
    smallEnds M = true ∧ k (acc + sumTable M) = true := by
  intro M
  induction M with
  | nil => intro acc h; exact ⟨rfl, h⟩
  | cons e M ih =>
    intro acc h
    have h : (force e.1 fun a => force e.2 fun b => Nat.blt a 63 && (Nat.blt b 63 && force
      (acc + bif Nat.ble a b then chordNumber a b else chordNumber b a)
        fun acc => sumThen M acc k)) = true := h
    rw [force_eq, force_eq, force_eq, chordNumber_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    have h3 := ih _ h.2.2
    refine ⟨?_, ?_⟩
    · rw [smallEnds, List.all_cons, h.1, h.2.1]; exact h3.1
    · rw [add_assoc] at h3; exact h3.2

/-- Compute the entries of a list of pairs and pass it on. -/
def forcePairs (M : List (ℕ × ℕ)) : (List (ℕ × ℕ) → Bool) → Bool :=
  List.rec (fun k => k []) (fun e _ ih k => force e.1 fun a => force e.2 fun b =>
    ih fun l => k ((a, b) :: l)) M

theorem forcePairs_eq : ∀ (M : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → Bool), forcePairs M k = k M := by
  intro M
  induction M with
  | nil => intro k; rfl
  | cons e M ih =>
    intro k
    change (force e.1 fun a => force e.2 fun b => forcePairs M fun l => k ((a, b) :: l)) = _
    rw [force_eq, force_eq, ih]

theorem alternates_eq_false (e f : ℕ × ℕ) : alternates e f = false ↔
    ((min e.1 e.2 < f.1 ∧ f.1 < max e.1 e.2) ↔ (min e.1 e.2 < f.2 ∧ f.2 < max e.1 e.2)) := by
  rw [alternates, bne_eq_false_iff_eq, Bool.eq_iff_iff, Bool.and_eq_true, Bool.and_eq_true,
    Nat.blt_eq, Nat.blt_eq, Nat.blt_eq, Nat.blt_eq]

/-- Two increasing pairs are disjoint or nested, with distinct ends. -/
def apart (e f : ℕ × ℕ) : Bool :=
  Nat.blt e.2 f.1 || (Nat.blt f.2 e.1 || ((Nat.blt e.1 f.1 && Nat.blt f.2 e.2) ||
    (Nat.blt f.1 e.1 && Nat.blt e.2 f.2)))

/-- A quick sufficient test for `PairsValid`. -/
def validTest (n : ℕ) (pairs : List (ℕ × ℕ)) : Bool :=
  List.rec true (fun e l ih => Nat.blt e.1 e.2 && (Nat.blt e.2 n && (l.all (apart e) && ih))) pairs

theorem validTest_sound (n : ℕ) : ∀ pairs : List (ℕ × ℕ), validTest n pairs = true →
    PairsValid pairs n ∧ ∀ e ∈ pairs, e.1 < e.2 := by
  intro pairs
  induction pairs with
  | nil => intro _; simp [PairsValid]
  | cons e l ih =>
    intro h
    have h : (Nat.blt e.1 e.2 && (Nat.blt e.2 n && (l.all (apart e) && validTest n l))) = true := h
    simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨⟨hnd, hlt, halt⟩, hlt'⟩ := ih h4
    have hap : ∀ f ∈ l, e.2 < f.1 ∨ f.2 < e.1 ∨ (e.1 < f.1 ∧ f.2 < e.2) ∨
        (f.1 < e.1 ∧ e.2 < f.2) := fun f hf => by
      simpa only [apart, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] using h3 f hf
    have hself : ∀ f : ℕ × ℕ, f.1 < f.2 → alternates f f = false := by
      intro f hf
      rw [alternates_eq_false, min_eq_left hf.le, max_eq_right hf.le]
      omega
    have hef : ∀ f ∈ l, alternates e f = false ∧ alternates f e = false := by
      intro f hf
      have h5 := hlt' f hf
      have h6 := hap f hf
      rw [alternates_eq_false, alternates_eq_false, min_eq_left h1.le, max_eq_right h1.le,
        min_eq_left h5.le, max_eq_right h5.le]
      omega
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [List.flatMap_cons, List.nodup_append]
      refine ⟨by simp [h1.ne], hnd, ?_⟩
      intro x hx y hy hxy
      obtain ⟨f, hf, hy⟩ := List.mem_flatMap.1 hy
      have h5 := hlt' f hf
      have h6 := hap f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      omega
    · intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact ⟨by omega, h2⟩
      · exact hlt f hf
    · intro f hf g hg
      rcases List.mem_cons.1 hf with rfl | hf' <;> rcases List.mem_cons.1 hg with rfl | hg'
      · exact hself _ h1
      · exact (hef g hg').1
      · exact (hef f hf').2
      · exact halt f hf' g hg'
    · intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact h1
      · exact hlt' f hf

/-- The interval inequalities in one evaluation, for increasing pairs. -/
def fastTest (cuts pairs : List (ℕ × ℕ)) : Bool :=
  force (11 + cuts.length) fun n => Nat.blt n 31 && forcePairs pairs fun pairs =>
    validTest n pairs && forcePairs (medial cuts) fun M => Nat.blt M.length 32 &&
      sumThen (pairMatching pairs n) 0 fun T =>
        sumThen M (32 * (repunit 64 64 * repunit (64 ^ 64) 64)) fun S =>
          Nat.beq (Nat.land (S - T) (32 * (repunit 64 64 * repunit (64 ^ 64) 64)))
            (32 * (repunit 64 64 * repunit (64 ^ 64) 64))

theorem linked_of_fastTest {cuts pairs : List (ℕ × ℕ)} (h : fastTest cuts pairs = true) :
    Linked cuts pairs := by
  refine linked_of_linkedTest ?_
  rw [fastTest, force_eq, Bool.and_eq_true, forcePairs_eq, Bool.and_eq_true, forcePairs_eq,
    Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h⟩ := h
  have h4 := sumThen_sound _ _ _ h
  have h5 := sumThen_sound _ _ _ h4.2
  rw [zero_add, add_comm (32 * _)] at h5
  rw [linkedTest, decide_eq_true (validTest_sound _ _ h2).1, h5.1, h3, h4.1, h1, h5.2]
  rfl

end GyarfasNearlyBipartite
