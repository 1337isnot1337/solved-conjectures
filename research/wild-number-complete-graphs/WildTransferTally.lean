import WildTransferDefs

/-!
# Reading the threshold masks in the local extension test

At a fixed assignment, tallying any list of masks counts hits with
multiplicity. The pricing test uses this both for the blank columns
and for the list obtained by replicating each fee mask by its cost.
-/

namespace WildFour.Factorization.Rooted.Transfer
open WildExtensions

/-- The six fields of a tally record the first six thresholds of n. -/
structure TallySpec (k : ℕ) (t : Counts) (n : ℕ) : Prop where
  one : t.one.testBit k = decide (1 ≤ n)
  two : t.two.testBit k = decide (2 ≤ n)
  three : t.three.testBit k = decide (3 ≤ n)
  four : t.four.testBit k = decide (4 ≤ n)
  five : t.five.testBit k = decide (5 ≤ n)
  six : t.six.testBit k = decide (6 ≤ n)

private def step (c : Counts) (m : ℕ) : Counts where
  one := c.one ||| m
  two := c.two ||| (c.one &&& m)
  three := c.three ||| (c.two &&& m)
  four := c.four ||| (c.three &&& m)
  five := c.five ||| (c.four &&& m)
  six := c.six ||| (c.five &&& m)

variable {k n : ℕ} {t : Counts}

private theorem step_spec (h : TallySpec k t n) (m : ℕ) :
    TallySpec k (step t m) (n + if m.testBit k then 1 else 0) := by
  cases hit : m.testBit k <;> constructor <;> rw [Bool.eq_iff_iff] <;>
    simp [step, Nat.testBit_or, Nat.testBit_and, h.one, h.two, h.three, h.four,
      h.five, h.six, hit] <;> omega

private theorem fold_spec (h : TallySpec k t n) (ms : List ℕ) :
    TallySpec k (ms.foldl step t) (n + ms.countP (·.testBit k)) := by
  induction ms generalizing t n with
  | nil => simpa using h
  | cons m ms ih =>
    rw [List.foldl_cons, List.countP_cons, Nat.add_comm (ms.countP _), ← Nat.add_assoc]
    exact ih (step_spec h m)

theorem tally_bits (ms : List ℕ) (k : ℕ) :
    TallySpec k (tally ms) (ms.countP (·.testBit k)) := by
  have init : TallySpec k {} 0 := by constructor <;> simp
  have folded := fold_spec init ms
  rw [Nat.zero_add] at folded
  exact folded

variable {cs : List Column} {es : List ℕ}
    (h : List.Forall₂ (fun c e => ∀ p : ℕ → Bool, (selectBits c p).testBit k = p e) cs es)

include h in
theorem tally_map (p : ℕ → Bool) :
    TallySpec k (tally (cs.map (selectBits · p))) (es.countP p) := by
  have count : (cs.map (selectBits · p)).countP (·.testBit k) = es.countP p := by
    induction h with
    | nil => rfl
    | cons hit _ ih => simp only [List.map_cons, List.countP_cons, hit p, ih]
  rw [← count]
  exact tally_bits _ _

/-- The below mask is meaningful for thresholds up to and including five. -/
theorem below_bit {all d : ℕ} (ha : all.testBit k = true)
    (spec : TallySpec k t n) (small : d ≤ 5) :
    (below all t d).testBit k = decide (n < d) := by
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [Bool.eq_iff_iff] <;>
    simp [below, Nat.testBit_xor, ha, spec.one, spec.two, spec.three, spec.four, spec.five]

include h in
private theorem lookup_hit (i e : ℕ) :
    (lookup cs i e).testBit k = true → (es[i]?.getD 0 == e) = true := by
  induction h generalizing i with
  | nil => simp [lookup, selectBits]
  | cons hit _ ih =>
    cases i with
    | zero => simp [lookup, hit]
    | succ i => simpa [lookup] using ih i

include h in
private theorem fee_bound (fs : List Fee) :
    (fs.flatMap fun (i, e, w) => List.replicate w (lookup cs i e)).countP (·.testBit k) ≤
      (fs.map fun (i, e, w) => if es[i]?.getD 0 == e then w else 0).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨i, e, w⟩ := f
    simp only [List.flatMap_cons, List.countP_append, List.countP_replicate,
      List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ ih
    split
    · next hit => rw [ite_eq_left (lookup_hit h i e hit)]
    · exact Nat.zero_le _

include h in
/-- Every cheap assignment with at most two blanks is selected. A fee
outside the list of columns contributes no bit, so only an upper bound
by the scalar price is needed. -/
theorem underpriced_bit {r : Row} {all : ℕ} (ha : all.testBit k = true)
    (ht : r.target ≤ 5) (hb : blanks es ≤ 2)
    (cheap : price r es + (2 - blanks es) * r.unused < r.target) :
    (underpriced r all cs).testBit k = true := by
  have blanks_spec := tally_map h (· == 0)
  rw [List.countP_eq_length_filter] at blanks_spec
  change TallySpec k _ (blanks es) at blanks_spec
  let fees := r.fees.flatMap fun (i, e, w) => List.replicate w (lookup cs i e)
  have cost : fees.countP (·.testBit k) ≤ price r es := fee_bound h _
  have small (d : ℕ) (lt : price r es + d < r.target) :
      (below all (tally fees) (r.target - d)).testBit k = true := by
    rw [below_bit ha (tally_bits fees k) (by omega), decide_eq_true_eq]
    omega
  simp only [underpriced, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, ha,
    blanks_spec.one, blanks_spec.two, blanks_spec.three, Bool.or_eq_true, Bool.and_eq_true]
  have modes : blanks es = 0 ∨ blanks es = 1 ∨ blanks es = 2 := by omega
  rcases modes with eq | eq | eq
  · exact Or.inl (Or.inl ⟨by simp [eq], small (2 * r.unused) (by simpa [eq] using cheap)⟩)
  · exact Or.inl (Or.inr ⟨by simp [eq], small r.unused (by simpa [eq] using cheap)⟩)
  · exact Or.inr ⟨by simp [eq], small 0 (by simpa [eq] using cheap)⟩

end WildFour.Factorization.Rooted.Transfer
