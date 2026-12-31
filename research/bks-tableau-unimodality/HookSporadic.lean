import HookAudit
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# The forty sporadic shapes in BKS 8.1 and their transposes

The proof uses the corner-removal definition of standard tableaux. It
does not assume the hook formula, symmetry, or a separate counting run.
The calculation at 1 bounds the digits of the calculation at 2^24.
-/

namespace HookAudit.Sporadic

abbrev Shape := List ℕ
abbrev Key := Shape × ℕ
abbrev Table := List (Key × ℕ)

/-- The new shape and row index for each possible last cell. -/
def children (a : Shape) : List Key :=
  ((List.range a.length).filter fun i => a[i+1]?.getD 0 < a[i]?.getD 0).map
    fun i => (a.modify i (· - 1), i)

def get (t : Table) (k : Key) := (t.lookup k).getD 0

def factor (q n p i : ℕ) := q ^ (if i < p then n else 0)

def step (q n : ℕ) (t : Table) (k : Key) :=
  ((children k.1).map fun v => factor q n k.2 v.2 * get t v).sum

/-- A key consists of a shape and the row of the next larger entry.
The table below this one only needs the child keys, one copy each. -/
def table (q : ℕ) : ℕ → List Key → Table
  | 0, ks => ks.map fun k => (k, if k.1.sum = 0 then 1 else 0)
  | n+1, ks =>
    let prev := table q n (ks.flatMap fun k => children k.1).eraseDups
    ks.map fun k => (k, step q (n+1) prev k)

def value (q : ℕ) (a : Shape) := get (table q a.sum [(a,0)]) (a,0)

def Q : ℕ := 2^24

def digit (v i : ℕ) := v / Q^i % Q

/-- A tableau is recorded by the rows containing n,n−1,...,1.
To place n, choose a row strictly longer than the following row and
remove its last cell. Zero-length rows at the bottom are harmless. -/
def tableaux : ℕ → Shape → List (List ℕ)
  | 0, a => if a.sum = 0 then [[]] else []
  | n+1, a => (children a).flatMap fun v =>
      (tableaux n v.1).map fun w => v.2 :: w

theorem word_length {n : ℕ} {a : Shape} {w : List ℕ} (h : w ∈ tableaux n a) :
    w.length = n := by
  induction n generalizing a w with
  | zero =>
    rw [tableaux] at h
    split at h
    · simp only [List.mem_singleton] at h
      rw [h]
      rfl
    · contradiction
  | succ n ih =>
    rw [tableaux] at h
    obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    exact congrArg Nat.succ (ih ht)

theorem distinct_words (n : ℕ) (a : Shape) : (tableaux n a).Nodup := by
  induction n generalizing a with
  | zero =>
    rw [tableaux]
    split <;> simp
  | succ n ih =>
    rw [tableaux, List.nodup_flatMap]
    refine ⟨fun v _ => (ih v.1).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    rw [children, List.pairwise_map]
    apply (List.nodup_range.filter _).imp
    intro i j ne w hi hj
    obtain ⟨_, _, h₁⟩ := List.mem_map.mp hi
    obtain ⟨_, _, h₂⟩ := List.mem_map.mp hj
    exact ne (List.cons.inj (h₁.trans h₂.symm)).1

/-- With the row of the next larger entry given by p, the current
entry contributes its value exactly if it is above row p. Initially
p=0, so the largest entry never contributes. -/
def maj (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: w => (if i < p then w.length + 1 else 0) + maj i w

def indices (a : Shape) := (tableaux a.sum a).map (maj 0)

def code (q : ℕ) (l : List ℕ) := (l.map (fun i => q^i)).sum

theorem code_step (q n : ℕ) (a : Shape) (p : ℕ) :
    code q ((tableaux (n+1) a).map (maj p)) =
    ((children a).map fun v =>
      factor q (n+1) p v.2 * code q ((tableaux n v.1).map (maj v.2))).sum := by
  have row (v : Key) :
      code q (((tableaux n v.1).map (fun w => v.2 :: w)).map (maj p)) =
        factor q (n+1) p v.2 * code q ((tableaux n v.1).map (maj v.2)) := by
    unfold code
    simp only [List.map_map, Function.comp_def]
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    rw [maj, word_length ht, pow_add]
    rfl
  rw [tableaux]
  generalize children a = l
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons, ← row, ← ih]
    simp only [code, List.map_append, List.sum_append]

private theorem retrieve (ks : List Key) (f : Key → ℕ) (k : Key) (h : k ∈ ks) :
    get (ks.map fun i => (i, f i)) k = f k := by
  induction ks with
  | nil => contradiction
  | cons j ks ih =>
    by_cases e : k = j
    · subst j
      simp [get]
    · rw [get, List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr e]
      exact ih ((List.mem_cons.mp h).resolve_left e)

theorem table_ok (q n : ℕ) (ks : List Key) (k : Key) (h : k ∈ ks) :
    get (table q n ks) k = code q ((tableaux n k.1).map (maj k.2)) := by
  induction n generalizing ks k with
  | zero =>
    rw [table, retrieve _ _ k h, tableaux]
    split <;> simp [code, maj]
  | succ n ih =>
    rw [table, retrieve _ _ k h, step, code_step]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    exact congrArg (factor q (n+1) k.2 v.2 * ·) (ih _ v
      (List.mem_eraseDups.mpr (List.mem_flatMap_of_mem h hv)))

theorem value_eq (q : ℕ) (a : Shape) : value q a = code q (indices a) :=
  table_ok q a.sum [(a,0)] (a,0) List.mem_cons_self

theorem code_one (l : List ℕ) : code 1 l = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change 1^x + code 1 l = _
    rw [ih, one_pow, List.length_cons, add_comm]

private def peel (l : List ℕ) := (l.filter (· ≠ 0)).map Nat.pred

private theorem count_peel (l : List ℕ) (i : ℕ) : (peel l).count i = l.count (i+1) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x with
    | zero => simpa [peel] using ih
    | succ x =>
      rw [show peel ((x+1) :: l) = x :: peel l by simp [peel]]
      simp [List.count_cons, ih]

private theorem low (l : List ℕ) : code Q l = l.count 0 + Q * code Q (peel l) := by
  induction l with
  | nil => simp [code, peel]
  | cons x l ih =>
    change Q^x + code Q l = _
    rw [ih]
    cases x with
    | zero =>
      rw [pow_zero, show peel (0 :: l) = peel l by simp [peel], List.count_cons_self]
      omega
    | succ x =>
      rw [show peel ((x+1) :: l) = x :: peel l by simp [peel], pow_succ',
        show code Q (x :: peel l) = Q^x + code Q (peel l) from rfl, mul_add]
      simp only [List.count_cons, beq_iff_eq, Nat.succ_ne_zero, ite_false, add_zero]
      omega

theorem digit_eq (l : List ℕ) (h : l.length < Q) (i : ℕ) :
    digit (code Q l) i = l.count i := by
  have bound (t : List ℕ) (ht : t.length < Q) : t.count 0 < Q :=
    lt_of_le_of_lt List.count_le_length ht
  unfold digit
  induction i generalizing l with
  | zero =>
    rw [pow_zero, Nat.div_one, low, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bound l h)]
  | succ i ih =>
    have hp : (peel l).length < Q := by
      rw [peel, List.length_map]
      exact lt_of_le_of_lt (List.length_filter_le _ _) h
    rw [pow_succ', ← Nat.div_div_eq_div_mul, low,
      Nat.add_mul_div_left _ _ (by decide : 0 < Q), Nat.div_eq_of_lt (bound l h), zero_add,
      ih _ hp, count_peel]

def coefficients (a : Shape) : Seq := fun i => ((indices a).count i : ℤ)

def limit (a : Shape) := a.sum * (a.sum - 1) / 2

def transpose (a : Shape) : Shape :=
  (List.range (a.headD 0)).map fun j => a.countP (fun i => j < i)

def dual (v : Shape × ℕ × ℕ) : Shape × ℕ × ℕ :=
  let m := v.1.sum * (v.1.sum-1) / 2
  (transpose v.1, m+1-v.2.2, m+1-v.2.1)

-- Row lengths, descent position and later increase position, in the order of
-- Billey, Konvalinka and Swanson, arXiv:1905.00975, Conjecture 8.1, p. 24.
-- Keep groups small enough to check each by kernel reduction.
private def part1 : List (Shape × ℕ × ℕ) :=
  [([3,3,2],14,15), ([4,2,2],13,14), ([4,4,2],19,22), ([4,4,1,1],20,23)]
private def part2 : List (Shape × ℕ × ℕ) :=
  [([5,3,3],24,25), ([7,5],20,21), ([6,2,1,1,1,1],33,34), ([5,5,2],26,29)]
private def part3 : List (Shape × ℕ × ℕ) :=
  [([5,5,1,1],27,30), ([5,3,2,2],32,33), ([4,4,3,1],32,33), ([4,4,2,2],33,34)]
private def part4 : List (Shape × ℕ × ℕ) :=
  [([7,3,3],30,31), ([8,6],25,30), ([6,6,2],35,36), ([6,6,1,1],36,37)]
private def part5 : List (Shape × ℕ × ℕ) :=
  [([5,5,2,2],42,43), ([5,3,3,3],45,46), ([4,4,4,2],45,46), ([11,5],30,31)]
private def part6 : List (Shape × ℕ × ℕ) :=
  [([10,6],33,34), ([9,7],34,37), ([7,7,2],44,45), ([7,7,1,1],45,46)]
private def part7 : List (Shape × ℕ × ℕ) :=
  [([6,6,4],49,50), ([6,6,1,1,1,1],55,56), ([6,5,5],50,51), ([5,5,3,3],57,58)]
private def part8 : List (Shape × ℕ × ℕ) :=
  [([12,6],39,40), ([11,7],42,43)]
private def part9 : List (Shape × ℕ × ℕ) :=
  [([10,8],43,46), ([15,5],40,41)]
private def part10 : List (Shape × ℕ × ℕ) :=
  [([14,6],45,46), ([11,9],54,55)]
private def part11 : List (Shape × ℕ × ℕ) :=
  [([16,6],51,52), ([12,10],65,66)]
private def part12 : List (Shape × ℕ × ℕ) :=
  [([18,6],57,58), ([14,10],75,76)]
private def part13 : List (Shape × ℕ × ℕ) :=
  [([20,6],63,64), ([22,6],69,70)]

def cases81 : List (Shape × ℕ × ℕ) :=
  part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++
    part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13

def check (v : Shape × ℕ × ℕ) : Prop :=
  let a := v.1
  let i := v.2.1
  let j := v.2.2
  let u := value Q a
  value 1 a < Q ∧ 0 < i ∧ i < j ∧ j ≤ a.sum * (a.sum - 1) / 2 ∧
    digit u i < digit u (i-1) ∧ digit u (j-1) < digit u j

private instance (v : Shape × ℕ × ℕ) : Decidable (check v) := by
  unfold check
  infer_instance

private theorem at_most (w : List ℕ) (p : ℕ) :
    2 * maj p w ≤ w.length * (w.length + 1) := by
  induction w generalizing p with
  | nil => simp [maj]
  | cons i w ih =>
    rw [maj, List.length_cons]
    have := ih i
    calc
      _ ≤ 2 * (w.length + 1) + w.length * (w.length + 1) := by split <;> omega
      _ = _ := by ring

theorem beyond (a : Shape) (k : ℕ) (hk : limit a < k) : coefficients a k = 0 := by
  have missing : k ∉ indices a := by
    intro h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    have size := word_length hw
    have bound : 2 * maj 0 w ≤ w.length * (w.length - 1) := by
      cases w with
      | nil => simp [maj]
      | cons i w =>
        simpa [maj, mul_comm] using at_most w i
    rw [size] at bound
    unfold limit at hk
    omega
  simp only [coefficients, List.count_eq_zero_of_not_mem missing, Int.natCast_zero]

theorem partitions : ∀ t ∈ cases81, t.1.Pairwise (· ≥ ·) ∧ 0 ∉ t.1 := by
  have h : (cases81.all fun t => decide (t.1.Pairwise (· ≥ ·) ∧ 0 ∉ t.1)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

theorem distinct : (cases81.map Prod.fst).Nodup ∧ cases81.length = 40 := by
  decide +kernel

def orientations := ((cases81.map Prod.fst) ++ (cases81.map fun v => transpose v.1)).eraseDups

theorem count_orientations : orientations.length = 77 := by decide +kernel

private def verified (l : List (Shape × ℕ × ℕ)) :=
  l.all fun v => decide (check v ∧ check (dual v))

private theorem done1 : verified part1 = true := by decide +kernel
private theorem done2 : verified part2 = true := by decide +kernel
private theorem done3 : verified part3 = true := by decide +kernel
private theorem done4 : verified part4 = true := by decide +kernel
private theorem done5 : verified part5 = true := by decide +kernel
private theorem done6 : verified part6 = true := by decide +kernel
private theorem done7 : verified part7 = true := by decide +kernel
private theorem done8 : verified part8 = true := by decide +kernel
private theorem done9 : verified part9 = true := by decide +kernel
private theorem done10 : verified part10 = true := by decide +kernel
private theorem done11 : verified part11 = true := by decide +kernel
private theorem done12 : verified part12 = true := by decide +kernel
private theorem done13 : verified part13 = true := by decide +kernel

theorem checks : ∀ v ∈ cases81, check v ∧ check (dual v) := by
  have join (a b) : verified (a ++ b) = (verified a && verified b) := List.all_append
  have h : verified cases81 = true := by
    simp only [cases81, join, done1, done2, done3, done4, done5, done6, done7,
      done8, done9, done10, done11, done12, done13]
    rfl
  simpa only [verified, List.all_eq_true, decide_eq_true_eq] using h

theorem of_check (v : Shape × ℕ × ℕ) (h : check v) :
    ¬Unimodal (limit v.1) (coefficients v.1) := by
  obtain ⟨b, i, j⟩ := v
  obtain ⟨small, hi, hj, upper, down, up⟩ := h
  dsimp only at small hi hj upper down up ⊢
  rw [value_eq, code_one] at small
  rw [value_eq, digit_eq _ small, digit_eq _ small] at up down
  rintro ⟨t, _, inc, dec⟩
  by_cases h : i ≤ t
  · exact (not_le.mpr (Int.ofNat_lt.mpr down)) (inc i hi h)
  · exact (not_le.mpr (Int.ofNat_lt.mpr up)) (dec j (by omega) upper)

/-- Each listed shape, in both orientations, has a strict descent
followed by a strict increase. -/
theorem nonunimodal (a : Shape) (ha : a ∈ orientations) :
    ¬Unimodal (limit a) (coefficients a) := by
  rcases List.mem_append.mp (List.mem_eraseDups.mp ha) with h | h
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact of_check _ (checks _ hv).1
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact of_check _ (checks _ hv).2

end HookAudit.Sporadic
