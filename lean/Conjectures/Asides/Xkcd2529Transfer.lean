import Conjectures.Asides.Xkcd2529Lines
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-! # The truncated transfer formula

Here products are expanded into lists of terms. We keep the trajectory of each
term so terms with identical powers are counted with their full multiplicity.
Vertex exponents are tested by "extend". At a marking time, the largest line
exponent is "maximum". The main invariant identifies the entire surviving list.
-/

namespace MarbleWalk

def stride : ℕ → List Path → List Path
  | 0, ws => ws
  | n + 1, ws => step (stride n ws)

theorem stride_walks (n m : ℕ) : stride n (walks m) = walks (m + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stride, ih, ← Nat.add_assoc, walks]

private theorem step_filter (ws : List Path) (f : Path → Bool) :
    step (ws.filter f) = (step ws).filter (fun w => f w.tail) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [step] at ih ⊢
    rw [List.filter_cons, List.flatMap_cons, List.filter_append, ← ih]
    split
    next h =>
      rw [List.flatMap_cons]
      congr 1
      symm
      apply List.filter_eq_self.mpr
      intro u hu
      obtain ⟨p, _, _, rfl⟩ := mem_extend.mp hu
      exact h
    next h =>
      have he : (extend w).filter (fun v => f v.tail) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro u hu
        obtain ⟨p, _, _, rfl⟩ := mem_extend.mp hu
        exact h
      rw [he, List.nil_append]

theorem stride_filter (n : ℕ) (ws : List Path) (f : Path → Bool) :
    stride n (ws.filter f) = (stride n ws).filter (fun w => f (w.drop n)) := by
  induction n with
  | zero => simp [stride]
  | succ n ih =>
    rw [stride, stride, ih, step_filter]
    apply List.filter_congr
    intro w _
    cases w <;> simp

def transfer (N h : ℕ) : ℕ → List Path
  | 0 => [[origin]]
  | k + 1 => (stride N (transfer N h k)).filter fun w => maximum N (k + 1) w ≤ h

/-- Adding a marble never decreases the exponent of a line variable. -/
theorem maximum_step (N k : ℕ) (w : Path) :
    maximum N k (w.drop N) ≤ maximum N (k + 1) w := by
  apply score_mono
  simp [beads, marks]

/-- Truncating after each block loses precisely the terms that would be
discarded at the end. In each list, a distinct legal walk appears once. -/
theorem transfer_eq (N h k : ℕ) :
    transfer N h k = (walks (N*k)).filter fun w => maximum N k w ≤ h := by
  induction k with
  | zero =>
    simp [transfer, walks, maximum, beads, marks, score]
  | succ k ih =>
    rw [transfer, ih, stride_filter, stride_walks, Nat.mul_succ, List.filter_filter]
    apply List.filter_congr
    intro w _
    by_cases hc : maximum N (k + 1) w ≤ h
    · simp [hc, (maximum_step N k w).trans hc]
    · simp [hc]

/-- The total coefficient after both truncations at height h. -/
def C (N k h : ℕ) : ℕ := (transfer N h k).length

theorem C_eq (N k h : ℕ) :
    C N k h = ((space (N*k)).filter fun w => maximum N k w ≤ h).card := by
  rw [C, transfer_eq, ← List.toFinset_card_of_nodup ((walks_nodup _).filter _)]
  simp [space, List.toFinset_filter]

theorem C_total (N k : ℕ) : C N k k = (space (N*k)).card := by
  rw [C_eq, Finset.filter_true_of_mem (fun w _ => maximum_le N k w)]

theorem C_pos (N k : ℕ) : 0 < C N k k := by
  rw [C_total]
  exact space_pos _

def count (N k m : ℕ) : ℕ :=
  ((space (N*k)).filter fun w => maximum N k w = m).card

theorem count_eq (N k m : ℕ) :
    count N k (m + 1) = C N k (m + 1) - C N k m := by
  let f := maximum N k
  let s := space (N*k)
  have h := Finset.card_filter_add_card_filter_not (s := s.filter fun w => f w ≤ m + 1)
    (fun w => f w ≤ m)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have e : (s.filter fun w => f w ≤ m + 1 ∧ f w ≤ m) = s.filter (fun w => f w ≤ m) :=
    Finset.filter_congr fun w _ => by omega
  have e' : (s.filter fun w => f w ≤ m + 1 ∧ ¬ f w ≤ m) = s.filter (fun w => f w = m + 1) :=
    Finset.filter_congr fun w _ => by omega
  rw [e, e'] at h
  rw [C_eq, C_eq, ← h, Nat.add_sub_cancel_left]
  rfl

private theorem thresholds (m k : ℕ) :
    (∑ h ∈ Finset.range k, if m ≤ h then 1 else 0 : ℕ) = k - m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    split <;> omega

/-- Integer form of the layer-cake identity. -/
theorem sum_identity (N k : ℕ) :
    (∑ w ∈ space (N*k), maximum N k w) + (∑ h ∈ Finset.range k, C N k h) =
      C N k k * k := by
  have e (h : ℕ) : C N k h = ∑ w ∈ space (N*k), if maximum N k w ≤ h then 1 else 0 := by
    rw [C_eq, Finset.sum_boole, Nat.cast_id]
  simp_rw [e]
  rw [Finset.sum_comm (s := Finset.range k), ← Finset.sum_add_distrib]
  simp_rw [thresholds]
  rw [← e, C_total]
  exact Finset.sum_const_nat (fun w _ => Nat.add_sub_of_le (maximum_le _ _ _))

/-- Arithmetic mean under the uniform distribution on completed walks. -/
noncomputable def mean (N k : ℕ) : ℝ :=
  (↑(∑ w ∈ space (N*k), maximum N k w) : ℝ) / (space (N*k)).card

noncomputable def probability (N k m : ℕ) : ℝ :=
  (count N k m : ℝ) / (space (N*k)).card

theorem law_formula (N k m : ℕ) :
    probability N k (m + 1) = (↑(C N k (m + 1) - C N k m : ℕ) : ℝ) / C N k k := by
  rw [probability, count_eq, C_total]

/-- Exact solution, with no assumption about the number or spacing of marks. -/
theorem mean_formula (N k : ℕ) :
    mean N k = k - (↑(∑ h ∈ Finset.range k, C N k h) : ℝ) / C N k k := by
  have h : (↑(∑ w ∈ space (N*k), maximum N k w) : ℝ) +
      ↑(∑ h ∈ Finset.range k, C N k h) = (C N k k : ℝ) * k := by
    exact_mod_cast sum_identity N k
  have hn : (C N k k : ℝ) ≠ 0 := by exact_mod_cast (C_pos N k).ne'
  rw [mean, ← C_total, eq_sub_iff_add_eq, ← add_div, h, mul_comm, mul_div_cancel_right₀ _ hn]

end MarbleWalk
