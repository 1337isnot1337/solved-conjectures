import Conjectures.CompoundTraceJSVWidths
import Conjectures.CompoundTraceJSVUpdate

/-!
# Correctness of the finite-tape permanent estimate

The confidence budget applies to each adaptive update conditional on
every successful history. The final threshold is applied to the estimate
for the strictly positive matrix, not to an exact permanent computation.
-/

namespace CompoundTrace.RandomTape.JSV
open Finset IntegerQuery

theorem fair_mono {I : Type} [Fintype I] [Nonempty I] {A B : I → Prop}
    (h : ∀ i, A i → B i) : chance fair A ≤ chance fair B := by
  classical
  apply sum_le_sum
  intro i _
  by_cases hi : A i
  · simp [hi,h i hi]
  rw [ite_eq_right hi]
  exact ite_nonneg (fair_law.nn i) le_rfl

variable {n h b : ℕ} {M : Input n}

theorem complete_simulation (hp : ∀ i j, 1 ≤ M i j) (hu : ∀ i j, M i j ≤ 2^h) :
    3/4 ≤ chance fair (fun u => (simulate M h u).Valid M (rounds n h) (rounds n h)) := by
  let T := rounds n h
  let valid := fun t (x : Estimate n) => x.Valid (atTime M h t) T t
  have begin' : valid 0 (first n) := by
    unfold valid
    rw [initial hp]
    exact first_valid _ _
  have step (t : ℕ) (ht : t < T) (x : Estimate n) (hx : valid t x) :
      1-1/(confidence T:ℝ) ≤ chance fair (fun u => valid (t+1) (stage M h t x u)) := by
    refine (batch_accurate (M:=M) ht hx.1).trans (fair_mono fun u good => ?_)
    exact Estimate.Valid.advance hx ht _ good
  have c := Adaptive.flat_success (stage M h) (first n) valid T (confidence T)
    (Nat.succ_pos _) (Nat.le_succ _) begin' step
  change 3/4 ≤ chance fair (fun u => (simulate M h u).Valid (atTime M h T) T T) at c
  unfold T at c
  rw [terminal hu] at c
  exact c

theorem total_eq (M : Input n) : total M = ((Matrix.of M).permanent:ℝ) := by
  simp only [total,full,edge,Matrix.permanent,Matrix.of_apply,Nat.cast_sum,Nat.cast_prod]

theorem Estimate.Valid.accurate {x : Estimate n} {T : ℕ} (hv : x.Valid M T T) :
    Accurate M x.P := by
  have e : (T:ℝ)/(8*T) ≤ 1/8 := by
    rcases Nat.eq_zero_or_pos T with ht|ht
    · norm_num [ht]
    have p : 0 < (T:ℝ) := by exact_mod_cast ht
    field_simp
    exact le_rfl
  have h := abs_le.mp (hv.2.trans (mul_le_mul_of_nonneg_right e hv.1.total_pos.le))
  rw [total_eq] at h
  have a : 7/8 * ((Matrix.of M).permanent:ℝ) ≤ (x.P:ℝ) ∧
      (x.P:ℝ) ≤ 9/8 * ((Matrix.of M).permanent:ℝ) := by
    constructor <;> linarith
  unfold Accurate
  constructor
  · rw [← Rat.cast_le (K:=ℝ)]
    push_cast
    exact a.1
  rw [← Rat.cast_le (K:=ℝ)]
  push_cast
  exact a.2

def budget (n b : ℕ) := tapeBits n (height n b)

def approximate (M : Input n) (b : ℕ) (u : Bits (budget n b)) :=
  recover n b (simulate (positive b M) (height n b) u).P

theorem approximate_good (hm : ∀ i j, (M i j).size ≤ b) :
    3/4 ≤ chance fair (fun u => Good M (approximate M b u)) := by
  refine (complete_simulation (M:=positive b M) (h:=height n b)
    (fun i j => (positive_bounds hm i j).1)
    (fun i j => (positive_bounds hm i j).2)).trans ?_
  exact fair_mono fun _ hv => recover_good hm hv.accurate

def outputBits (n b : ℕ) :=
  let h := height n b
  stateBits n h (rounds n h) + (shift n b * n + 1)

theorem approximate_width (M : Input n) (b : ℕ) (u : Bits (budget n b)) :
    Width (approximate M b u) (outputBits n b) := by
  unfold approximate recover
  dsimp only
  split
  · exact Width.zero.mono (by unfold outputBits; dsimp only; omega)
  have w : Width ((factor n b:ℚ)^n) (shift n b * n + 1) := by
    rw [← Nat.cast_pow,factor,← pow_mul]
    exact Width.nat _ le_rfl
  exact (simulate_fits _ _ _).1.div w

end CompoundTrace.RandomTape.JSV
