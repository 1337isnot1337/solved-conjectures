import Conjectures.CompoundTraceJSVDraw
import Conjectures.CompoundTraceAssignBit

/-! Compare a uniform integer with a rounded threshold using products.
When the current weight vanishes the threshold is zero, including on
unsuccessful tapes. -/

namespace CompoundTrace.RandomTape.JSV
open CompoundTrace.RandomTape.Binary Encoding

theorem odds (s a b u : ℕ) :
    u < Chain.threshold s a b ↔ 0 < a ∧ 2*(u+1)*a ≤ 2^s * min a b := by
  unfold Chain.threshold
  by_cases h : a = 0
  · simp [h]
  have hp : 0 < a := Nat.pos_of_ne_zero h
  rw [Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (by positivity : 0 < 2*a)]
  rw [show (u+1)*(2*a)=2*(u+1)*a by ring]
  simp [hp]

def smaller (a b : List Bool) : Node :=
  let t := cmp a b true
  ⟨if t.yes then a else b,t.work+a.length+1⟩

theorem smaller_eq {a b w : ℕ} (ha : a.size ≤ w) (hb : b.size ≤ w) :
    smaller (word w a).bits (word w b).bits =
      ⟨(word w (min a b)).bits,5*w+w+1⟩ := by
  unfold smaller
  rw [cmp_word ha hb,(word_shape w a).1]
  by_cases h : a ≤ b
  · simp [h]
  simp [h,min_eq_right (le_of_not_ge h)]

def twice (u : List Bool) : Node :=
  let t := AssignmentSolver.inc u true
  let y := mul (word u.length 2).bits t.bits
  ⟨y.bits,t.work + (u.length+1) + y.work⟩

theorem twice_eq {s w : ℕ} (hw : s+2 ≤ w) (u : Fin (2^s)) :
    twice (word w u.val).bits = ⟨(word w (2*(u.val+1))).bits,6*w+(w+1)+unitCost w⟩ := by
  have hu : u.val + 1 ≤ 2^s := u.isLt
  have hm : 2*(u.val+1) ≤ 2^(s+1) := by rw [pow_succ];omega
  have hp := (Nat.size_le_size hm).trans (Nat.size_pow.le.trans hw)
  have ht := (Nat.size_le_size hu).trans (Nat.size_pow.le.trans (by omega : s+1 ≤ w))
  have h2 : Nat.size 2 ≤ w := by change 2 ≤ w;omega
  unfold twice
  rw [(word_shape w _).1,AssignmentSolver.inc_word (show u.val + digit true < 2^w from
    Nat.size_le.mp ht)]
  simp only [show digit true = 1 from rfl,mul_word h2 ht hp]

theorem bounded_product {x y s d w : ℕ} (hx : x ≤ 2^s) (hy : y.size ≤ d)
    (hw : s+d+1 ≤ w) : (x*y).size ≤ w := by
  have h : x*y ≤ 2^(s+d) := by
    rw [pow_add]
    exact Nat.mul_le_mul hx (Nat.size_le.mp hy).le
  exact (Nat.size_le_size h).trans (Nat.size_pow.le.trans hw)

end CompoundTrace.RandomTape.JSV
