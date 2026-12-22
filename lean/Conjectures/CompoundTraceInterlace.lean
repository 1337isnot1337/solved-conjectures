import Conjectures.CompoundTraceCore

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable {a b d e : ℕ → ℝ} {p q : ℕ} {x : ℝ}

/-- All two-by-two minors, including nonadjacent pairs, have the
specified sign. No division by a coefficient is involved. -/
def Concave (a : ℕ → ℝ) := ∀ i j, i ≤ j → a (j+1)*a i ≤ a (i+1)*a j

structure Between (a b : ℕ → ℝ) : Prop where
  down : ∀ i j, i ≤ j → a j*b i ≤ a i*b j
  up : ∀ i j, i ≤ j → b (j+1)*a i ≤ b (i+1)*a j

def delay (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => a n

theorem Concave.between (h : Concave a) : Between a a :=
  ⟨fun _ _ _ => (mul_comm _ _).le,h⟩

theorem Between.delay (h : Between d a) (ha : 0 ≤ a 0) (hd : ∀ i, 0 ≤ d i) : Between a (CompoundTrace.delay d) := by
  constructor
  · intro i j hij
    cases i with
    | zero =>
      cases j with
      | zero => exact le_rfl
      | succ j =>
        simp only [CompoundTrace.delay,mul_zero]
        exact mul_nonneg ha (hd j)
    | succ i =>
      obtain _|j := j
      · omega
      exact h.up i j (by omega)
  intro i j hij
  exact h.down i j hij

theorem Between.mul (h : Between a b) (hx : 0 ≤ x) :
    Between a (fun i => x * b i) := by
  constructor
  · intro i j hij
    rw [mul_left_comm,mul_left_comm (a i)]
    exact mul_le_mul_of_nonneg_left (h.down i j hij) hx
  intro i j hij
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.up i j hij) hx

theorem Between.add (h : Between a b) (h' : Between a e) :
    Between a (fun i => b i + e i) := by
  constructor
  · intro i j hij
    rw [mul_add,mul_add]
    exact add_le_add (h.down i j hij) (h'.down i j hij)
  intro i j hij
  rw [add_mul,add_mul]
  exact add_le_add (h.up i j hij) (h'.up i j hij)

omit [DecidableEq I] in
theorem between_sum {f : I → ℕ → ℝ} (S : Finset I)
    (hf : ∀ i ∈ S, Between a (f i)) :
    Between a (fun k => ∑ i ∈ S, f i k) := by
  constructor
  · intro i j hij
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun l hl => (hf l hl).down i j hij
  intro i j hij
  rw [sum_mul,sum_mul]
  exact sum_le_sum fun l hl => (hf l hl).up i j hij

theorem Between.step (h : Between a b) (hb : ∀ i, 0 ≤ b i)
    (hp : 0 < a p) (hpq : p ≤ q) :
    b (q + 1) * b p ≤ b (p + 1) * b q := by
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = b (q+1)*a p*b p := by ring
    _ ≤ b (p+1)*a q*b p := mul_le_mul_of_nonneg_right (h.up _ _ hpq) (hb _)
    _ = b (p+1)*(a q*b p) := mul_assoc _ _ _
    _ ≤ b (p+1)*(a p*b q) := mul_le_mul_of_nonneg_left (h.down _ _ hpq) (hb _)
    _ = _ := by ring

end
end CompoundTrace
