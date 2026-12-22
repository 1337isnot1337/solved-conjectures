import Conjectures.CompoundTraceOracleEncoding

/-! An external sampler sees a list of bits. Its correctness requirement
refers to the matrix decoded from that list. Each invocation returns
both the estimate and its charge. -/

namespace CompoundTrace.RandomTape
open Encoding Batch IntegerQuery Finset

structure Sample (L : ℕ) where
  reply : Reply L
  charge : ℕ
  bound : charge ≤ L

def dimensions (bs : List Bool) :=
  let (n,rest) := readHeader bs
  (n,(readHeader rest).1)

def decoded (n : ℕ) (bs : List Bool) (i j : Fin n) := decode bs i.val j.val

structure Sampler (A d : ℕ) where
  draw : ∀ m : ℕ, List Bool → Bits (A*(m+1)^d) → Sample (A*(m+1)^d)
  correct : ∀ (n b : ℕ) (bs : List Bool),
    bs.length = packet n b → dimensions bs = (n,b) →
    3/4 ≤ chance fair (fun x => Good (decoded n bs) (draw (packet n b) bs x).reply.value)

namespace Sampler
variable {A d : ℕ} (S : Sampler A d)

theorem reads_matrix {n b : ℕ} {M : Fin n → Fin n → ℕ} (hm : ∀ i j, (M i j).size ≤ b) :
    decoded n (encode n b M).bits = M :=
  funext fun i => funext fun j => roundtrip hm i j

def oracle : Oracle A d where
  draw n b M x := (S.draw (packet n b) (encode n b M).bits x).reply
  correct n b M hm := by
    have h := S.correct n b _ (encode_shape n b M).1
      (by simp only [dimensions,encode,read_header])
    rw [reads_matrix hm] at h
    exact h

/-- The combined charge includes the encoding operations. -/
def cost : Charge A d := fun n b M x =>
  let frame := encode n b M
  frame.work + (S.draw (packet n b) frame.bits x).charge

theorem cost_le {n b : ℕ} (M : Fin n → Fin n → ℕ) (hb : 0 < b)
    (x : Bits (allowance A d n b)) :
    S.cost n b M x ≤ 7 * packet n b + allowance A d n b :=
  Nat.add_le_add (work_le M hb) (S.draw _ _ x).bound

variable {I : Type} [Fintype I] [LinearOrder I] (e : I ≃ Fin (Fintype.card I))
  (Q : I → I → ℚ) (ε δ : ℚ) (k : Degree I) (ω : Tape A d Q ε δ)

/-- Materialize the packet before calling the sampler. -/
def job (j : Calls Q ε δ) : ℚ × ℕ :=
  let n := order Q ε
  let b := width Q ε
  let frame := encode n b (matrix e Q ε j.2)
  let y := S.draw (packet n b) frame.bits (ω j.1)
  (y.reply.value / scale (closed (request Q ε j.2)), frame.work + y.charge)

def run : Report :=
  let table := collect (S.job e Q ε δ ω) (plan Q ε δ)
  ⟨finish Q ε δ k table.rows, table.calls, table.charged⟩

theorem run_eq :
    S.run e Q ε δ k ω =
      ⟨output S.oracle e Q ε δ k ω,Fintype.card (Calls Q ε δ),totalCharge e Q ε δ S.cost ω⟩ :=
  execute_eq S.oracle e Q ε δ k S.cost ω

theorem total_cost :
    totalCharge e Q ε δ S.cost ω ≤ 8 * (polynomial A d).eval (parameter Q ε δ) := by
  let P := packet (order Q ε) (width Q ε)
  let B := block A d Q ε
  let C := Fintype.card (Calls Q ε δ)
  let L := (polynomial A d).eval (parameter Q ε δ)
  have ht : Tables A d Q ε δ L := tables Q ε δ
  have hp : C * P ≤ L := (Nat.mul_le_mul_left C
    (show P ≤ P + 2 * B + 1 by omega)).trans ht.traffic
  have hc : C * B ≤ L := ht.charges
  calc
    _ ≤ ∑ _ : Calls Q ε δ, (7*P+B) := by
      apply sum_le_sum
      exact fun j _ => S.cost_le (matrix e Q ε j.2) (Nat.succ_pos _) (ω j.1)
    _ = 7*(C*P)+C*B := by
      rw [sum_const,card_univ,smul_eq_mul]
      unfold C
      ring
    _ ≤ 8*L := by omega

/-- The external commitment is fixed-accuracy correctness on integer
permanent packets and a bound on the charge returned for each draw.
The cost counter here covers encoding and sampling. -/
theorem reduction (hQ : ∀ i j, 0 ≤ Q i j) (he : 0 < ε) (h1 : ε < 1) (hd : 0 < δ) :
    let L := (polynomial A d).eval (parameter Q ε δ)
    let F := S.run e Q ε δ k
    Tables A d Q ε δ L ∧
    (∀ x, Arithmetic S.oracle e Q ε δ k x L) ∧
    (∀ x, (F x).calls = Fintype.card (Calls Q ε δ) ∧ (F x).charged ≤ 8*L ∧
      0 ≤ (F x).result) ∧
    (rho (lift Q) k = 0 → ∀ x, (F x).result = 0) ∧
    1-(δ:ℝ) ≤ chance fair (fun x => Close ε (rho (lift Q) k) (F x).result) := by
  obtain ⟨ht,ha,_,hn,hz,hp⟩ := oracle_reduction S.oracle e Q ε δ k hQ he h1 hd
  simp only [run_eq]
  exact ⟨ht,ha,fun x => ⟨trivial,S.total_cost e Q ε δ x,hn x⟩,hz,hp⟩

end Sampler
end CompoundTrace.RandomTape
