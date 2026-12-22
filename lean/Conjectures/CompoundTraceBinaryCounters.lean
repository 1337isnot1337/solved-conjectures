import Conjectures.CompoundTraceBinaryCeiling

/-! Compile the size formulas used in the schedule into unary counters.
Multiplication copies the second list once per marker in the first list.
The precision ceilings are handled separately in binary. -/

namespace CompoundTrace.RandomTape.Binary
open Encoding

inductive Field where
  | order | width | time | confidence | degree

inductive Formula where
  | field (i : Field)
  | const (n : ℕ)
  | plus (x y : Formula)
  | times (x y : Formula)
  | bits (x : Formula)

namespace Formula

def power (x : Formula) : ℕ → Formula
  | 0 => .const 1
  | d+1 => .times (power x d) x

def val (r : Field → ℕ) : Formula → ℕ
  | .field i => r i
  | .const n => n
  | .plus x y => val r x + val r y
  | .times x y => val r x * val r y
  | .bits x => (val r x).size

theorem val_power (r : Field → ℕ) (x : Formula) (d : ℕ) :
    val r (power x d) = val r x ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [power,val,ih,pow_succ]

def unary (n : ℕ) : Node := ⟨List.replicate n true,n+1⟩

private def append (x y : Node) : Node :=
  ⟨x.bits ++ y.bits,x.work+y.work+x.bits.length+1⟩

private def copies (x y : Node) : Node :=
  ⟨x.bits.flatMap (fun _ => y.bits),
    x.work+y.work+2*x.bits.length+x.bits.length*y.bits.length+1⟩

private def size (x : Node) : Node :=
  let n := x.bits.length
  let y := word n n
  let z := lengthBits y.bits
  ⟨z.bits,x.work+n+y.work+z.work⟩

def run (r : Field → ℕ) : Formula → Node
  | .field i => unary (r i)
  | .const n => unary n
  | .plus x y => append (run r x) (run r y)
  | .times x y => copies (run r x) (run r y)
  | .bits x => size (run r x)

private theorem copies_length (xs ys : List Bool) :
    (xs.flatMap fun _ => ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.succ_mul,add_comm]

theorem run_eq (r : Field → ℕ) (x : Formula) : (run r x).bits.length = val r x := by
  induction x with
  | field i => simp [run,unary,val]
  | const n => simp [run,unary,val]
  | plus x y hx hy => simp only [run,append,List.length_append,hx,hy,val]
  | times x y hx hy => simp only [run,copies,copies_length,hx,hy,val]
  | bits x hx =>
    simp only [run,size,(length_spec _).1,read_word Nat.lt_two_pow_self,hx,val]

/-- A single polynomial bounds both the number of markers and the work
to construct them whenever the five input fields are bounded by X. -/
noncomputable def cost : Formula → Polynomial ℕ
  | .field _ => Polynomial.X+1
  | .const n => (n:Polynomial ℕ)+1
  | .plus x y => cost x+cost y+cost x+1
  | .times x y => cost x+cost y+2*cost x+cost x*cost y+1
  | .bits x => cost x+cost x+(cost x+1)+(1+5*cost x)

theorem run_bound {r : Field → ℕ} {L : ℕ} (h : ∀ i, r i ≤ L) (x : Formula) :
    (run r x).bits.length ≤ x.cost.eval L ∧ (run r x).work ≤ x.cost.eval L := by
  induction x with
  | field i =>
    simp only [run,unary,List.length_replicate,cost,Polynomial.eval_add,Polynomial.eval_X,
      Polynomial.eval_one]
    exact ⟨(h i).trans (Nat.le_succ _),Nat.succ_le_succ (h i)⟩
  | const n =>
    simp only [run,unary,List.length_replicate,cost,Polynomial.eval_add,Polynomial.eval_natCast,
      Nat.cast_id,Polynomial.eval_one]
    exact ⟨Nat.le_succ _,le_rfl⟩
  | plus x y hx hy =>
    simp only [run,append,List.length_append,cost,Polynomial.eval_add,Polynomial.eval_one]
    omega
  | times x y hx hy =>
    have hm := Nat.mul_le_mul hx.1 hy.1
    simp only [run,copies,copies_length,cost,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_one,Polynomial.eval_ofNat]
    omega
  | bits x hx =>
    let n := (run r x).bits.length
    have hs : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold n at hs
    simp only [run,size,cost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
      Polynomial.eval_ofNat,(length_spec _).1,read_word Nat.lt_two_pow_self,
      (length_spec _).2,(word_shape _ _).1,(word_shape _ _).2.2]
    omega

noncomputable def sumCost : List Formula → Polynomial ℕ
  | [] => 1
  | x::xs => x.cost+2+sumCost xs

def total : List Node → ℕ
  | [] => 1
  | x::xs => x.work+2+total xs

theorem total_bound {r : Field → ℕ} {L : ℕ} (h : ∀ i, r i ≤ L) (xs : List Formula) :
    total (xs.map (run r)) ≤ (sumCost xs).eval L := by
  induction xs with
  | nil => simp [total,sumCost]
  | cons x xs ih =>
    simp only [List.map_cons,total,sumCost,Polynomial.eval_add,Polynomial.eval_ofNat]
    exact Nat.add_le_add (Nat.add_le_add_right (run_bound h x).2 _) ih

end Formula
end CompoundTrace.RandomTape.Binary
