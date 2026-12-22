import Conjectures.CompoundTraceBinaryCounters
import Conjectures.CompoundTraceBinaryStored

/-! Construct the dimensions of the random-tape computation. Input
metadata give the matrix order, maximal field width, degree and the
lengths of the two rational precisions. The reciprocal confidence is
handled entirely as a binary word. -/

namespace CompoundTrace.RandomTape.Binary
open Encoding

structure Precision where
  time : ℕ
  confidence : ℕ
  work : ℕ

def prepare (n : ℕ) (ε δ : ℚ) : Precision :=
  let u := 16*n+precisionBits ε+1
  let v := 1+precisionBits δ+1
  let a := ceilCalc u (16*n) ε
  let b := ceilCalc v 1 δ
  let y := lengthBits b.bits
  ⟨readWord a.bits+1,y.bits.length,a.work+b.work+y.work+u+v+u+v+6⟩

def precisionCost (u v : ℕ) := ceilCost u+ceilCost v+(1+5*v)+u+v+u+v+6

theorem prepare_spec (n : ℕ) {ε δ : ℚ} (he : 0 < ε) (hd : 0 < δ) :
    let a := prepare n ε δ
    a.time = duration n ε ∧ a.confidence = ⌈1/δ⌉₊.size ∧
      a.work ≤ precisionCost (16*n+precisionBits ε+1) (1+precisionBits δ+1) := by
  let u := 16*n+precisionBits ε+1
  let v := 1+precisionBits δ+1
  have hu : (16*n).size + precisionBits ε + 1 ≤ u :=
    Nat.succ_le_succ (Nat.add_le_add_right (Nat.size_le.mpr Nat.lt_two_pow_self) _)
  have hv : (1:ℕ).size + precisionBits δ + 1 ≤ v := by unfold v; rw [Nat.size_one]
  obtain ⟨ha,hb,hc⟩ := ceiling_spec he hu
  obtain ⟨hf,hg,hh⟩ := ceiling_spec hd hv
  have hx := length_spec (ceilCalc v 1 δ).bits
  rw [hf,(word_shape _ _).1,read_word (Nat.size_le.mp hg)] at hx
  dsimp only [prepare,duration,precisionCost]
  rw [ha,hf,read_word (Nat.size_le.mp hb),hx.1,hx.2,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  exact ⟨rfl,rfl,by unfold u v at *; omega⟩

def environment (n b k : ℕ) (p : Precision) : Field → ℕ
  | .order => n
  | .width => b
  | .time => p.time
  | .confidence => p.confidence
  | .degree => k

namespace Formula
local instance : Add Formula := ⟨plus⟩
local instance : Mul Formula := ⟨times⟩
local instance (n : ℕ) : OfNat Formula n := ⟨const n⟩

def programs (A d : ℕ) : List Formula :=
  let n := field .order
  let b := field .width
  let t := field .time
  let r := field .confidence
  let k := field .degree
  let h := n*(b+n+1)
  let s := h*2*t
  let M := 2*s+1
  let N := t*n
  let z := N*(b+3*s*bits (t+1)+2)+1
  let P := N*N*z+N+z+2
  let B := const A * power (P+1) d
  let R := 3*(r+bits M)
  let m := 2*(h+1)+t
  let a := 2+3*s*(t+1)
  let j := B+(N*z+1)
  let c := j+(1+t*(1+k*a))
  let W := t+1+a+2*j+2*c+(h+1+1+m)+1+t*(h+1+1+m)
  [W,a+b+1+(t+1),t,h,s,M,N,z,P,B,R,2*R+1,m]

theorem program_values (r : Field → ℕ) (A d : ℕ) :
    let n := r .order
    let b := r .width
    let t := r .time
    let k := r .degree
    let h := height n b
    let s := steps n b t
    let M := 2*s+1
    let N := t*n
    let z := N*(b+3*s*(t+1).size+2)+1
    let B := allowance A d N z
    let R := 3*(r .confidence+M.size)
    let m := 2*(h+1)+t
    let W := working (B+(N*z+1)) t s k (h+1) m
    ((programs A d).map (run r)).map (fun x => x.bits.length) =
      [W,requestWord n b t,t,h,s,M,N,z,packet N z,B,R,2*R+1,m] := by
  simp only [programs,List.map_cons,List.map_nil,run_eq,val_power,val]
  rfl

end Formula
end CompoundTrace.RandomTape.Binary
