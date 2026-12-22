import Conjectures.CompoundTraceJSVMeter
import Conjectures.CompoundTraceJSVDecode

/-!
# The measured response to an integer matrix request

The matrix and each successive estimate are stored in tables. The
canonical result is decoded only after the threshold and reduction.
-/

namespace CompoundTrace.RandomTape.JSV
open CompoundTrace.RandomTape.Binary

def emitCost (w : ℕ) := 2*(w+1)+reduceCost w+10

def responseCost (n b : ℕ) :=
  let h := height n b
  let w := Measure.recoveryBits n b
  Decode.buildCost n b + runCost n h (rounds n h) + Measure.finalCost w + emitCost w

def response (n b : ℕ) (data : List Bool) (u : Bits (budget n b)) : ℚ × ℕ :=
  let t := Decode.build n b data
  let r := pricedSimulation t.matrix (height n b) u
  let z := Measure.finalCalc n b r.1.P
  (Binary.read z.out,t.work+r.2+z.work+emitCost (Measure.recoveryBits n b))

variable {n b : ℕ}

private theorem final_read {q : ℚ} (hw : Width q (stateBits n (height n b) (rounds n (height n b))))
    (hp : 0 ≤ q) :
    Binary.read (Measure.finalCalc n b q).out = recover n b q ∧
      (Measure.finalCalc n b q).work ≤ Measure.finalCost (Measure.recoveryBits n b) := by
  obtain ⟨eq,cost⟩ := Measure.final_spec hw hp
  have good : 0 ≤ recover n b q := by
    dsimp only [recover]
    split
    · exact le_rfl
    positivity
  exact ⟨Measure.canonical_read good eq,cost⟩

theorem response_spec {bs : List Bool} (hd : dimensions bs = (n,b)) (u : Bits (budget n b)) :
    (response n b (Decode.payload bs) u).1 = approximate (decoded n bs) b u ∧
    (response n b (Decode.payload bs) u).2 ≤ responseCost n b := by
  let M := positive b (decoded n bs)
  have hu : ∀ i j, M i j ≤ 2^height n b := fun i j => (positive_bounds (decoded_size hd) i j).2
  obtain ⟨eq,r⟩ := pricedSimulation_spec hu u
  have nn : (simulate M (height n b) u).Nonnegative := run_nonnegative _ _ _ _
  obtain ⟨out,cost⟩ := final_read (b:=b) (simulate_fits M (height n b) u).1 nn.1
  unfold M at eq
  simp only [response,Decode.build_eq hd,eq,responseCost]
  exact ⟨out,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Decode.build_bound _ _ _) r) cost)
    le_rfl⟩

theorem response_bound (n b : ℕ) (data : List Bool) (u : Bits (budget n b)) :
    Width (response n b data u).1 (outputBits n b) ∧
      (response n b data u).2 ≤ responseCost n b := by
  let f : Encoding.Frame := ⟨data,0,0⟩
  let bs := (Encoding.header n (Encoding.header b f)).bits
  have hd : dimensions bs = (n,b) := by simp only [bs,dimensions,Encoding.read_header]
  have e : Decode.payload bs = data := by simp only [bs,Decode.payload,Encoding.read_header,f]
  obtain ⟨eq,cost⟩ := response_spec hd u
  rw [e] at eq cost
  exact ⟨eq.symm ▸ approximate_width (decoded n bs) b u,cost⟩

theorem response_good {bs : List Bool} (hd : dimensions bs = (n,b)) :
    3/4 ≤ chance fair (fun u => IntegerQuery.Good (decoded n bs)
      (response n b (Decode.payload bs) u).1) := by
  simp only [(response_spec hd _).1]
  exact approximate_good (decoded_size hd)

end CompoundTrace.RandomTape.JSV
