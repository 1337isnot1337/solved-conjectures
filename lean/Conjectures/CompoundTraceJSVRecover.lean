import Conjectures.CompoundTraceJSVPolynomial
import Conjectures.CompoundTraceJSVMeasure

/-!
# Binary rescaling and final threshold

Multiply the estimate by the reciprocal power of two and compare to
one half. The retained result is reduced to its canonical form.
-/

namespace CompoundTrace.RandomTape.JSV
open CompoundTrace.RandomTape.Binary Encoding

theorem first_nonnegative (n : ℕ) : (first n).Nonnegative := by
  simp [Estimate.Nonnegative,first]

theorem run_nonnegative {n : ℕ} (M : Input n) (h t : ℕ)
    (u : Fin t → Bits (batchBits n h)) :
    (Adaptive.run (stage M h) (first n) t u).Nonnegative := by
  induction t with
  | zero => exact first_nonnegative _
  | succ t ih =>
    rw [Adaptive.run,stage]
    exact (ih _).advance _ _ _

namespace Measure

def recoveryBits (n b : ℕ) := outputBits n b + 2

def adjusted (n b : ℕ) (q : ℚ) :=
  let w := recoveryBits n b
  mulQ (copy w q) (copy w (1 / ((factor n b : ℚ)^n)))

def finalCalc (n b : ℕ) (q : ℚ) : Calc :=
  let w := recoveryBits n b
  let y := adjusted n b q
  let test := leTest (words w 1 2) y.out
  let z := if test.yes then reduce w y.out else lit w 0
  ⟨z.out,y.work+readCost w+test.work+1+z.work⟩

def finalCost (w : ℕ) :=
  readCost w+readCost w+multCost w+readCost w+crossCost w+1+
    (reduceCost w+readCost w)

variable {n b : ℕ} {q : ℚ}

private theorem adjusted_spec
    (hw : Width q (stateBits n (height n b) (rounds n (height n b)))) (hp : 0 ≤ q) :
    let w := recoveryBits n b
    Priced w (outputBits n b) (readCost w+readCost w+multCost w)
      (adjusted n b q) (q / (factor n b:ℚ)^n) := by
  let s := stateBits n (height n b) (rounds n (height n b))
  let k := shift n b*n+1
  let w := recoveryBits n b
  have room : s+k+2 = w := rfl
  have power : Width (1/(factor n b:ℚ)^n) k := by
    rw [one_div,← Nat.cast_pow,factor,← pow_mul]
    exact (Width.nat _ le_rfl).inv
  have x := copy_spec hp hw (show s ≤ w by omega)
  have y := copy_spec (by positivity) power (show k ≤ w by omega)
  have r := x.mul y (show s+k ≤ w by omega)
  rw [← mul_div_assoc,mul_one] at r
  exact r

theorem final_spec
    (hw : Width q (stateBits n (height n b) (rounds n (height n b)))) (hp : 0 ≤ q) :
    Canonical (recoveryBits n b) (finalCalc n b q).out (recover n b q) ∧
      (finalCalc n b q).work ≤ finalCost (recoveryBits n b) := by
  let w := recoveryBits n b
  let y := q / (factor n b:ℚ)^n
  have high : 2 ≤ w := by unfold w recoveryBits; omega
  have h := adjusted_spec hw hp
  have half : Rep w 2 (words w 1 2) (1/2) :=
    ⟨high,1,2,by decide,by decide,by decide,by norm_num,rfl⟩
  have eq := half.le h.rep (by unfold w recoveryBits; omega)
  unfold w at eq
  have cost := h.work
  simp only [finalCalc,eq,recover,finalCost]
  by_cases low : y < 1/2
  · change q / (factor n b:ℚ)^n < 1/2 at low
    simp only [low,not_le.mpr low,ite_true,decide_false,Bool.false_eq_true,ite_false]
    constructor
    · unfold Canonical lit
      simp only [Rat.num_zero,Rat.den_zero,Int.natAbs_zero]
      exact ⟨trivial,by simp,by exact Nat.le_trans (by decide : (1:ℕ).size ≤ 2) high⟩
    simp only [lit]
    omega
  change ¬ q / (factor n b:ℚ)^n < 1/2 at low
  simp only [low,le_of_not_gt low,ite_false,decide_true,ite_true]
  obtain ⟨a,c⟩ := reduce_spec h.rep
  exact ⟨a,by omega⟩

end Measure
end CompoundTrace.RandomTape.JSV
