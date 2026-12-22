import Conjectures.CompoundTraceBinaryBisection
import Conjectures.CompoundTraceBinaryDivision

/-! Compute a quotient ceiling for a rational precision input without
repeated subtraction. In particular, computing the bit length of the
reciprocal confidence does not iterate up to the reciprocal itself. -/

namespace CompoundTrace.RandomTape.Binary
open Encoding

theorem ceil_quot (n : ℕ) {q : ℚ} (hq : 0 < q) :
    ⌈(n:ℚ)/q⌉₊ = (n*q.den+q.num.natAbs-1)/q.num.natAbs := by
  have hn := Rat.num_pos.mpr hq
  have hp : 0 < q.num.natAbs := by omega
  have he : (q.num.natAbs:ℚ)/q.den = q := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg hn.le,Rat.num_div_den]
  have hi (k : ℕ) : ⌈(n:ℚ)/q⌉₊ ≤ k ↔ (n*q.den+q.num.natAbs-1)/q.num.natAbs ≤ k := by
    rw [Nat.ceil_le,div_le_iff₀ hq,← Nat.le_mul_iff_le_left hp]
    conv_lhs =>
      rhs
      rw [← he,← mul_div_assoc]
    rw [le_div_iff₀ (by positivity)]
    norm_cast
  exact le_antisymm ((hi _).mpr le_rfl) ((hi _).mp le_rfl)

def precisionBits (q : ℚ) := q.num.natAbs.size + q.den.size

def ceilCalc (w n : ℕ) (q : ℚ) : Node :=
  let a := (word w n).bits
  let d := (word w q.den).bits
  let b := (word w q.num.natAbs).bits
  let z := (word w 1).bits
  let p := mul a d
  let y := add p.bits b false
  let s := subtract y.bits z false
  let t := longDiv w b s.bits
  ⟨t.quot,4*(w+1)+p.work+y.work+s.work+t.work⟩

def ceilCost (w : ℕ) := 4*(w+1)+unitCost w+5*w+7*w+divisionCost w w

theorem ceiling_spec {q : ℚ} {n w : ℕ} (hq : 0 < q)
    (hw : n.size+precisionBits q+1 ≤ w) :
    let y := ceilCalc w n q
    y.bits = (word w ⌈(n:ℚ)/q⌉₊).bits ∧
    ⌈(n:ℚ)/q⌉₊.size ≤ w ∧ y.work ≤ ceilCost w := by
  unfold precisionBits at hw
  let b := n.size+(q.num.natAbs.size+q.den.size)
  have hn := Rat.num_pos.mpr hq
  have hp : 0 < q.num.natAbs := by omega
  have ha : (n*q.den).size ≤ b := (size_mul le_rfl le_rfl).trans (by unfold b; omega)
  have hb : q.num.natAbs.size ≤ b := by unfold b; omega
  have hu : b+1 ≤ w := hw
  have h1 : (1:ℕ).size ≤ w := by rw [Nat.size_one]; omega
  have hm := mul_word (show n.size ≤ w by omega) (show q.den.size ≤ w by omega)
    (ha.trans (by omega : b ≤ w))
  obtain ⟨hc,hd⟩ := add_word ha hb hu
  have hs := sub_word (hd.trans hu) h1 (by omega)
  have hy := (Nat.size_le_size (Nat.sub_le (n*q.den+q.num.natAbs) 1)).trans (hd.trans hu)
  obtain ⟨he,_,hf⟩ := div_word hy (hb.trans (by omega : b ≤ w)) hp
  simp only [ceilCalc,hm,hc,hs,he,ceil_quot n hq]
  exact ⟨trivial,(Nat.size_le_size (Nat.div_le_self _ _)).trans hy,Nat.add_le_add_left hf _⟩

/-- Emit a unary count of the significant bits of a padded word. -/
def lengthBits : List Bool → Node
  | [] => ⟨[],1⟩
  | x::xs =>
    let t := lengthBits xs
    let rest := if x || !t.bits.isEmpty then true::t.bits else []
    ⟨rest,t.work+5⟩

theorem length_spec (xs : List Bool) :
    (lengthBits xs).bits.length = (readWord xs).size ∧
    (lengthBits xs).work = 1+5*xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨hl,hc⟩ := ih
    have he : readWord (x::xs) = Nat.bit x (readWord xs) := by
      cases x <;> simp [readWord,Nat.bit]
      omega
    have hn : (lengthBits xs).bits.isEmpty = true ↔ readWord xs = 0 := by
      rw [← Nat.size_eq_zero,← hl]
      simp
    rw [he]
    constructor
    · by_cases h : Nat.bit x (readWord xs) = 0
      · have hv : x = false ∧ readWord xs = 0 := by
          cases x <;> simp [Nat.bit] at h ⊢
          omega
        rw [h]
        simp [lengthBits,hv.1,hn.mpr hv.2]
      have hv : (x || !(lengthBits xs).bits.isEmpty) = true := by
        by_cases ha : (lengthBits xs).bits.isEmpty = true
        · rw [hn.mp ha] at h
          cases x
          · exact (h rfl).elim
          rfl
        simp [Bool.eq_false_iff.mpr ha]
      simp only [lengthBits,hv,ite_true,List.length_cons,hl,Nat.size_bit h]
    simp only [lengthBits,hc,List.length_cons]
    omega

end CompoundTrace.RandomTape.Binary
