import Conjectures.CompoundTraceJSVThresholdCost

/-! The actual comparison on binary words for a single proposal. -/

namespace CompoundTrace.RandomTape.JSV
open CompoundTrace.RandomTape.Binary Encoding

def accept (w s : ℕ) (u a b : List Bool) : Test :=
  let t := twice u
  let l := mul t.bits a
  let m := smaller a b
  let r := mul (word w (2^s)).bits m.bits
  let c := cmp l.bits r.bits true
  let z := AssignmentSolver.support a
  ⟨z.yes && c.yes,t.work+l.work+m.work+(w+1)+r.work+c.work+z.work+1⟩

def acceptCost (w : ℕ) :=
  6*w+(w+1)+unitCost w+unitCost w+(5*w+w+1)+(w+1)+unitCost w+5*w+(5*w+w+1)+1

theorem accept_eq {a b d w s : ℕ} (ha : a.size ≤ d) (hb : b.size ≤ d) (hw : s+d+2 ≤ w)
    (u : Fin (2^s)) :
    accept w s (word w u.val).bits (word w a).bits (word w b).bits =
      ⟨decide (u.val < Chain.threshold s a b),acceptCost w⟩ := by
  have ma : a.size ≤ w := by omega
  have mb : b.size ≤ w := by omega
  have hm : (min a b).size ≤ d := (Nat.size_le_size (min_le_left a b)).trans ha
  have ht : 2*(u.val+1) ≤ 2^(s+1) := by have := u.isLt;rw [pow_succ];omega
  have hu := (Nat.size_le_size ht).trans (Nat.size_pow.le.trans (by omega : s+2 ≤ w))
  have hl := bounded_product ht ha (by omega : s+1+d+1 ≤ w)
  have hr := bounded_product (le_refl (2^s)) hm (by omega : s+d+1 ≤ w)
  have hp : Nat.size (2^s) ≤ w := by rw [Nat.size_pow];omega
  have hz : Nat.size 0 ≤ w := by simp
  simp only [accept,twice_eq (by omega : s+2 ≤ w) u,smaller_eq ma mb,
    mul_word hu ma hl,mul_word hp (hm.trans (by omega)) hr,cmp_word hl hr,
    AssignmentSolver.support,(word_shape w a).1,cmp_word ma hz]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [odds]

end CompoundTrace.RandomTape.JSV
