import Conjectures.CompoundTraceBinary

/-! A Boolean comparison on equal-width words. Each new bit has higher
significance than all preceding bits. If the input bits agree, retain the
previous comparison. Otherwise the second input bit determines the result. -/

namespace CompoundTrace.RandomTape.Binary
open Encoding

structure Test where
  yes : Bool
  work : ℕ

private def advance (x y c : Bool) : Test :=
  let d := xor x y
  let lo := (!d) && c
  let hi := d && y
  ⟨lo || hi,5⟩

def cmp : List Bool → List Bool → Bool → Test
  | x::xs, y::ys, c =>
    let d := advance x y c
    let r := cmp xs ys d.yes
    ⟨r.yes,r.work+d.work⟩
  | _, _, c => ⟨c,0⟩

theorem cmp_spec (xs ys : List Bool) (c : Bool) (h : xs.length = ys.length) :
    ((cmp xs ys c).yes = true ↔ readWord xs + digit (!c) ≤ readWord ys) ∧
    (cmp xs ys c).work = 5 * xs.length := by
  induction xs generalizing ys c with
  | nil =>
    cases ys with
    | nil => cases c <;> simp [cmp,digit,readWord]
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨hr,hw⟩ := ih ys (advance x y c).yes (by simpa using h)
      simp only [cmp,hr,hw,List.length_cons,readWord]
      constructor
      · cases x <;> cases y <;> cases c <;> simp [advance,digit] <;> omega
      simp [advance,Nat.mul_succ]

theorem cmp_word {a b w : ℕ} (ha : a.size ≤ w) (hb : b.size ≤ w) :
    cmp (word w a).bits (word w b).bits true = ⟨decide (a ≤ b),5*w⟩ := by
  obtain ⟨hr,hw⟩ := cmp_spec (word w a).bits (word w b).bits true
    ((word_shape w a).1.trans (word_shape w b).1.symm)
  rw [read_word (Nat.size_le.mp ha),read_word (Nat.size_le.mp hb)] at hr
  rw [(word_shape w a).1] at hw
  have h : (cmp (word w a).bits (word w b).bits true).yes = decide (a ≤ b) := by
    apply Bool.eq_iff_iff.mpr
    simpa [digit] using hr
  rw [← h,← hw]

/-- A pair of products and a comparison. All operations have fixed cost
once the width is chosen. -/
def cross (a b c d : List Bool) : Test :=
  let x := mul a b
  let y := mul c d
  let z := cmp x.bits y.bits true
  ⟨z.yes,x.work+y.work+z.work⟩

def crossCost (w : ℕ) := unitCost w + unitCost w + 5*w

theorem cross_spec {a b c d w : ℕ}
    (ha : a.size ≤ w) (hb : b.size ≤ w) (hc : c.size ≤ w) (hd : d.size ≤ w)
    (hp : (a*b).size ≤ w) (hq : (c*d).size ≤ w) :
    cross (word w a).bits (word w b).bits (word w c).bits (word w d).bits =
      ⟨decide (a*b ≤ c*d),crossCost w⟩ := by
  simp only [cross,mul_word ha hb hp,mul_word hc hd hq,cmp_word hp hq,crossCost]

end CompoundTrace.RandomTape.Binary
