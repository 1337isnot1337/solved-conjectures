import Conjectures.CompoundTraceBinaryCompare

/-! Binary long division in the low-bit-first packet convention. Process
the high bits first, then shift in the next bit and subtract the divisor
at most once. -/

namespace CompoundTrace.RandomTape.Binary
open Encoding

private def borrow (x y c : Bool) :=
  let t := xor x y
  (xor t c, ((!x) && y) || ((!t) && c))

private theorem borrow_eq (x y c : Bool) :
    digit (borrow x y c).1 + digit y + digit c = digit x + 2 * digit (borrow x y c).2 := by
  cases x <;> cases y <;> cases c <;> rfl

def subtract : List Bool → List Bool → Bool → Node
  | x::xs, y::ys, c =>
    let p := borrow x y c
    let t := subtract xs ys p.2
    ⟨p.1::t.bits,t.work+7⟩
  | _, _, _ => ⟨[],0⟩

theorem subtract_spec (xs ys : List Bool) (c : Bool) (hl : xs.length = ys.length)
    (h : readWord ys + digit c ≤ readWord xs) :
    readWord (subtract xs ys c).bits + readWord ys + digit c = readWord xs ∧
    (subtract xs ys c).bits.length = xs.length ∧ (subtract xs ys c).work = 7*xs.length := by
  induction xs generalizing ys c with
  | nil =>
    simp only [readWord] at h
    exact ⟨by rw [show readWord (subtract [] ys c).bits = 0 by rfl,readWord]; omega,rfl,rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have e := borrow_eq x y c
      have he : digit (borrow x y c).1 ≤ 1 := by unfold digit; split <;> decide
      change digit y + 2*readWord ys + digit c ≤ digit x + 2*readWord xs at h
      obtain ⟨hr,hl',hw⟩ := ih ys (borrow x y c).2 (by simpa using hl) (by omega)
      simp only [subtract,readWord,List.length_cons,hl',hw]
      unfold digit at *
      exact ⟨by omega,trivial,by omega⟩

variable {a b w d : ℕ}

theorem sub_word (ha : a.size ≤ w) (hb : b.size ≤ w) (h : b ≤ a) :
    subtract (word w a).bits (word w b).bits false = ⟨(word w (a-b)).bits,7*w⟩ := by
  have ht := subtract_spec (word w a).bits (word w b).bits false
    ((word_shape w a).1.trans (word_shape w b).1.symm)
  rw [read_word (Nat.size_le.mp ha),read_word (Nat.size_le.mp hb),
    (word_shape w a).1,show digit false = 0 by rfl,add_zero] at ht
  obtain ⟨hr,hl,hc⟩ := ht h
  have he := word_read (subtract (word w a).bits (word w b).bits false).bits
  rw [hl,show readWord (subtract _ _ _).bits = a-b by exact Nat.eq_sub_of_add_eq hr] at he
  rw [he,← hc]

private theorem take_word (w : ℕ) (xs : List Bool) (h : w ≤ xs.length) :
    xs.take w = (word w (readWord xs)).bits := by
  induction w generalizing xs with
  | zero => rfl
  | succ w ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      rw [List.take_succ_cons,ih _ (by simpa using h)]
      simp only [word,readWord]
      cases x <;> simp [show (1+2*readWord xs)/2 = readWord xs by omega,
        show (1+2*readWord xs)%2 = 1 by omega]

def shift (w : ℕ) (x : Bool) (xs : List Bool) := (x::xs).take w

theorem shift_word (ha : a.size ≤ w) (x : Bool) :
    shift w x (word w a).bits = (word w (digit x+2*a)).bits := by
  rw [shift,take_word _ _ (by rw [List.length_cons,(word_shape w a).1]; omega),
    readWord,read_word (Nat.size_le.mp ha)]
  rfl

structure Division where
  quot : List Bool
  rem : List Bool
  work : ℕ

def longDiv (w : ℕ) (den : List Bool) : List Bool → Division
  | [] => ⟨(word w 0).bits,(word w 0).bits,2*(w+1)⟩
  | x::xs =>
    let t := longDiv w den xs
    let p := shift w x t.rem
    let c := cmp den p true
    let u := if c.yes then subtract p den false else (⟨p,0⟩ : Node)
    ⟨shift w c.yes t.quot,u.bits,t.work+2*(w+1)+c.work+1+u.work⟩

def divisionCost (w k : ℕ) := 2*(w+1)+k*(2*(w+1)+5*w+1+7*w)

private theorem unique {n d q r : ℕ} (h : n = q*d+r) (hr : r < d) :
    n/d = q ∧ n%d = r := by
  have he : n/d = q := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
  exact ⟨he,by rw [Nat.mod_eq_sub_div_mul,he]; omega⟩

theorem longDiv_spec (hd : d.size ≤ w) (hp : 0 < d) (xs : List Bool)
    (hx : (readWord xs).size ≤ w) :
    let t := longDiv w (word w d).bits xs
    t.quot = (word w (readWord xs/d)).bits ∧ t.rem = (word w (readWord xs%d)).bits ∧
      t.work ≤ divisionCost w xs.length := by
  induction xs with
  | nil => simp [readWord,longDiv,divisionCost]
  | cons x xs ih =>
    let n := readWord xs
    have he : readWord (x::xs) = digit x+2*n := rfl
    have hn : n.size ≤ w := (Nat.size_le_size (by rw [he]; omega : n ≤ readWord (x::xs))).trans hx
    obtain ⟨hq,hr,hc⟩ := ih hn
    have hq' := (Nat.size_le_size (Nat.div_le_self n d)).trans hn
    have ht := (Nat.size_le_size (Nat.mod_le n d)).trans hn
    let p := digit x+2*(n%d)
    have hpw : p.size ≤ w := by
      have hl := Nat.mod_le n d
      apply (Nat.size_le_size _).trans hx
      unfold p
      rw [he]
      omega
    have ha : readWord (x::xs) = 2*(n/d)*d+p := by
      have hh := Nat.div_add_mod n d
      rw [he,mul_assoc,mul_comm (n/d) d]
      unfold p
      omega
    have hb : p < 2*d := by
      have hd' := Nat.mod_lt n hp
      have hu : digit x ≤ 1 := by unfold digit; split <;> decide
      unfold p
      omega
    dsimp only [longDiv]
    rw [hq,hr,shift_word ht,cmp_word hd hpw,shift_word hq']
    unfold divisionCost at hc ⊢
    rw [List.length_cons,Nat.succ_mul xs.length]
    rw [← show p = digit x + 2*(n%d) from rfl]
    by_cases hm : d ≤ p
    · obtain ⟨eqn,ern⟩ := unique (q:=1+2*(n/d)) (r:=p-d)
        (show readWord (x::xs) = _ from by rw [add_mul,one_mul]; omega) (by omega : p-d < d)
      rw [eqn,ern]
      simp only [hm,decide_true,ite_true,sub_word hpw hd hm]
      exact ⟨rfl,trivial,by omega⟩
    obtain ⟨eqn,ern⟩ := unique ha (by omega)
    rw [eqn,ern]
    simp only [hm,decide_false,Bool.false_eq_true,ite_false,show digit false = 0 by rfl,zero_add]
    exact ⟨trivial,trivial,by omega⟩

theorem div_word (ha : a.size ≤ w) (hd : d.size ≤ w) (hp : 0 < d) :
    let t := longDiv w (word w d).bits (word w a).bits
    t.quot = (word w (a/d)).bits ∧ t.rem = (word w (a%d)).bits ∧
      t.work ≤ divisionCost w w := by
  have h := longDiv_spec hd hp (word w a).bits
  rw [read_word (Nat.size_le.mp ha),(word_shape w a).1] at h
  exact h ha

end CompoundTrace.RandomTape.Binary
