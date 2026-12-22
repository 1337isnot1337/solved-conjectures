import Conjectures.CompoundTraceOracleEncoding

/-! Boolean arithmetic on the packet format, with the least significant
bit first. Count each gate and each zero bit emitted by a shift or by
initialization. The cost of copying input words is charged separately. -/

namespace CompoundTrace.RandomTape.Binary
open Encoding

structure Node where
  bits : List Bool
  work : ℕ

def digit (x : Bool) : ℕ := if x then 1 else 0

private def gate (f : Bool → Bool → Bool) (x y : Bool) : StateM ℕ Bool :=
  fun n => (f x y,n+1)

private def full (x y c : Bool) : StateM ℕ (Bool × Bool) := do
  let d ← gate xor x y
  let r ← gate xor d c
  let p ← gate (· && ·) x y
  let q ← gate (· && ·) d c
  let s ← gate (· || ·) p q
  return (r,s)

private theorem full_eq (x y c : Bool) :
    let p := full x y c 0
    digit p.1.1 + 2 * digit p.1.2 = digit x + digit y + digit c ∧ p.2 = 5 := by
  cases x <;> cases y <;> cases c <;> exact ⟨rfl,rfl⟩

/-- Add with carry. The first input sets the output width. -/
def add : List Bool → List Bool → Bool → Node
  | x::xs, y::ys, c =>
    let p := full x y c 0
    let t := add xs ys p.1.2
    ⟨p.1.1 :: t.bits,t.work + p.2⟩
  | _, _, _ => ⟨[],0⟩

theorem add_spec (xs ys : List Bool) (c : Bool) (hl : xs.length ≤ ys.length)
    (hf : readWord xs + readWord ys + digit c < 2 ^ xs.length) :
    readWord (add xs ys c).bits = readWord xs + readWord ys + digit c ∧
    (add xs ys c).bits.length = xs.length ∧ (add xs ys c).work = 5 * xs.length := by
  induction xs generalizing ys c with
  | nil =>
    have h : readWord [] + readWord ys + digit c = 0 := by
      rw [List.length_nil,pow_zero] at hf
      omega
    exact ⟨h.symm,rfl,rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      obtain ⟨hs,hc⟩ := full_eq x y c
      simp only [List.length_cons,readWord,pow_succ] at hf
      unfold digit at hs
      obtain ⟨hr,he,hw⟩ := ih ys (full x y c 0).1.2 (by simpa using hl)
        (by unfold digit at hf ⊢; omega)
      simp only [add,List.length_cons,readWord,hr,he,hw,hc]
      unfold digit
      exact ⟨by omega,trivial,by omega⟩

private def mask : List Bool → Bool → Node
  | [], _ => ⟨[],0⟩
  | x::xs, y =>
    let t := mask xs y
    let p := gate (· && ·) x y t.work
    ⟨p.1 :: t.bits,p.2⟩

private theorem mask_spec (xs : List Bool) (y : Bool) :
    readWord (mask xs y).bits = readWord xs * digit y ∧
    (mask xs y).bits.length = xs.length ∧ (mask xs y).work = xs.length := by
  induction xs with
  | nil => simp [mask,readWord]
  | cons x xs ih =>
    obtain ⟨hr,hl,hw⟩ := ih
    simp only [mask,gate,readWord,hr,hl,hw,List.length_cons]
    cases y <;> simp [digit]

/-- Multiply by repeated shift, mask and add. The first operand sets the
width. Addition drops the extra high bit of the shifted accumulator. -/
def mul (xs : List Bool) : List Bool → Node
  | [] => ⟨List.replicate xs.length false,xs.length⟩
  | y::ys =>
    let t := mul xs ys
    let m := mask xs y
    let r := add m.bits (false :: t.bits) false
    ⟨r.bits,t.work + 1 + m.work + r.work⟩

private theorem zeros (n : ℕ) : readWord (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,readWord,ih]

theorem mul_spec (xs ys : List Bool) (hf : readWord xs * readWord ys < 2 ^ xs.length) :
    readWord (mul xs ys).bits = readWord xs * readWord ys ∧
    (mul xs ys).bits.length = xs.length ∧
    (mul xs ys).work = xs.length + ys.length * (6 * xs.length + 1) := by
  induction ys with
  | nil => simp [mul,readWord,zeros]
  | cons y ys ih =>
    have h : readWord xs * readWord (y::ys) =
        readWord xs * digit y + 2 * (readWord xs * readWord ys) := by
      simp only [readWord,digit]
      ring
    rw [h] at hf
    obtain ⟨hr,hl,hw⟩ := ih (by omega)
    obtain ⟨hm,hn,hc⟩ := mask_spec xs y
    have e : readWord (mask xs y).bits + readWord (false :: (mul xs ys).bits) + digit false =
        readWord xs * readWord (y::ys) := by
      rw [hm,h,readWord,hr]
      simp [digit]
    obtain ⟨ha,hb,hd⟩ := add_spec (mask xs y).bits (false :: (mul xs ys).bits) false
      (by simp [hn,hl]) (by rw [e,h,hn]; exact hf)
    simp only [mul,ha,e,hb,hd,hn,hc,hw,List.length_cons,Nat.succ_mul]
    exact ⟨trivial,trivial,by omega⟩

theorem word_read (xs : List Bool) : (word xs.length (readWord xs)).bits = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [readWord,List.length_cons,word] <;>
      simp [show (1+2*readWord xs)/2 = readWord xs by omega,
        show (1+2*readWord xs)%2 = 1 by omega,ih]

def unitCost (b : ℕ) := b * (6*b+2)

theorem mul_word {x y b : ℕ} (hx : x.size ≤ b) (hy : y.size ≤ b) (hp : (x*y).size ≤ b) :
    mul (word b x).bits (word b y).bits =
      ⟨(word b (x*y)).bits,unitCost b⟩ := by
  have m := mul_spec (word b x).bits (word b y).bits
  rw [read_word (Nat.size_le.mp hx),read_word (Nat.size_le.mp hy),
    (word_shape b x).1,(word_shape b y).1] at m
  obtain ⟨hr,hl,hw⟩ := m (Nat.size_le.mp hp)
  have h := word_read (mul (word b x).bits (word b y).bits).bits
  rw [hr,hl] at h
  rw [h,show unitCost b = b+b*(6*b+1) by unfold unitCost; ring,← hw]

end CompoundTrace.RandomTape.Binary
