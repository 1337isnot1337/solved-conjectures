import Conjectures.CompoundTraceJSVPositive

/-!
# Explicit monomial bounds in the length of an integer request

Build each resource polynomial from constants, the two dimensions,
addition and multiplication. Each operation carries a bound A*(m+1)^d
where m is the packet size. In particular, the number of random bits
and the result width are controlled for every tape.
-/

namespace CompoundTrace.RandomTape.JSV

structure Envelope where
  eval : ℕ → ℕ → ℕ
  A : ℕ
  d : ℕ
  bound : ∀ n b, eval n b ≤ A * (packet n b+1)^d

namespace Envelope

def rows : Envelope where
  eval n _ := n
  A := 1
  d := 1
  bound n b := by simp only [one_mul,pow_one,packet]; omega

def digits : Envelope where
  eval _ b := b
  A := 1
  d := 1
  bound n b := by simp only [one_mul,pow_one,packet]; omega

def length : Envelope where
  eval := packet
  A := 1
  d := 1
  bound n b := by simp

def const (c : ℕ) : Envelope where
  eval _ _ := c
  A := c
  d := 0
  bound n b := by simp

instance (k : ℕ) : OfNat Envelope k where
  ofNat := const k

instance : Add Envelope where
  add x y := {
    eval := fun n b => x.eval n b + y.eval n b
    A := x.A + y.A
    d := max x.d y.d
    bound := by
      intro n b
      rw [add_mul]
      exact Nat.add_le_add
        ((x.bound n b).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
          (Nat.succ_pos _) (le_max_left _ _))))
        ((y.bound n b).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
          (Nat.succ_pos _) (le_max_right _ _)))) }

instance : Mul Envelope where
  mul x y := {
    eval := fun n b => x.eval n b * y.eval n b
    A := x.A * y.A
    d := x.d + y.d
    bound := by
      intro n b
      rw [pow_add,mul_mul_mul_comm]
      exact Nat.mul_le_mul (x.bound _ _) (y.bound _ _) }

instance : Pow Envelope ℕ where
  pow x k := {
    eval := fun n b => (x.eval n b)^k
    A := x.A^k
    d := x.d*k
    bound := by
      intro n b
      rw [pow_mul,← mul_pow]
      exact Nat.pow_le_pow_left (x.bound _ _) k }

def scale := 5 + rows*(rows+digits)
def h := scale+digits
def T := rows*h
def R := 1024*(rows+1)^2*(T+1)
def N := 4*R^2*(4*T+1)*(rows*rows+2)

def D : Envelope :=
  let n := rows
  let r := n*n*(n*(64*n+4))
  let p := n*n*(10+8*r)
  4*(p+n*(2*r+8*n*p))+1

def steps : Envelope :=
  let n := rows
  let b := 3+2*n+n*(n+h)
  2*D*(2*(n*n+1))*(b+2*(2*R+1))

def random := T * (N * (steps*(rows*rows+(2*R+1+steps))))

def extra : Envelope :=
  let obs := 2*rows*h+4
  let mean := 1+N*(obs+1)+(N+1)
  2+2*mean

def state := (rows+1)^2+1+T*extra
def reply := state + (scale*rows+1)

theorem h_eq (n b : ℕ) : h.eval n b = height n b := rfl
theorem T_eq (n b : ℕ) : T.eval n b = rounds n (height n b) := rfl
theorem N_eq (n b : ℕ) : N.eval n b = draws n (rounds n (height n b)) := rfl
theorem D_eq (n b : ℕ) : D.eval n b = relaxation n := rfl
theorem steps_eq (n b : ℕ) : steps.eval n b = walkSteps n (height n b) := rfl
theorem state_eq (n b : ℕ) :
    state.eval n b = stateBits n (height n b) (rounds n (height n b)) := rfl

theorem random_eval (n b : ℕ) : budget n b ≤ random.eval n b :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (walkBits_le n (height n b)))

theorem reply_eval (n b : ℕ) : outputBits n b = reply.eval n b := rfl

theorem random_bound (n b : ℕ) : budget n b ≤ allowance random.A random.d n b :=
  (random_eval n b).trans (random.bound n b)

theorem reply_bound (n b : ℕ) : outputBits n b ≤ allowance reply.A reply.d n b :=
  reply.bound n b

end Envelope
end CompoundTrace.RandomTape.JSV
