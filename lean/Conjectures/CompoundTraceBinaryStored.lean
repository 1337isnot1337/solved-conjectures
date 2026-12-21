import Conjectures.CompoundTraceBinaryGrid
import Conjectures.CompoundTraceAssignFinal

/-! Use the stored request words directly. A load copies the requested
number of low bits and appends zeros when the source is shorter. The
proof identifies this bit for bit with the abstract rational access
used in the costed reduction. -/

namespace CompoundTrace.RandomTape.Binary
open Encoding AssignmentSolver

def copyBits : ℕ → List Bool → List Bool
  | 0, _ => []
  | b+1, [] => false :: copyBits b []
  | b+1, x::xs => x :: copyBits b xs

def loadBits (b : ℕ) (xs : List Bool) : Node := ⟨copyBits b xs,b+1⟩

theorem load_bits (b : ℕ) (xs : List Bool) : loadBits b xs = load b (readWord xs) := by
  have hc : copyBits b xs = (word b (readWord xs)).bits := by
    induction b generalizing xs with
    | zero => rfl
    | succ b ih =>
      cases xs with
      | nil =>
        rw [copyBits,ih]
        rfl
      | cons x xs =>
        rw [copyBits,ih]
        simp only [word,readWord]
        cases x <;> simp [show (1+2*readWord xs)/2 = readWord xs by omega,
          show (1+2*readWord xs)%2 = 1 by omega]
  simp only [loadBits,load,hc,(word_shape _ _).2.2]

variable {n : ℕ}

def copyCell (M : Fin n → Fin n → Fraction) (b : ℕ) (i j : Fin n) : Node :=
  product b n fun t =>
    if t = i then loadBits b (M t j).top else loadBits b (M t j).bot

def copyDivisor (M : Fin n → Fin n → Fraction) (w : ℕ) :=
  product w n fun j => product w n fun i => loadBits w (M i j).bot

def copyPacket (M : Fin n → Fin n → Fraction) (b : ℕ) : Frame :=
  header n (header b (pack n fun i => pack n fun j =>
    let a := copyCell M b i j
    ⟨a.bits,1,a.work⟩))

private theorem copy_eq {J : Type} (u : J ≃ Fin n) (D : J → J → ℚ)
    {M : Fin n → Fin n → Fraction} {w : ℕ}
    (h : ∀ i j, Canonical w (M i j) (D (u.symm i) (u.symm j))) (b z : ℕ) :
    copyPacket M b = build u D b ∧ copyDivisor M z = divisor u D z := by
  have hc (i j : Fin n) : copyCell M b i j = cell u D b i j := by
    unfold copyCell cell
    congr 1
    funext t
    simp only [load_bits,(h t j).inputs.1,(h t j).inputs.2]
    split <;> rfl
  simp only [copyPacket,hc,copyDivisor,load_bits,fun i j => (h i j).inputs.2]
  exact ⟨rfl,rfl⟩

variable {I : Type} [Fintype I] [LinearOrder I] {A d : ℕ} (S : Sampler A d)
  (e : I ≃ Fin (Fintype.card I)) (Q : I → I → ℚ) (ε δ : ℚ) (k : Degree I)
  (ω : Tape A d Q ε δ)

def storedTrial (v : Requests Q ε) (w : ℕ) (j : Calls Q ε δ) : Calc :=
  let b := width Q ε
  let n := order Q ε
  let M := fun i l => (fetch Q ε v j.2 i l).out
  let f := copyPacket M b
  let y := S.draw (packet n b) f.bits (ω j.1)
  let z := copyDivisor M (n*b+1)
  let q := y.reply.value
  let r := divide (words w q.num.natAbs q.den) (words w (readWord z.bits) 1)
  ⟨r.out,f.work + z.work + (n*b+1+1) + y.charge + (4*(w+1)+r.work)⟩

theorem stored_trial (hQ : ∀ i j, 0 ≤ Q i j) (w : ℕ) (j : Calls Q ε δ) :
    storedTrial S Q ε δ ω (materialize e Q ε) w j = trial S e Q ε δ ω w j := by
  obtain ⟨ha,hb⟩ := copy_eq (index e Q ε j.2) (closed (request Q ε j.2))
    (M:=fun i l => (fetch Q ε (materialize e Q ε) j.2 i l).out)
    (fun i l => (materialize_spec e Q ε hQ j.2 i l).1)
    (width Q ε) (order Q ε*width Q ε+1)
  simp only [storedTrial,ha,hb,trial]

def storedPoint (v : Requests Q ε) (w : ℕ) (i : Schedule Q ε) : Calc :=
  let a := Vector.ofFn fun j : Trials Q ε δ => storedTrial S Q ε δ ω v w (j,i)
  let r := middle fun j : Trials Q ε δ => a[j.val].out
  ⟨r.out,r.work + ∑ j : Trials Q ε δ, (a[j.val].work + 2)⟩

def storedEval (v : Requests Q ε) (w : ℕ) : Calc :=
  let t := decideFlags Q k
  let a := post w k.val t.constant t.unsupported (storedPoint S Q ε δ ω v w)
  ⟨a.out,t.work+a.work⟩

def postWidth (A d : ℕ) :=
  let n := Fintype.card I
  let t := duration n ε
  let h := height n (digits Q)+1
  working (trialBits Q ε A d) t (steps n (digits Q) t) k.val h (2*h+t)

theorem stored_eq (hQ : ∀ i j, 0 ≤ Q i j) :
    storedEval S Q ε δ k ω (materialize e Q ε) (postWidth Q ε k A d) =
      evaluate S e Q ε δ k ω := by
  have h (w : ℕ) :
      storedPoint S Q ε δ ω (materialize e Q ε) w = atPoint S e Q ε δ ω w := by
    funext i
    simp only [storedPoint,atPoint,stored_trial S e Q ε δ ω hQ]
  simp only [storedEval,h,evaluate,compute,postWidth]

end CompoundTrace.RandomTape.Binary
