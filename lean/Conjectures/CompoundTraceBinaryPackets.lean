import Conjectures.CompoundTraceBinary
import Conjectures.CompoundTraceOracleTraffic

/-! Clear denominators in an integer permanent request by multiplying the
binary words for its factors. Produce the packet bits and the divisor bits
together with their work counts. -/

namespace CompoundTrace.RandomTape.Binary
open Encoding IntegerQuery

/-- Charge one input access and one shift-and-emit step per input bit. -/
def load (b x : ℕ) : Node :=
  let a := word b x
  ⟨a.bits,a.work⟩

def combine (a b : Node) : Node :=
  let t := mul a.bits b.bits
  ⟨t.bits,a.work+b.work+t.work⟩

def product (w : ℕ) : (n : ℕ) → (Fin n → Node) → Node
  | 0, _ => load w 1
  | n+1, f => combine (f 0) (product w n fun i => f i.succ)

def step (w : ℕ) := unitCost w + w + 1

private def Matches (w : ℕ) (a : Products.Item) (t : Node) : Prop :=
  a.value.size ≤ a.peak ∧
    (a.peak ≤ w → t = ⟨(word w a.value).bits,w+1+a.count*step w⟩)

private theorem matches_load (w x : ℕ) : Matches w (Products.number x) (load w x) := by
  refine ⟨le_rfl,fun _ => ?_⟩
  simp only [load,Products.number,(word_shape w x).2.2,zero_mul,add_zero]

private theorem matches_combine {w : ℕ} {a b : Products.Item} {x y : Node}
    (ha : Matches w a x) (hb : Matches w b y) :
    Matches w (Products.multiply a b) (combine x y) := by
  refine ⟨le_max_left _ _,fun h => ?_⟩
  obtain ⟨hp,hab⟩ := max_le_iff.mp h
  obtain ⟨hx,hy⟩ := max_le_iff.mp hab
  rw [ha.2 hx,hb.2 hy]
  simp only [combine,Products.multiply,mul_word (ha.1.trans hx) (hb.1.trans hy) hp]
  congr 1
  unfold step
  ring

private theorem matches_product {w n : ℕ} {f : Fin n → Products.Item} {g : Fin n → Node}
    (h : ∀ i, Matches w (f i) (g i)) : Matches w (Products.product n f) (product w n g) := by
  induction n with
  | zero => exact matches_load w 1
  | succ n ih =>
    exact matches_combine (h 0)
      (ih (f:=fun i => f i.succ) (g:=fun i => g i.succ) fun i => h i.succ)

variable {J : Type} {n : ℕ} (u : J ≃ Fin n) (D : J → J → ℚ)

/-- Numerator in row i and all the other denominators in column j. -/
def cell (b : ℕ) (i j : Fin n) : Node :=
  product b n fun t =>
    let q := D (u.symm t) (u.symm j)
    load b (if t = i then q.num.natAbs else q.den)

def divisor (w : ℕ) :=
  product w n fun j => product w n fun i => load w (D (u.symm i) (u.symm j)).den

private def entry (a : Node) : Frame := ⟨a.bits,1,a.work⟩

def build (b : ℕ) : Frame :=
  header n (header b (pack n fun i => pack n fun j => entry (cell u D b i j)))

def bump (d : ℕ) (a : Frame) : Frame := {a with work := a.work + d}

private theorem pack_bump {f g : Fin n → Frame} {d : ℕ} (h : ∀ i, f i = bump d (g i)) :
    pack n f = bump (n*d) (pack n g) := by
  induction n with
  | zero => simp [pack,bump]
  | succ n ih =>
    have hl := ih (f:=fun i => f i.succ) (g:=fun i => g i.succ) (fun i => h i.succ)
    rw [pack,pack,hl,h 0]
    simp only [join,bump,Nat.succ_mul]
    congr 1
    omega

variable [Fintype J]

theorem divisor_eq {w : ℕ} (hw : n*(n*digits D+1)+1 ≤ w) :
    divisor u D w = ⟨(word w (scale D)).bits,w+1+n*(n+1)*step w⟩ := by
  have hm : Matches w (Products.overall u D) (divisor u D w) :=
    matches_product fun _ => matches_product fun _ => matches_load _ _
  have h := hm.2 ((Products.overall_fits u D).2.trans hw)
  rw [Products.overall_eq,Products.overall_count] at h
  exact h

theorem divisor_read {w : ℕ} (hw : n*(n*digits D+1)+1 ≤ w) :
    readWord (divisor u D w).bits = scale D := by
  have hf := (Products.overall_fits u D).1.trans hw
  rw [Products.overall_eq] at hf
  rw [divisor_eq u D hw]
  exact read_word (Nat.size_le.mp hf)

variable [DecidableEq J]

theorem cell_eq {b : ℕ} (hb : n*digits D+1 ≤ b) (i j : Fin n) :
    cell u D b i j =
      ⟨(word b (integer D (u.symm i) (u.symm j))).bits,b+1+n*step b⟩ := by
  have hm : Matches b (Products.cell u D i j) (cell u D b i j) :=
    matches_product fun _ => matches_load _ _
  have h := hm.2 ((Products.cell_fits u D i j).2.trans hb)
  rw [Products.cell_eq,Products.cell_count] at h
  exact h

/-- The binary computation emits exactly the integer packet. Its extra
work is n³ multiplications and their additional input words. -/
theorem build_eq {b : ℕ} (hb : n*digits D+1 ≤ b) :
    build u D b = bump (n*n*n*step b)
      (encode n b (fun i j => integer D (u.symm i) (u.symm j))) := by
  have e (i j : Fin n) : entry (cell u D b i j) =
      bump (n*step b) (word b (integer D (u.symm i) (u.symm j))) := by
    rw [cell_eq u D hb]
    simp only [entry,bump,(word_shape _ _).2.1,(word_shape _ _).2.2]
  have h := pack_bump (n:=n) fun i => pack_bump (e i)
  unfold build encode
  rw [h]
  simp only [header,bump]
  congr 1
  ring

end CompoundTrace.RandomTape.Binary
