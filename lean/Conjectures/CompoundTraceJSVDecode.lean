import Conjectures.CompoundTraceJSVPolynomial

/-!
# Bounded input traversal and the positive matrix

Read at most the advertised packet length. For each matrix entry
prepend zero bits at the low end, or return the single bit 1 for
a zero entry. The resulting table is materialized before the walks.
-/

namespace CompoundTrace.RandomTape.JSV.Decode
open Encoding Finset

structure Header where
  count : ℕ
  rest : List Bool
  work : ℕ

def header : List Bool → Header
  | [] => ⟨0,[],1⟩
  | false::bs => ⟨0,bs,1⟩
  | true::bs =>
    let t := header bs
    ⟨t.count+1,t.rest,t.work+2⟩

theorem header_spec (bs : List Bool) :
    ((header bs).count,(header bs).rest) = readHeader bs ∧
    (header bs).rest.length ≤ bs.length ∧ (header bs).work ≤ 2*bs.length+1 := by
  induction bs with
  | nil => simp [header,readHeader]
  | cons b bs ih =>
    cases b
    · simp [header,readHeader]
    simp only [header,readHeader,← ih.1,List.length_cons]
    exact ⟨trivial,by omega,by omega⟩

structure Packet where
  n : ℕ
  b : ℕ
  data : List Bool
  work : ℕ

/-- The initial copy bounds the cost even for malformed inputs. The
fixed overhead includes the packet-size arithmetic and branch. -/
def parse (m : ℕ) (bs : List Bool) : Packet :=
  let r := header (bs.take m)
  let c := header r.rest
  ⟨r.count,c.count,c.rest,2*m+1+r.work+c.work+12⟩

def headerCost (m : ℕ) := 6*m+15

theorem parse_bound (m : ℕ) (bs : List Bool) :
    (parse m bs).work ≤ headerCost m ∧ (parse m bs).data.length ≤ m := by
  have h := List.length_take_le m bs
  have a := (header_spec (bs.take m)).2
  have b := (header_spec (header (bs.take m)).rest).2
  simp only [parse,headerCost]
  omega

def payload (bs : List Bool) := (readHeader (readHeader bs).2).2

theorem parse_dims {n b : ℕ} {bs : List Bool}
    (hl : bs.length = packet n b) (hd : dimensions bs = (n,b)) :
    (parse (packet n b) bs).n = n ∧ (parse (packet n b) bs).b = b ∧
      (parse (packet n b) bs).data = payload bs := by
  simp only [parse,List.take_of_length_le hl.le]
  simp only [dimensions,← (header_spec _).1] at hd
  simpa only [payload,← (header_spec _).1,Prod.mk.injEq,and_true] using hd

structure Datum where
  value : ℕ
  work : ℕ

def wordValue : List Bool → Datum
  | [] => ⟨0,1⟩
  | bit::bs =>
    let d := wordValue bs
    ⟨(if bit then 1 else 0) + 2*d.value,d.work+1⟩

theorem wordValue_spec (bs : List Bool) :
    (wordValue bs).value = readWord bs ∧ (wordValue bs).work = bs.length+1 := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x bs ih => simp [wordValue,readWord,ih]

def liftBits (k : ℕ) (xs : List Bool) :=
  if xs.any id then List.replicate k false ++ xs else [true]

private theorem zero_iff (xs : List Bool) : xs.any id = false ↔ readWord xs = 0 := by
  induction xs with
  | nil => simp [readWord]
  | cons x xs ih => cases x <;> simp [readWord,ih]

theorem liftBits_spec (k : ℕ) (xs : List Bool) :
    readWord (liftBits k xs) = max 1 (2^k*readWord xs) ∧
      (liftBits k xs).length ≤ k+xs.length+1 := by
  have shift : readWord (List.replicate k false ++ xs) = 2^k*readWord xs := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ,readWord,ih,pow_succ']; ring
  by_cases e : xs.any id = false
  · simp [liftBits,e,(zero_iff xs).mp e,readWord]
  have pos := Nat.pos_of_ne_zero (mt (zero_iff xs).mpr e)
  have ok : 1 ≤ 2^k * readWord xs := Nat.mul_pos (by positivity) pos
  simp [liftBits,Bool.eq_true_of_not_eq_false e,shift,max_eq_right ok]

variable {n b : ℕ}

/-- Two segment extractions cost at most six data traversals. Allow a
further two traversals to test for zero, two for the shift prefix,
and explicit index and array operations. -/
def entry (n b : ℕ) (data : List Bool) (p : Cell n) : Datum :=
  let xs := segment b p.2.val (segment (n*b) p.1.val data)
  let d := wordValue (liftBits (shift n b) xs)
  ⟨d.value,8*packet n b+2*shift n b+d.work+24⟩

def entryCost (n b : ℕ) := 8*packet n b + 3*shift n b + b + 26

theorem entry_bound (data : List Bool) (p : Cell n) :
    (entry n b data p).work ≤ entryCost n b := by
  let xs := segment b p.2.val (segment (n*b) p.1.val data)
  have hx : xs.length ≤ b := List.length_take_le _ _
  have h := (liftBits_spec (shift n b) xs).2
  unfold xs at h hx
  simp only [entry,entryCost,(wordValue_spec _).2]
  omega

structure Table (n : ℕ) where
  entries : Array Datum
  size : entries.size = n*n

def build (n b : ℕ) (data : List Bool) : Table n where
  entries := Array.ofFn fun i => entry n b data (finProdFinEquiv.symm i)
  size := Array.size_ofFn

def Table.cell (t : Table n) (i : Fin n) (j : Fin n) :=
  t.entries[(finProdFinEquiv (i,j)).val]'(by rw [t.size]; exact (finProdFinEquiv (i,j)).isLt)

def Table.matrix (t : Table n) : Input n := fun i j => (t.cell i j).value

def Table.work (t : Table n) := 1 + ∑ i, ∑ j, (t.cell i j).work

theorem cell_eq (data : List Bool) (i j : Fin n) :
    (build n b data).cell i j = entry n b data (i,j) := by
  unfold Table.cell
  simp only [build,Array.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]

def buildCost (n b : ℕ) := 1+n*(n*entryCost n b)

theorem build_bound (n b : ℕ) (data : List Bool) : (build n b data).work ≤ buildCost n b := by
  unfold Table.work buildCost
  apply Nat.add_le_add_left
  simp only [cell_eq]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    entry_bound (b:=b) data (i,j)).trans_eq ?_
  simp [sum_const,smul_eq_mul]

theorem build_eq {bs : List Bool} (hd : dimensions bs = (n,b)) :
    (build n b (payload bs)).matrix = positive b (decoded n bs) := by
  funext i j
  have e : (readHeader bs).1 = n := congrArg Prod.fst hd
  have f : (readHeader (readHeader bs).2).1 = b := congrArg Prod.snd hd
  simp only [Table.matrix,cell_eq,entry,(wordValue_spec _).1,(liftBits_spec _ _).1,
    positive,factor,decoded,decode,e,f,payload]

end CompoundTrace.RandomTape.JSV.Decode
