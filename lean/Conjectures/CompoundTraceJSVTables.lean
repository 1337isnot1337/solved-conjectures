import Conjectures.CompoundTraceJSVAdvanceCost
import Conjectures.CompoundTraceJSVThresholdCost

/-! Reading a stored estimate and forming the two matrices needed by
each stage. A grid uses a flat array indexed by row and column. -/

namespace CompoundTrace.RandomTape.JSV.Measure
open CompoundTrace.RandomTape.Binary Encoding Finset

variable {n h w : ℕ} {M : Input n} {x : Estimate n} {α : Type}

def grid (f : Fin n → Fin n → α) : Vector α (n*n) :=
  Vector.ofFn (fun k => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

def lookup (a : Vector α (n*n)) (i j : Fin n) : α := a[(finProdFinEquiv (i,j)).val]

theorem lookup_grid (f : Fin n → Fin n → α) (i j : Fin n) :
    lookup (grid f) i j = f i j := by
  simp only [lookup,grid,Vector.getElem_ofFn]
  exact congrArg (fun k => f k.1 k.2) (finProdFinEquiv.symm_apply_apply (i,j))

def Table.read (t : Table n) : Estimate n :=
  let a := grid (fun i j => Binary.read (t.cell i j).out)
  ⟨Binary.read t.P.out,lookup a⟩

/-- Reading the two words, one normalization and array access. -/
def decodeCost (n w : ℕ) := (1+n*n)*(2*(w+1)+reduceCost w+10)

theorem canonical_read {q : ℚ} {r : Fraction} (hp : 0 ≤ q) (hc : Canonical w r q) :
    Binary.read r = q := by
  rw [Binary.read,hc.inputs.1,hc.inputs.2,
    ← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hp),Rat.num_div_den]

theorem Table.read_eq {t : Table n} (hp : x.Nonnegative) (hc : Canonical w t.P.out x.P)
    (hh : ∀ i j, Canonical w (t.cell i j).out (x.H i j)) : t.read = x := by
  have he : lookup (grid (fun i j => Binary.read (t.cell i j).out)) = x.H := by
    funext i j
    rw [lookup_grid]
    exact canonical_read (hp.2 i j) (hh i j)
  rw [Table.read,he,canonical_read hp.1 hc]

def entryCost (w : ℕ) := (5*w+w+1)+3*(w+1)+16

/-- Load two words, select their minimum, and store it. The exponent
is an index, so the second word has just one set bit. -/
def entry (M : Input n) (h t : ℕ) (i j : Fin n) : ℕ × ℕ :=
  let w := h+1
  let r := smaller (word w (M i j)).bits (word w (2^level h t j)).bits
  (readWord r.bits,r.work+3*(w+1)+16)

theorem entry_eq (hu : ∀ i j, M i j ≤ 2^h) (t : ℕ) (i j : Fin n) :
    entry M h t i j = (atTime M h t i j,entryCost (h+1)) := by
  have a := (Nat.size_le_size (hu i j)).trans_eq Nat.size_pow
  have b : Nat.size (2^level h t j) ≤ h+1 := by
    rw [Nat.size_pow]
    exact Nat.add_le_add_right (min_le_left _ _) 1
  have z := (Nat.size_le_size (atTime_le M h t i j)).trans_eq Nat.size_pow
  rw [entry]
  simp only [smaller_eq a b,entryCost]
  exact Prod.ext (read_word (Nat.size_le.mp z)) rfl

def matrixCost (n h : ℕ) := n*(n*entryCost (h+1))+1

def matrix (M : Input n) (h t : ℕ) : Input n × ℕ :=
  let a := grid (entry M h t)
  (fun i j => (lookup a i j).1,(∑ i, ∑ j, (lookup a i j).2)+1)

theorem matrix_eq (hu : ∀ i j, M i j ≤ 2^h) (t : ℕ) :
    matrix M h t = (atTime M h t,matrixCost n h) := by
  simp [matrix,lookup_grid,entry_eq hu,matrixCost]

end CompoundTrace.RandomTape.JSV.Measure
