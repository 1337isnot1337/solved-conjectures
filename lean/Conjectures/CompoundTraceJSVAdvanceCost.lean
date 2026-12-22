import Conjectures.CompoundTraceJSVObserveCost

/-! Compute one new estimate from a stored batch. All fractions are
reduced before storage. Recomputing the perfect frequency for each
entry avoids assuming shared evaluation of the empirical averages. -/

namespace CompoundTrace.RandomTape.JSV
open CompoundTrace.RandomTape.Binary Finset

namespace Measure

variable {n h b w N : ℕ} {M M' : Input n} {x : Estimate n}

structure Table (n : ℕ) where
  P : Calc
  H : Array Calc
  size : H.size = n*n

def Table.cell (t : Table n) (i j : Fin n) : Calc :=
  t.H[(finProdFinEquiv (i,j)).val]'(by rw [t.size]; exact (finProdFinEquiv (i,j)).isLt)

def Table.work (t : Table n) := t.P.work + ∑ i, ∑ j, (t.cell i j).work

def tabulate (p : Calc) (f : Fin n → Fin n → Calc) : Table n :=
  ⟨p,Array.ofFn (fun k : Fin (n*n) => f (finProdFinEquiv.symm k).1
    (finProdFinEquiv.symm k).2),by simp⟩

theorem tabulate_cell (p : Calc) (f : Fin n → Fin n → Calc) (i j : Fin n) :
    (tabulate p f).cell i j = f i j := by
  simp only [Table.cell,tabulate,Array.getElem_ofFn]
  exact congrArg (fun k => f k.1 k.2) (finProdFinEquiv.symm_apply_apply (i,j))

def save (w : ℕ) (c : Calc) : Calc :=
  let d := reduce w c.out
  ⟨d.out,c.work+d.work+12⟩

theorem Priced.save {c : Calc} {q : ℚ} {k : ℕ} (a : Priced w b k c q) :
    Canonical w (save w c).out q ∧ (save w c).work ≤ k+reduceCost w+12 := by
  obtain ⟨l,r⟩ := reduce_spec a.rep
  exact ⟨l, Nat.add_le_add_right (Nat.add_le_add a.work r) 12⟩

def principal (w : ℕ) (M M' : Input n) (x : Estimate n) (v : Fin N → State n) :=
  save w (mulQ (copy w x.P)
    (divQ w (mulQ (lit w 2) (meanQ w M M' v (some none))) (meanQ w M M' v none)))

def parameter (w : ℕ) (M M' : Input n) (x : Estimate n) (v : Fin N → State n)
    (i j : Fin n) :=
  save w (divQ w (mulQ (copy w (x.H i j)) (meanQ w M M' v none))
    (meanQ w M M' v (some (some (i,j)))))

def principalCost (w n N : ℕ) := readCost w + (readCost w + empiricalCost w n N +
  multCost w + empiricalCost w n N + divCost w) + multCost w + reduceCost w + 12

def parameterCost (w n N : ℕ) := readCost w + empiricalCost w n N + multCost w +
  empiricalCost w n N + divCost w + reduceCost w + 12

def advance (h b : ℕ) (M M' : Input n) (x : Estimate n) (v : Fin N → State n) : Table n :=
  let w := b+extraBits n h N
  tabulate (principal w M M' x v) (parameter w M M' x v)

end Measure

open Measure

def advanceCost (n h N b : ℕ) :=
  let w := b+extraBits n h N
  principalCost w n N + n*(n*parameterCost w n N)

namespace Measure

variable {n h b N : ℕ} {M M' : Input n} {x : Estimate n}

theorem advance_spec (hu : ∀ i j, M i j ≤ 2^h) (hv : ∀ i j, M' i j ≤ 2^h)
    (hx : x.Fits b) (hp : x.Nonnegative) (v : Fin N → State n) :
    let t := advance h b M M' x v
    let y := x.advance M M' v
    let w := b+extraBits n h N
    Canonical w t.P.out y.P ∧ (∀ i j, Canonical w (t.cell i j).out (y.H i j)) ∧
      t.work ≤ advanceCost n h N b := by
  let w := b+extraBits n h N
  have hw : w = b + (2+2*meanBits n h N) := rfl
  have hc := mean_spec hu hv (by omega : meanBits n h N ≤ w) v
  have two := lit_spec (a:=2) (b:=2) le_rfl (by decide) (by omega : 2 ≤ w)
  rw [Nat.cast_ofNat] at two
  have p := copy_spec hp.1 hx.1 (by omega : b ≤ w)
  have z := (two.mul (hc (some none)) (by omega)).div (hc none) (by omega)
  have pp := (p.mul z (by omega)).save
  have e (i j : Fin n) :
      Canonical w (parameter w M M' x v i j).out ((x.advance M M' v).H i j) ∧
        (parameter w M M' x v i j).work ≤ parameterCost w n N := by
    have u := copy_spec (hp.2 i j) (hx.2 i j) (by omega : b ≤ w)
    exact ((u.mul (hc none) (by omega)).div (hc (some (some (i,j)))) (by omega)).save
  refine ⟨pp.1,fun i j => ?_,Nat.add_le_add pp.2 ?_⟩
  · simp only [advance,tabulate_cell]
    exact (e i j).1
  simp only [advance,tabulate_cell]
  refine (sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => (e i j).2).trans_eq ?_
  simp [w]

end Measure
end CompoundTrace.RandomTape.JSV
