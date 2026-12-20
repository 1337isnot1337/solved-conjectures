import Conjectures.CompoundTraceJSVProductCost

/-! A binary implementation of both branches of the matching weight.
Numerators enter by magnitude even on an unsuccessful random tape. -/

namespace CompoundTrace.RandomTape.JSV
open CompoundTrace.RandomTape.Binary Encoding Finset

variable {n : ℕ}

def factorH (x : Estimate n) (s : State n) (c : Cell n) :=
  match s.1 with
  | none => (coeff x c).den
  | some a => if c = (a,s.2 a) then (coeff x c).num.natAbs else (coeff x c).den

def factorM (M : Input n) (s : State n) (i : Fin n) :=
  match s.1 with
  | none => M (s.2 i) i
  | some a => if i = a then 1 else M (s.2 i) i

theorem factors (M : Input n) (x : Estimate n) (s : State n) :
    (∏ c, factorH x s c) * (∏ i, factorM M s i) = weight M x s := by
  rcases s with ⟨_|a,σ⟩ <;> rfl

def weightNode (M : Input n) (x : Estimate n) (w : ℕ) (s : State n) : Node :=
  let a := multiplyCells w (factorH x s)
  let b := multiplyList w n (factorM M s)
  let t := Binary.combine a b
  ⟨t.bits,t.work+6*(n*n+n+1)⟩

def weightCost (n w : ℕ) :=
  w+1+n*n*step w + (w+1+n*step w) + unitCost w + 6*(n*n+n+1)

theorem weightNode_eq {M : Input n} {x : Estimate n} {h b w : ℕ}
    (hu : ∀ i j, M i j ≤ 2^h)
    (hx : ∀ i j, (x.H i j).num.natAbs.size ≤ b ∧ (x.H i j).den.size ≤ b)
    (hw : weightBits n h b ≤ w) (s : State n) :
    weightNode M x w s = ⟨(word w (weight M x s)).bits,weightCost n w⟩ := by
  have ht := (weight_bound hu hx s).trans hw
  unfold weightBits at hw
  have hf (c : Cell n) : (factorH x s c).size ≤ b := by
    unfold factorH
    split
    · exact (hx _ _).2
    split
    · exact (hx _ _).1
    exact (hx _ _).2
  have hg (i : Fin n) : factorM M s i ≤ 2^h := by
    unfold factorM
    split
    · exact hu _ _
    split
    · exact Nat.one_le_two_pow
    exact hu _ _
  obtain ⟨he,ha⟩ := cells_eq _ hf (show n*n*b+1 ≤ w by omega)
  have hl : n*h+1 ≤ w := by omega
  have hc := (list_size _ hg).trans hl
  rw [← factors] at ht ⊢
  unfold weightNode
  rw [he,multiplyList_eq _ hg hl]
  simp only [Binary.combine,mul_word ha hc ht,weightCost]

end CompoundTrace.RandomTape.JSV
