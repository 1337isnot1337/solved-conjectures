import Conjectures.CompoundTraceJSVRecover

/-! # Metered construction of the exact initial count -/

namespace CompoundTrace.RandomTape.JSV
open CompoundTrace.RandomTape.Binary Encoding Finset

def firstBits (n : ℕ) := n*n+1

/-- Initial hole parameters are given by a constant table. Compute
the factorial by multiplying 1,...,n at a common width. -/
def setupEstimate (n : ℕ) : Estimate n × ℕ :=
  let w := firstBits n
  let p := multiplyList w n (fun j => j.val+1)
  (⟨readWord p.bits,fun _ _ => n⟩,p.work + (w+1) + 4*(n+1) + 8)

def setupEstimateCost (n : ℕ) :=
  let w := firstBits n
  w+1+n*step w + (w+1) + 4*(n+1) + 8

theorem setupEstimate_eq (n : ℕ) : setupEstimate n = (first n,setupEstimateCost n) := by
  let f : Fin n → ℕ := fun j => j.val+1
  have h (i : Fin n) : f i ≤ 2^n := (show i.val+1 ≤ n from i.isLt).trans Nat.lt_two_pow_self.le
  have e : ∏ i, f i = n.factorial := by
    rw [Fin.prod_univ_eq_prod_range (fun i => i+1),Finset.prod_range_add_one_eq_factorial]
  have size : n.factorial.size ≤ firstBits n := e ▸ list_size f h
  have eq := multiplyList_eq (w:=firstBits n) f h le_rfl
  rw [e] at eq
  unfold setupEstimate
  dsimp only
  change ((⟨readWord (multiplyList (firstBits n) n f).bits,fun _ _ => n⟩ : Estimate n),
    (multiplyList (firstBits n) n f).work + (firstBits n+1) + 4*(n+1) + 8) = _
  rw [eq]
  simp only [read_word (Nat.size_le.mp size),first,setupEstimateCost]

theorem Estimate.Fits.enlarge {n s t : ℕ} {x : Estimate n}
    (hx : x.Fits s) (h : s ≤ t) : x.Fits t :=
  ⟨hx.1.mono h,fun i j => (hx.2 i j).mono h⟩

theorem stateBits_le {n h s t : ℕ} (e : s ≤ t) : stateBits n h s ≤ stateBits n h t :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ e) _

end CompoundTrace.RandomTape.JSV
