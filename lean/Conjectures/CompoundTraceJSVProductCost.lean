import Conjectures.CompoundTraceBinaryPackets
import Conjectures.CompoundTraceJSVIntegerWeights

/-! Fixed-width binary multiplication for the integer matching weights.
Every partial product fits, including on tapes with vanishing entries. -/

namespace CompoundTrace.RandomTape.JSV
open CompoundTrace.RandomTape.Binary Encoding Finset

def multiplyList (w m : ℕ) (f : Fin m → ℕ) :=
  product w m (fun i => Binary.load w (f i))

theorem list_size {m b : ℕ} (f : Fin m → ℕ) (hf : ∀ i, f i ≤ 2^b) :
    (∏ i, f i).size ≤ m*b+1 := by
  have h : ∏ i, f i ≤ 2^(m*b) := by
    apply (prod_le_prod₀ (s:=univ) (f:=f) (fun _ _ => Nat.zero_le _)
      (fun i _ => hf i)).trans_eq
    rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,mul_comm]
  exact (Nat.size_le_size h).trans_eq Nat.size_pow

theorem multiplyList_eq {w m b : ℕ} (f : Fin m → ℕ) (hf : ∀ i, f i ≤ 2^b)
    (hw : m*b+1 ≤ w) :
    multiplyList w m f = ⟨(word w (∏ i, f i)).bits,w+1+m*step w⟩ := by
  induction m with
  | zero =>
    simp [multiplyList,product,Binary.load,(word_shape w 1).2.2]
  | succ m ih =>
    have ht := (list_size _ hf).trans hw
    rw [Nat.succ_mul] at hw
    have he := ih (fun i => f i.succ) (fun i => hf i.succ) (by omega)
    have ha := (Nat.size_le_size (hf 0)).trans (Nat.size_pow.le.trans (by omega : b+1 ≤ w))
    have hb := (list_size (fun i => f i.succ) (fun i => hf i.succ)).trans (by omega : m*b+1 ≤ w)
    rw [Fin.prod_univ_succ] at ht ⊢
    unfold multiplyList at he ⊢
    rw [product,he]
    simp only [Binary.combine,Binary.load,mul_word ha hb ht,(word_shape w (f 0)).2.2]
    congr 1
    unfold step
    ring

variable {n : ℕ}

def multiplyCells (w : ℕ) (f : Cell n → ℕ) :=
  multiplyList w (n*n) (fun i => f (finProdFinEquiv.symm i))

theorem cells_eq {w b : ℕ} (f : Cell n → ℕ) (hf : ∀ i, (f i).size ≤ b) (hw : n*n*b+1 ≤ w) :
    multiplyCells w f = ⟨(word w (∏ i, f i)).bits,w+1+n*n*step w⟩ ∧
      (∏ i, f i).size ≤ w := by
  have h (i : Fin (n*n)) := (Nat.size_le.mp (hf (finProdFinEquiv.symm i))).le
  unfold multiplyCells
  rw [← Equiv.prod_comp finProdFinEquiv.symm f]
  exact ⟨multiplyList_eq _ h hw,(list_size _ h).trans hw⟩

end CompoundTrace.RandomTape.JSV
