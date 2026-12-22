import Conjectures.CompoundTraceJSVCost

/-! The tape equivalence only splits the original array into consecutive
bit strings. No enumeration of the tape space is needed. -/

namespace CompoundTrace.RandomTape.JSV
open Encoding Finset

private theorem takeBits {m : ℕ} (v : Bits m) :
    readWord (List.ofFn v) = (Chain.word m v).val := by
  change _ = (finFunctionFinEquiv (fun i => finTwoEquiv.symm (v i))).val
  rw [finFunctionFinEquiv_apply]
  induction m with
  | zero => simp [readWord]
  | succ m ih =>
    rw [List.ofFn_succ,readWord,Fin.sum_univ_succ,ih]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    have he (b : Bool) : (if b then 1 else 0 : ℕ) = (finTwoEquiv.symm b).val := by
      cases b <;> rfl
    rw [he,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

private theorem append_bits (a b : List Bool) :
    readWord (a++b) = readWord a + 2^a.length * readWord b := by
  induction a with
  | nil => simp [readWord]
  | cons i a ih =>
    rw [List.cons_append,readWord,readWord,ih,List.length_cons,pow_succ]
    ring

theorem split_words {k s : ℕ} (v : Bits (k+s)) :
    let d := Chain.dice (Equiv.refl (Fin (2^k))) s v
    (word s d.2.val).bits ++ (word k d.1.val).bits = List.ofFn v := by
  let d := Chain.dice (Equiv.refl (Fin (2^k))) s v
  have eq : d.2.val + 2^s*d.1.val = (Chain.word (k+s) v).val := by
    exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply
      (finCongr (pow_add 2 k s) (Chain.word (k+s) v)))
  let a := (word s d.2.val).bits ++ (word k d.1.val).bits
  have len : a.length = k+s := by
    simp only [a,List.length_append,(word_shape s _).1,(word_shape k _).1,add_comm]
  have read : readWord a = readWord (List.ofFn v) := by
    rw [takeBits,← eq]
    unfold a
    rw [append_bits,(word_shape s _).1,read_word d.2.isLt,read_word d.1.isLt]
  have ha := Binary.word_read a
  have hv := Binary.word_read (List.ofFn v)
  rw [List.length_ofFn] at hv
  rw [read,len,hv] at ha
  exact ha.symm

theorem tape_slice {k s t : ℕ} (u : Bits (t*(k+s))) (i : Fin t) :
    let d := Chain.tape (Equiv.refl (Fin (2^k))) s t u i
    (word s d.2.val).bits ++ (word k d.1.val).bits =
      List.ofFn (fun j : Fin (k+s) => u (finProdFinEquiv (i,j))) :=
  split_words (k:=k) (s:=s) (fun j => u (finProdFinEquiv (i,j)))

end CompoundTrace.RandomTape.JSV
