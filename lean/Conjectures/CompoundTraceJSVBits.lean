import Conjectures.CompoundTraceJSVRounding
import Conjectures.CompoundTraceRandomTape
import Mathlib.Algebra.BigOperators.Fin

/-! Reindexing a fair tape as independent blocks for a label and a
comparison. The maps are executable and use the supplied enumeration
of labels. -/

namespace CompoundTrace.RandomTape.JSV.Chain
open Finset

variable {F : Type} {k : ℕ}

def word (n : ℕ) : Bits n ≃ Fin (2^n) :=
  ((Equiv.refl (Fin n)).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

def dice (e : Fin (2^k) ≃ F) (s : ℕ) : Bits (k+s) ≃ F × Fin (2^s) :=
  (((word (k+s)).trans (finCongr (pow_add 2 k s))).trans finProdFinEquiv.symm).trans
    (e.prodCongr (Equiv.refl _))

def tape (e : Fin (2^k) ≃ F) (s t : ℕ) :
    Bits (t*(k+s)) ≃ (Fin t → F × Fin (2^s)) :=
  ((finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.curry _ _ _)).trans ((Equiv.refl _).arrowCongr (dice e s))

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def mean (g : I → ℝ) := (∑ x, g x) / (Fintype.card I : ℝ)

theorem mean_reindex (e : I ≃ J) (f : I → ℝ) (g : J → ℝ) (h : ∀ i, f i = g (e i)) :
    mean f = mean g := by
  unfold mean
  rw [Fintype.card_congr e,Fintype.sum_equiv e f g h]

theorem mean_prod (g : I × J → ℝ) :
    mean g = mean (fun i => mean (fun j => g (i,j))) := by
  unfold mean
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div,← div_mul_eq_div_div]
  rw [mul_comm (Fintype.card I : ℝ)]

theorem mean_fair (g : I → ℝ) :
    mean g = ∑ i, fair i * g i := by
  simp only [mean,fair,← mul_sum,div_eq_inv_mul]

theorem mean_coin (s m : ℕ) (h : m ≤ 2^s) (x y : ℝ) :
    mean (fun i : Fin (2^s) => if i.val < m then y else x) = mix ((m:ℝ)/2^s) x y := by
  have eq (i : Fin (2^s)) : (if i.val < m then y else x) =
      x + (if i.val < m then y-x else 0) := by split <;> ring
  have hs : (range (2^s)).filter (fun i => i < m) = range m := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    omega
  simp only [mean,eq,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then y-x else 0),
    ← sum_filter,hs,sum_const,card_range,nsmul_eq_mul]
  push_cast
  unfold mix
  field_simp

end
end CompoundTrace.RandomTape.JSV.Chain
