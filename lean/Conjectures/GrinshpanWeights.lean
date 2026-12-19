import Conjectures.GrinshpanCatalan

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

/-- The sharp weight for column k at degree P and output index n. -/
def weight (n P k : ℕ) : ℝ :=
  2 * k * ((n+P).factorial : ℝ) /
    (((P+k).factorial:ℝ) * ((P-k).factorial:ℝ) *
      ((n-P-1).factorial:ℝ) * ((n:ℝ)^2-(k:ℝ)^2))

def raw (n P k : ℕ) : ℝ :=
  2 * k * ((n+P-1).factorial : ℝ) /
    (((P+k).factorial:ℝ) * ((P-k).factorial:ℝ) * ((n-P).factorial:ℝ))

def segment (n P k : ℕ) : ℝ :=
  raw n P k * ((n:ℝ)^2-(P:ℝ)^2) / ((n:ℝ)^2-(k:ℝ)^2)

theorem diff_pos (hk : k < n) : 0 < (n:ℝ)^2-(k:ℝ)^2 := by
  have h : (k:ℝ) < n := by exact_mod_cast hk
  nlinarith

theorem segment_eq (hn : P < n) :
    segment n P k = weight n P k := by
  have hx : ((n-P:ℕ):ℝ) = (n:ℝ)-P := Nat.cast_sub hn.le
  have hd : ((n-P).factorial:ℝ) = ((n:ℝ)-P) * ((n-P-1).factorial:ℝ) := by
    conv_lhs =>
      rw [← Nat.sub_add_cancel (show 1 ≤ n-P by omega),Nat.factorial_succ]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n-P),Nat.cast_mul,hx]
  have hs : ((n+P).factorial:ℝ) = ((n:ℝ)+P) * ((n+P-1).factorial:ℝ) := by
    conv_lhs =>
      rw [← Nat.sub_add_cancel (show 1 ≤ n+P by omega),Nat.factorial_succ]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n+P),Nat.cast_mul,Nat.cast_add]
  have h0 : (0:ℝ) < n-P := sub_pos.mpr (by exact_mod_cast hn)
  have hf := factorial_pos (n-P-1)
  have hg := factorial_pos (P-k)
  have hi := factorial_pos (P+k)
  rw [segment,raw,weight,hd,hs]
  field_simp
  ring

theorem bridge (hk : k ≤ P) (hn : P < n) :
    weight n P k = raw n (P+1) k * (((P:ℝ)+1)^2-(k:ℝ)^2) /
      ((n:ℝ)^2-(k:ℝ)^2) := by
  have h0 : (0:ℝ) < P+1-k := sub_pos.mpr (by exact_mod_cast (Nat.lt_succ_of_le hk))
  have ha : ((P+1-k).factorial:ℝ) = (P+1-(k:ℝ)) * ((P-k).factorial:ℝ) := by
    rw [show P+1-k=P-k+1 by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,Nat.cast_sub hk]
    ring
  have hb : ((P+1+k).factorial:ℝ) = ((P:ℝ)+k+1) * ((P+k).factorial:ℝ) := by
    rw [show P+1+k=P+k+1 by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,Nat.cast_add]
  have hf := factorial_pos (n-P-1)
  have hg := factorial_pos (P-k)
  have hi := factorial_pos (P+k)
  have hd := diff_pos (hk.trans_lt hn)
  rw [weight,raw,ha,hb,show n+(P+1)-1=n+P by omega,show n-(P+1)=n-P-1 by omega]
  field_simp
  ring

theorem split_weight (hk : k ≤ P) (hn : P < n) :
    segment n (P+1) k + weight n P k = raw n (P+1) k := by
  rw [bridge hk hn,segment,Nat.cast_add,Nat.cast_one]
  have hd := diff_pos (hk.trans_lt hn)
  field_simp
  ring

theorem end_weight (hk : k ≤ P) : weight (P+1) P k = raw (P+1) (P+1) k := by
  have h := split_weight hk (Nat.lt_succ_self _)
  rwa [segment,sub_self,mul_zero,zero_div,zero_add] at h

theorem first_weight (hk : k < n) : weight n k k = raw n k k := by
  rw [← segment_eq hk,segment,mul_div_cancel_right₀ _ (diff_pos hk).ne']

end
end Grinshpan
