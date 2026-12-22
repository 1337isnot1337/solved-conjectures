import Conjectures.GrinshpanSharp
import Conjectures.GrinshpanTriangular

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

def embed : PowerSeries ℝ →+* PowerSeries ℂ :=
  PowerSeries.map (Complex.ofRealHom : ℝ →+* ℂ)

theorem embed_coeff (F : PowerSeries ℝ) (n : ℕ) :
    coeff n (embed F) = (coeff (R:=ℝ) n F : ℂ) := rfl

theorem embed_initial (F G : PowerSeries ℝ) (P : ℕ) :
    embed (initial F G P) = initial (embed F) (embed G) P := by
  rw [initial,initial,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_pow,embed_coeff]
  have h (x : ℝ) : embed (C x) = C (x:ℂ) := by
    ext n
    rw [embed_coeff,coeff_C,coeff_C]
    split <;> simp
  rw [h]

theorem koebe_response (hk : 0 < k) (hp : k ≤ P) (n : ℕ) :
    coeff n (initial koebe (inverse^k) P) = (if n = k then 1 else 0) +
      (-1:ℝ)^(P-k) * (if P < n then weight n P k else 0) := by
  rw [initial_remainder,map_add,coeff_X_pow]
  have hs : (-1:PowerSeries ℝ)^(P-k) = C ((-1:ℝ)^(P-k)) := by
    rw [map_pow,map_neg,map_one]
  rw [hs,coeff_C_mul,explicit hk hp]

theorem weight_pos (hk : 0 < k) (hp : k ≤ P) (hn : P < n) :
    0 < weight n P k := by
  have h := diff_pos (hp.trans_lt hn)
  have ha := factorial_pos (n+P)
  have hb := factorial_pos (P+k)
  have hc := factorial_pos (P-k)
  have hd := factorial_pos (n-P-1)
  unfold weight
  positivity

theorem prescribe (hk : 0 < k) (hp : k ≤ P) :
    ∃ q : PowerSeries ℂ,
      (∀ i ≤ P, coeff i (initial (embed koebe) q P) = if i = k then 1 else 0) ∧
      ∀ n, P < n → ‖coeff n (initial (embed koebe) q P)‖ = weight n P k := by
  refine ⟨embed (inverse^k),?_,?_⟩
  · intro i hi
    rw [← embed_initial,embed_coeff,koebe_response hk hp,ite_eq_right (not_lt_of_ge hi),
      mul_zero,add_zero]
    split <;> simp
  intro n hn
  rw [← embed_initial,embed_coeff,koebe_response hk hp,ite_eq_left hn,
    ite_eq_right (hp.trans_lt hn).ne',zero_add,Complex.norm_real,norm_mul,norm_pow,
    norm_neg,norm_one,one_pow,one_mul,Real.norm_eq_abs,abs_of_pos (weight_pos hk hp hn)]

end
end Grinshpan
