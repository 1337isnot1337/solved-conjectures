import Conjectures.MooreNormBasic

/-! With q equal to the tenth root of the degree, a deficit below
a² q⁸ makes the spectral bound strictly smaller than c n q⁵. -/

namespace MooreGap.Norm
open Finset Real
noncomputable section

theorem contradiction {V : Type} [Fintype V] [Nonempty V]
    {a c f q t b y : ℝ} (ha : 0 < a) (la : a ≤ 1) (hc : 10*a < c)
    (hq : 1 ≤ q) (large : 1 ≤ a*q^5) (lt : q^2 ≤ t) (ut : t ≤ 2*q^2)
    (nf : 0 ≤ f) (small : f ≤ a^2*q^8)
    (L R : V → Finset V)
    (left : ∀ i, ((L i).card:ℝ) ≤ 2*f/t^2)
    (right : ∀ i, ((R i).card:ℝ) ≤ 2*f/t)
    (hb : b ≤ (6*t+1)*Fintype.card V*f + 4*Fintype.card V*f^2/t^3)
    (lower : c*Fintype.card V*q^5 ≤ y)
    (upper : y ≤ (Fintype.card V:ℝ) + 2*(∑ i, √((L i).card*((R i).card:ℝ))) +
      √((Fintype.card V:ℝ)*b)) : False := by
  let n := (Fintype.card V:ℝ)
  have pn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have p := zero_lt_one.trans_le hq
  have rect : ∑ i, √((L i).card*((R i).card:ℝ)) ≤ n * (2*a*q^5) := calc
    _ ≤ ∑ _i : V, 2*a*q^5 :=
      sum_le_sum fun i _ => rectangle ha la hq lt small
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (left i) (right i)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ]
  have rem := residual ha la hq lt ut nf small pn.le hb
  have strict := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hc pn) (pow_pos p 5)
  unfold n at strict rect rem pn
  linarith only [strict,rect,rem,lower,upper,mul_le_mul_of_nonneg_left large pn.le]

end
end MooreGap.Norm
