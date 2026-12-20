import Conjectures.PathPairReserveFit

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W : Type} {G H : SimpleGraph V} {x y a c : I → V}

namespace Reserve
open Filter Real
variable {u ε δ : ℝ} {n k h d Q m W : ℕ}

theorem target (pu : 0 < u) (su : u ≤ 1/3200) (he : 8*u ≤ ε)
    (eq : δ = u/100000) (ph : 72/δ ≤ h) :
    ∀ᶠ n : ℕ in atTop, ∃ k Q : ℕ, 0 < k ∧ 10*δ*n ≤ k ∧
      72*n ≤ h*(2*k) ∧ 100*(4*(k:ℝ)) ≤ u*n ∧
      (n:ℝ)^(1/2:ℝ) ≤ 3*k ∧ 3*(k:ℝ) ≤ n ∧
      D n ^ (1-5*((1:ℝ)/100)/4) ≤ Q ∧ (Q:ℝ) ≤ ((1:ℝ)/100)/8*D n ∧ u*D n ≤ Q ∧
      (↑(2*Q+14*((h+2)+cap h):ℕ):ℝ) ≤ ε*D n := by
  have pd : 0 < δ := by rw [eq]; positivity
  have up := (tendsto_rpow_atTop (show 0 < 5*((1:ℝ)/100)/4 by norm_num)).comp D_tendsto
  have np := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hu := D_tendsto.const_mul_atTop pu
  filter_upwards [hu.eventually (eventually_ge_atTop 1),
    hu.eventually (eventually_ge_atTop (14*(↑(h+2 : ℕ)+(cap h:ℝ)))),
    up.eventually (eventually_ge_atTop (1/u)), np.eventually (eventually_ge_atTop (1/δ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/δ)),
    eventually_gt_atTop 0] with n big budget qw nw z pn
  let k := ⌈10*δ*(n:ℝ)⌉₊
  let Q := ⌈u*D n⌉₊
  have pos : 0 < (n:ℝ) := by exact_mod_cast pn
  have b : 1 ≤ u*D n := big
  have p := pos_of_mul_pos_right (zero_lt_one.trans_le b) pu.le
  have lk : 10*δ*(n:ℝ) ≤ k := Nat.le_ceil _
  have uk : (k:ℝ) < 10*δ*(n:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have lq : u*D n ≤ Q := Nat.le_ceil _
  have uq : (Q:ℝ) ≤ u*D n+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have d1 : 1 ≤ δ*n := (div_le_iff₀' pd).mp z
  have sk : 100*(4*(k:ℝ)) ≤ u*n := by
    linarith only [uk,d1,congrArg (fun x : ℝ => x*n) eq]
  refine ⟨k,Q,by exact_mod_cast (show 0 < (k:ℝ) from lt_of_lt_of_le (by positivity) lk),lk,?_,sk,?_,?_,
    (threshold p pu qw).trans lq,?_,lq,degree pu he b budget uq⟩
  · have low : δ*n ≤ 2*(k:ℝ) := by linarith only [lk,d1]
    have wide : 72*(n:ℝ) ≤ h*(2*(k:ℝ)) := by
      linarith only [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg h),
        mul_le_mul_of_nonneg_right ((div_le_iff₀ pd).mp ph) pos.le]
    exact_mod_cast wide
  · have r := threshold (a:=1/2) pos pd nw
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at r
    linarith only [r,lk,d1]
  · linarith only [sk,mul_le_mul_of_nonneg_right su pos.le,pos]
  · linarith only [uq,b,mul_le_mul_of_nonneg_right su p.le]

end Reserve

end
end PathPair
