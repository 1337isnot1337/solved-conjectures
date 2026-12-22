import Conjectures.Asides.Xkcd2529Discount

/-! # Exponential rarity of a positive density of renewal times -/

namespace MarbleWalk.Bridges
open Finset Filter
open scoped Classical
noncomputable section

theorem weight_mass (n : ℕ) (P : Path → Prop) :
    weight n P = mass ((space n).filter P) := by
  rw [weight,volume_eq,mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun w hw => by rw [W,len_eq (mem_space.mp (mem_filter.mp hw).1)]

theorem absorb {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, ∀ n : ℕ, (n:ℝ)+1 ≤ Real.exp (C+t*n) := by
  refine ⟨Real.log (1+1/t),fun n => ?_⟩
  rw [Real.exp_add,Real.exp_log (by positivity)]
  have h : (0:ℝ) < 1/t := by positivity
  have e : (1/t)*(t*n) = n := by rw [← mul_assoc,one_div,inv_mul_cancel₀ ht.ne',one_mul]
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*n))
    (by positivity : (0:ℝ) ≤ 1+1/t),mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) n)]

def biased (u t : ℝ) (w : Path) :=
  W w * Real.exp (t*u*(renew w).card - t*len w)

theorem biased_pos (u t : ℝ) (w : Path) : 0 < biased u t w :=
  mul_pos (W_pos w) (Real.exp_pos _)

theorem bias_bound {u t : ℝ}
    (h : ∀ n : ℕ, ∑ a ∈ atoms n, W a * Real.exp (t*u - t*len a) ≤ 1) (n : ℕ) :
    ∑ w ∈ pool n, biased u t w ≤ (n:ℝ)+1 := by
  have h₀ : biased u t [origin] = 1 := by simp [biased,W_nil,renew,len]
  induction n with
  | zero => simp [pool_zero,h₀]
  | succ n ih =>
    apply (sum_split false (n+1) _ (fun w => (biased_pos u t w).le)).trans
    rw [h₀,Nat.add_sub_cancel,Nat.cast_succ,add_comm (1:ℝ)]
    apply add_le_add _ le_rfl
    have e := mul_le_mul (h (n+1)) ih
      (sum_nonneg fun w _ => (biased_pos _ _ w).le) zero_le_one
    rw [one_mul,sum_mul] at e
    apply le_trans _ e
    refine sum_le_sum fun a ha => ?_
    rw [Finset.mul_sum]
    refine sum_le_sum fun b hb => ?_
    have ha' := (mem_atoms.mp ha).1
    have hb' := (mem_pool.mp hb).1
    change biased u t (join a b) ≤ _
    rw [biased,biased,W_join ha'.1.1 hb'.1,renew_count ha'.1 hb',ha'.2.2,
      len_join ha'.1.1 hb'.1,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    rw [show t*u*(1+((renew b).card:ℝ))-t*(len a+len b) =
      (t*u-t*len a) + (t*u*(renew b).card-t*len b) by ring,Real.exp_add]
    exact le_of_eq (by ring)

def often (v : ℝ) (n : ℕ) (w : Path) := Bridge w ∧ v*n ≤ ((renew w).card:ℝ)

theorem renew_rare {v : ℝ} (hv : 0 < v) : Rare (often v) := by
  obtain ⟨t,ht,h⟩ := discount_exists (2/v)
  obtain ⟨C,hC⟩ := absorb (half_pos ht)
  apply Rare.of_bound (C := C) (half_pos ht)
  refine Eventually.of_forall fun n => ?_
  rw [weight_mass]
  let S := (space n).filter (often v n)
  have e : mass S * Real.exp (t*n) ≤ ∑ w ∈ pool n, biased (2/v) t w := by
    have sub : S ⊆ pool n := by
      intro w hw
      obtain ⟨hw,hw',_⟩ := mem_filter.mp hw
      exact mem_pool.mpr ⟨⟨valid (mem_space.mp hw),hw'⟩,(len_eq (mem_space.mp hw)).le⟩
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
      (f := biased (2/v) t) fun w _ _ => (biased_pos _ _ w).le)
    rw [mass,sum_mul]
    refine sum_le_sum fun w hw => ?_
    obtain ⟨hw,_,he⟩ := mem_filter.mp hw
    rw [biased,len_eq (mem_space.mp hw)]
    apply mul_le_mul_of_nonneg_left _ (W_pos w).le
    rw [Real.exp_le_exp]
    have g := mul_le_mul_of_nonneg_left he (show 0 ≤ t*(2/v) by positivity)
    rw [mul_assoc t,← mul_assoc (2/v),div_mul_cancel₀ _ hv.ne'] at g
    linarith
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t*n))
  rw [← Real.exp_add]
  exact (e.trans (bias_bound h n)).trans ((hC n).trans_eq (by congr 1; ring))

end
end MarbleWalk.Bridges
