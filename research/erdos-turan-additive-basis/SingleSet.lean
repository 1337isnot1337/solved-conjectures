import AffineCopies
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt

/-!
# A fixed set with quantitative mixed representation growth

The target is Section 4 of the reflected-pattern note (#2556). We give
an explicit constant for natural logarithms, simultaneously for a range
of affine copies that grows with the cutoff.
-/

namespace ErdosTuranReflectedPatterns.Quantitative

theorem limit_mono : Monotone limit := by
  intro m n h
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)) h) _)

theorem choose_scale (N : ℕ) {X : ℝ} (lo : (limit N : ℝ) ≤ X) :
    ∃ h ≥ N, (limit h : ℝ) ≤ X ∧ X < (limit (h+1) : ℝ) := by
  obtain ⟨k,lk⟩ := exists_nat_gt X
  have ex : ∃ m : ℕ, X < (limit m : ℝ) := by
    refine ⟨k,lk.trans ?_⟩
    have step : k < limit k := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact_mod_cast step
  have step := Nat.find_spec ex
  have gt : N < Nat.find ex := by
    by_contra! e
    exact step.not_ge (le_trans (by exact_mod_cast limit_mono e) lo)
  refine ⟨Nat.find ex - 1,by omega,le_of_not_gt (Nat.find_min ex (by omega)),?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)]

theorem scale_bound {X : ℝ} {h : ℕ} (hh : 64 ≤ h)
    (hx : (limit h : ℝ) ≤ X) (hi : X < (limit (h+1) : ℝ)) :
    Real.sqrt (Real.log X) / 29 ≤ h := by
  have xp : 0 < X := lt_of_lt_of_le (by unfold limit; positivity) hx
  have lg := Real.log_le_log xp hi.le
  unfold limit at lg
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at lg
  push_cast at lg
  have small : Real.log 2 ≤ (7 : ℝ) / 10 := by linarith [Real.log_two_lt_d9]
  have big : (64 : ℝ) ≤ h := by exact_mod_cast hh
  rw [div_le_iff₀ (by norm_num),Real.sqrt_le_iff]
  refine ⟨by positivity,lg.trans ((mul_le_mul_of_nonneg_left small (by positivity)).trans ?_)⟩
  nlinarith [sq_nonneg ((h : ℝ)-64)]

/-- Beyond one cutoff (depending on A and the scale floor H), one integer h gives at least
sqrt(log X)/29 representations for every indicated affine copy.
The represented sum can depend on the multiplier and offset. -/
theorem simultaneous {A : Set ℕ} (basis : IsBasisOrderTwo A) (H : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℝ, (X₀ : ℝ) ≤ X →
      ∃ h : ℕ, H ≤ h ∧ Real.sqrt (Real.log X) / 29 ≤ h ∧
        ∀ q b, 0 < q → q < 2^h → b < 2^h →
          ∃ s : ℕ, (s : ℝ) < X ∧ h ≤ rep (copy q b) A s := by
  obtain ⟨N,go⟩ := affine_scale basis
  refine ⟨limit (max 64 (max H N)),fun X lo => ?_⟩
  obtain ⟨h,big,le,lt⟩ := choose_scale _ lo
  have hh : 64 ≤ h := by omega
  refine ⟨h,by omega,scale_bound hh le lt,fun q b pos sm os => ?_⟩
  obtain ⟨s,hs,cnt⟩ := go h (by omega) q b pos sm os
  exact ⟨s,lt_of_lt_of_le (by exact_mod_cast hs) le,cnt⟩

/-- Mixed counts are monotone in the first set. -/
theorem rep_mono {D E : Set ℕ} (sub : D ⊆ E) (A : Set ℕ) (s : ℕ) :
    rep D A s ≤ rep E A s := by
  refine Set.ncard_le_ncard ?_ (rep_set_finite E A s)
  exact fun _ h => ⟨sub h.1,h.2⟩

theorem containing_copy {A : Set ℕ} (basis : IsBasisOrderTwo A)
    {q b : ℕ} (pos : 0 < q) (sub : copy q b ⊆ A) :
    ∃ X₀ : ℕ, ∀ X : ℝ, (X₀ : ℝ) ≤ X →
      ∃ s : ℕ, (s : ℝ) < X ∧ Real.sqrt (Real.log X) / 29 ≤ rep A A s := by
  obtain ⟨X₀,go⟩ := simultaneous basis (max q b)
  refine ⟨X₀,fun X hx => ?_⟩
  obtain ⟨h,lo,rt,pick⟩ := go X hx
  have big : max q b < 2^h := lo.trans_lt Nat.lt_two_pow_self
  obtain ⟨s,hs,num⟩ := pick q b pos (by omega) (by omega)
  have le := num.trans (rep_mono sub A s)
  exact ⟨s,hs,rt.trans (by exact_mod_cast le)⟩

theorem pool_infinite : pool.Infinite := by
  intro fin
  let h := pool.ncard + 1
  have many : 2048^h < ((Set.univ : Set ℕ) ∩ Set.Ico 0 (0 + radix^h)).ncard := by
    have e : Set.Ico 0 (radix^h) = ↑(Finset.range (radix^h)) := by ext; simp
    rw [Set.univ_inter,zero_add,e,Set.ncard_coe_finset,Finset.card_range]
    exact Nat.pow_lt_pow_left (by decide : 2048 < radix) (Nat.succ_ne_zero _)
  obtain ⟨s,_,_,num⟩ := interval_transfer _ many
  have bound : rep pool Set.univ s ≤ pool.ncard := by
    refine Set.ncard_le_ncard_of_injOn Prod.fst (fun _ hx => hx.1) ?_ fin
    rintro ⟨x,y⟩ ⟨_,_,eq⟩ ⟨x',y'⟩ ⟨_,_,eq'⟩ e
    simp only at eq eq' e
    exact Prod.ext e (show y = y' by omega)
  exact Nat.not_succ_le_self _ (num.trans bound)

@[simp] theorem copy_one_zero : copy 1 0 = pool := by simp [copy]

/-- Section 4, in the same ordered convention as the original module.
The set is fixed before the basis and the cutoff are specified. -/
theorem quantitative_reflected_patterns :
    ∃ D : Set ℕ, D.Infinite ∧ (∀ s, rep D D s ≤ 4) ∧
      ∀ A : Set ℕ, IsBasisOrderTwo A →
        ∃ X₀ : ℕ, ∀ X : ℝ, (X₀ : ℝ) ≤ X →
          ∃ s : ℕ, (s : ℝ) < X ∧ Real.sqrt (Real.log X) / 29 ≤ rep D A s ∧
            (D ⊆ A → Real.sqrt (Real.log X) / 29 ≤ rep A A s) := by
  refine ⟨pool,pool_infinite,self_cap,fun A basis => ?_⟩
  obtain ⟨X₀,go⟩ := simultaneous basis 1
  refine ⟨X₀,fun X hx => ?_⟩
  obtain ⟨h,pos,rt,pick⟩ := go X hx
  have big : 1 < 2^h := pos.trans_lt Nat.lt_two_pow_self
  obtain ⟨s,hs,num⟩ := pick 1 0 (by decide) big (by omega)
  rw [copy_one_zero] at num
  refine ⟨s,hs,rt.trans (by exact_mod_cast num),fun sub => ?_⟩
  exact rt.trans (by exact_mod_cast num.trans (rep_mono sub A s))

end ErdosTuranReflectedPatterns.Quantitative
