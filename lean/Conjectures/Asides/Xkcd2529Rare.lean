import Conjectures.Asides.Xkcd2529Stage
import Conjectures.Asides.Xkcd2529Risk

/-! # Exponential estimates at the connective constant -/

namespace MarbleWalk
open Finset Filter
open scoped Classical
noncomputable section

def Rare (P : ℕ → Path → Prop) :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, weight n (P n) ≤ Real.exp (-c*n)

variable {P Q R : ℕ → Path → Prop}

theorem Rare.of_bound {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, weight n (P n) ≤ Real.exp (C - c*n)) : Rare P := by
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [h, (tendsto_natCast_atTop_atTop.const_mul_atTop
    (half_pos hc)).eventually (eventually_ge_atTop C)] with n hn he
  exact hn.trans (Real.exp_le_exp.mpr (by linarith))

theorem Rare.mono (h : Rare P)
    (e : ∀ᶠ n : ℕ in atTop, ∀ w, SAW n w → Q n w → P n w) : Rare Q := by
  obtain ⟨c,hc,H⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [e,H] with n hn he using (weight_mono hn).trans he

theorem Rare.union (h : Rare P) (g : Rare Q) : Rare (fun n w => P n w ∨ Q n w) := by
  obtain ⟨c,hc,H⟩ := h
  obtain ⟨d,hd,G⟩ := g
  apply Rare.of_bound (C := Real.log 2) (lt_min hc hd)
  filter_upwards [H,G] with n hn gn
  rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2),two_mul]
  have e := chance_union n (P n) (Q n)
  rw [weight_eq] at hn gn ⊢
  refine (mul_le_mul_of_nonneg_left e (weight_nonneg _ _)).trans ?_
  rw [mul_add]
  apply add_le_add
  · exact hn.trans (Real.exp_le_exp.mpr (by rw [← neg_mul]; gcongr; exact min_le_left _ _))
  · exact gn.trans (Real.exp_le_exp.mpr (by rw [← neg_mul]; gcongr; exact min_le_right _ _))

theorem Rare.once (h : Rare P) :
    ∃ m : ℕ, 0 < m ∧ weight m (P m) ≤ Real.exp (-4) := by
  obtain ⟨c,hc,H⟩ := h
  obtain ⟨n,hn,h₁,h₂⟩ := (H.and ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually
      (eventually_ge_atTop 4)))).exists
  exact ⟨n,h₁,hn.trans (Real.exp_le_exp.mpr (by linarith))⟩

theorem log_two_le : Real.log 2 ≤ Real.log μ := by
  apply ge_of_tendsto log_growth
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n), mul_comm]
  exact logCount_lower n

theorem log_bound {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, ∀ n : ℕ, logCount n ≤ n*(Real.log μ + δ) + C := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    ((log_growth.eventually (gt_mem_nhds (lt_add_of_pos_right (Real.log μ) hd))).and
      (eventually_gt_atTop (0:ℕ)))
  obtain ⟨i,_,hi⟩ := (range (m+1)).exists_max_image logCount ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨logCount i,fun n => ?_⟩
  have hi' : 0 ≤ logCount i := (mul_nonneg (Nat.cast_nonneg i) log_mu_pos.le).trans (count_floor i)
  by_cases h : m ≤ n
  · obtain ⟨h₁,h₂⟩ := hm n h
    have := (div_lt_iff₀ (by exact_mod_cast h₂ : (0:ℝ) < n)).mp h₁
    linarith
  · exact (hi n (mem_range.mpr (by omega))).trans (le_add_of_nonneg_left
      (mul_nonneg (Nat.cast_nonneg n) (add_pos log_mu_pos hd).le))

theorem Patterns.upto_bound {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, ∀ n : ℕ, ((upto n).card:ℝ) ≤ Real.exp (n*(Real.log μ + δ)+C) := by
  obtain ⟨C,hC⟩ := log_bound hd
  let a := Real.log μ + δ
  have two : 2 ≤ Real.exp a := by
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
    exact Real.exp_le_exp.mpr (log_two_le.trans (le_add_of_nonneg_right hd.le))
  have h (n : ℕ) : ((space n).card:ℝ) ≤ Real.exp (n*a + C) :=
    (Real.exp_log (count_pos n)).symm.le.trans (Real.exp_le_exp.mpr (hC n))
  refine ⟨C + Real.log 2,fun n => ?_⟩
  rw [← add_assoc,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2),mul_two]
  change _ ≤ Real.exp (n*a+C) + Real.exp (n*a+C)
  induction n with
  | zero =>
    have e : upto 0 = space 0 := by ext; simp [mem_upto,mem_space]
    rw [e]
    exact (h 0).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  | succ n ih =>
    have e : upto (n+1) = upto n ∪ space (n+1) := by
      ext w
      rw [mem_union,mem_upto,mem_upto,mem_space]
      constructor
      · rintro ⟨i,hi,h⟩
        rcases Nat.lt_or_eq_of_le hi with hi|rfl
        · exact Or.inl ⟨i,by omega,h⟩
        · exact Or.inr h
      · rintro (⟨i,hi,h⟩|h)
        · exact ⟨i,by omega,h⟩
        · exact ⟨_,le_rfl,h⟩
    rw [e]
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    apply add_le_add _ (h (n+1))
    apply ih.trans
    rw [Nat.cast_succ,add_mul,one_mul,add_right_comm,Real.exp_add _ a,← mul_two]
    exact mul_le_mul_of_nonneg_left two (Real.exp_pos _).le

end
end MarbleWalk
