import Conjectures.Asides.Xkcd2529Slow

/-! # Parameters for the switch and its three exceptional events -/

namespace MarbleWalk.Quantitative
open Filter Blocks Slots
noncomputable section

theorem stretch_pow (a : ℝ) (n j : ℕ) :
    (stretch a n)^j = stretch (j*a) n := by rw [stretch,stretch,← Real.exp_nat_mul,mul_assoc]

theorem eventually_small (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, stretch a n ≤ Real.sqrt (inner n) := by
  filter_upwards [slow (2*a)] with n h
  rw [Real.le_sqrt (stretch_pos _ _).le (Nat.cast_nonneg _),stretch_pow]
  simpa using h

private theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]

private theorem sqrt_small {t : ℝ} (h : 1 ≤ t) : Real.sqrt t ≤ t :=
  Real.sqrt_le_iff.mpr ⟨by linarith,le_self_pow₀ h (by decide)⟩

theorem enough (a C : ℝ) :
    ∀ᶠ n : ℕ in atTop, 3*stretch C n + 5*a*scale n ≤ Real.sqrt (4*inner n) := by
  filter_upwards [eventually_small (5*a),eventually_small (C+1),
    scale_top.eventually (eventually_ge_atTop 2)] with n hd he ht
  have hu : 3*stretch C n ≤ Real.sqrt (inner n) := by
    apply le_trans _ he
    rw [stretch,stretch,add_mul,one_mul,Real.exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (scale n)]) (Real.exp_pos _).le
  have hv : 5*a*scale n ≤ Real.sqrt (inner n) :=
    le_trans (by unfold stretch;linarith [Real.add_one_le_exp (5*a*scale n)]) hd
  rw [Real.sqrt_mul (by norm_num),sqrt_four]
  linarith

theorem scale_ok (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, Scale (width n) (inner n) (stretch (5*a) n) := by
  filter_upwards [eventually_small (5*a),inner_top.eventually (eventually_ge_atTop 20)] with n he hn
  have eq : margin (width n) = inner n ^ 3 := by simp [margin,width]
  have hi : (1:ℝ) ≤ inner n := by exact_mod_cast (show 1 ≤ inner n by omega)
  have h3 : 2*inner n ≤ inner n^3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  refine ⟨by rw [eq];omega,by omega,by rw [eq];exact h3,stretch_pos _ _,?_,?_⟩
  · exact he.trans (sqrt_small hi)
  rw [eq,Nat.cast_pow,mul_pow,pow_succ' _ 2]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (sq_le_sq₀ (stretch_pos _ _).le (Real.sqrt_nonneg _)).mpr he |>.trans_eq
    (Real.sq_sqrt (Nat.cast_nonneg _))

theorem gap_ok {c a : ℝ} (ha : 0 < a) (he : c = 32*a) :
    ∀ᶠ n : ℕ in atTop, 4*stretch (5*a) n ≤ stretch c (4*inner n) := by
  filter_upwards [inner_top.eventually (eventually_ge_atTop 1),eventually_gt_atTop (0:ℕ),
    (stretch_top (show 0 < 3*a by positivity)).eventually (eventually_ge_atTop 4)] with n hi hn hm
  apply (mul_le_mul_of_nonneg_right hm (stretch_pos _ _).le).trans
  unfold stretch
  rw [← Real.exp_add,Real.exp_le_exp,he]
  linarith [mul_le_mul_of_nonneg_left (log_inner hn hi) ha.le]

theorem fits_diameter {c a : ℝ} (ha : 0 < a) (he : c = 32*a) (hd : SpreadInput c) :
    ∀ᶠ n : ℕ in atTop, chance (4*inner n)
      (fun w => (inner n:ℝ) < stretch (5*a) n * diameter w) ≤
      Real.exp (-Real.sqrt (4*inner n)) := by
  have ht : Tendsto (fun n => 4*inner n) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega) inner_top
  filter_upwards [ht.eventually hd,gap_ok ha he] with n hn hg
  apply le_trans (chance_mono ?_) (hn.trans_eq (by push_cast;rfl))
  intro w _ hw
  rw [div_lt_iff₀ (stretch_pos _ _)]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) (diameter w))]

theorem fits_pattern :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ n : ℕ in atTop, ∀ f : Bool,
      chance (margin (width n))
        (fun w => scan w f 0 (margin (width n)) < α*margin (width n)) ≤
        Real.exp (-Real.sqrt (4*inner n)) := by
  obtain ⟨α,c,ha,hc,hp⟩ := pattern_frequency
  refine ⟨α,ha,?_⟩
  have ht : Tendsto (fun n => (inner n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp inner_top
  filter_upwards [((tendsto_atTop_mono (g := fun n => inner n ^ 3)
      (fun n => Nat.le_self_pow (by decide : 3 ≠ 0) (inner n)) inner_top).eventually hp),
    (ht.const_mul_atTop hc).eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop 1)] with n hn h2 hi
  rw [show margin (width n) = inner n ^ 3 by simp [margin,width]]
  intro f
  apply (hn f).trans
  rw [Real.exp_le_exp,Nat.cast_pow,Real.sqrt_mul (by norm_num),
    sqrt_four,neg_mul,neg_le_neg_iff]
  have h1 : Real.sqrt (inner n) ≤ (inner n:ℝ)^2 :=
    (sqrt_small hi).trans (le_self_pow₀ hi (by decide))
  rw [pow_succ',← mul_assoc]
  exact mul_le_mul h2 h1 (Real.sqrt_nonneg _) (by positivity)

end
end MarbleWalk.Quantitative
