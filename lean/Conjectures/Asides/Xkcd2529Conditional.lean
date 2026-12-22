import Conjectures.Asides.Xkcd2529Sizes

/-! # A quantitative variant conditional on two additional walk estimates

These hypotheses are separate from the unconditional mean and tail
theorems. They are the count and diameter bounds of ZeHua Lu,
arXiv:2612.12470v2, with diameter in maximum norm and exponent 1/2.
-/

namespace MarbleWalk.Quantitative
open Filter Topology
noncomputable section

variable {C c a : ℝ}

theorem long_triples (ha : 0 < a) (he : c = 32*a)
    (hc : 0 < C) (h1 : CountInput C) (h2 : SpreadInput c) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop, Trips n (width n) (b / (stretch a n)^5) := by
  obtain ⟨α,hα,hf⟩ := fits_pattern
  refine ⟨1003 / α^2 + 3,by positivity,?_⟩
  filter_upwards [excess_input hc h1,hf,fits_diameter ha he h2,scale_ok a,enough a C]
    with n ex hp hd hs hz
  intro i j q hi hj hq
  let D := stretch (5*a) n
  have hD : 0 < D := stretch_pos _ _
  have ht : 1003 ≤ D*α^2*(1003/α^2/D) := by field_simp;exact le_rfl
  apply (spaced hs ex hα ht hp hd hi hj hq).trans
  have h : Real.exp (3*stretch C n + -Real.sqrt (4*inner n)) ≤ 1/D := by
    rw [one_div,show D = Real.exp (5*a*scale n) from rfl,← Real.exp_neg,Real.exp_le_exp]
    linarith
  rw [stretch_pow,Nat.cast_ofNat,add_div]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring))

theorem large_mean (ha : 0 < a) (he : c = 32*a) (h2 : SpreadInput c) :
    ∀ᶠ n : ℕ in atTop, ∀ N k : ℕ, 0 < N → 0 < k → N*k = n →
      stretch a n / (4*N) ≤ mean N k := by
  filter_upwards [h2,width_le a,sqrt_top.eventually (eventually_ge_atTop 1)]
    with n hn hw hs
  intro N k hN hk e
  subst n
  apply lower_bound hN hk (stretch_pos _ _) hw.2
  have ht : stretch a (N*k) ≤ stretch c (N*k) := by
    rw [stretch,stretch,Real.exp_le_exp,he]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have h : Real.exp (-Real.sqrt (↑(N*k:ℕ):ℝ)) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Real.add_one_le_exp (Real.sqrt (↑(N*k:ℕ):ℝ))]
  apply le_trans _ (hn.trans h)
  apply chance_mono
  exact fun _ _ ht' => lt_of_le_of_lt
    (div_le_div_of_nonneg_left (by positivity) (stretch_pos _ _) ht) ht'

/-- With the two additional estimates, the lower and upper bounds use
the same positive exponent. Both are uniform in the factorization. -/
theorem conditional (hc : 0 < C) (hd : 0 < c) (h1 : CountInput C) (h2 : SpreadInput c) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ n : ℕ in atTop, ∀ N k : ℕ, 0 < N → 2 ≤ k → N*k = n →
      stretch a n / (4*N) ≤ mean N k ∧ mean N k ≤ 2 + b*k/stretch a n := by
  let a := c/32
  have ha : 0 < a := by unfold a;positivity
  have he : c = 32*a := by unfold a;ring
  obtain ⟨b,hb,hu⟩ := long_triples ha he hc h1 h2
  refine ⟨a,4+2*b,ha,by positivity,?_⟩
  filter_upwards [large_mean ha he h2,hu,width_le a,
    (stretch_top ha).eventually (eventually_ge_atTop 2)] with n hl ht hw hx
  intro N k hN hk e
  have hk' : 0 < k := by omega
  subst n
  exact ⟨hl N k hN hk' rfl,sparse_bound hN hk' hx hb hw.1 ht⟩

/-- The number of marks can grow. The smallness assumption is
log(k) = o(√(log(Nk))) along any sequence whose total length diverges. -/
theorem few_marks (hc : 0 < C) (hd : 0 < c) (h1 : CountInput C) (h2 : SpreadInput c)
    {N k : ℕ → ℕ} (hw : ∀ᶠ i in atTop, 0 < N i ∧ 2 ≤ k i)
    (ht : Tendsto (fun i => N i*k i) atTop atTop)
    (hs : Tendsto (fun i => Real.log (k i) / scale (N i*k i)) atTop (𝓝 0)) :
    Tendsto (fun i => mean (N i) (k i)) atTop (𝓝 2) := by
  obtain ⟨a,b,ha,hb,h⟩ := conditional hc hd h1 h2
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [hw] with i hi using hx.trans_le (two_le_mean hi.1 hi.2)
  intro y hy
  have e : Tendsto (fun n => b / stretch (a/2) n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (stretch_top (half_pos ha))
  filter_upwards [hw,ht.eventually h,hs.eventually_lt_const (half_pos ha),
    ht.eventually (e.eventually_lt_const (sub_pos.mpr hy)),
    (scale_top.comp ht).eventually (eventually_gt_atTop 0)] with i hi he hl he' hp
  change 0 < scale (N i*k i) at hp
  apply (he (N i) (k i) hi.1 hi.2 rfl).2.trans_lt
  rw [add_comm,← lt_sub_iff_add_lt]
  apply lt_of_le_of_lt _ he'
  rw [div_le_div_iff₀ (stretch_pos _ _) (stretch_pos _ _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb.le
  have hk : 0 < k i := by omega
  have hp' : 0 < (k i:ℝ) := by positivity
  rw [← Real.log_le_log_iff (by exact mul_pos hp' (stretch_pos _ _)) (stretch_pos _ _),
    Real.log_mul hp'.ne' (stretch_pos _ _).ne',stretch,stretch,Real.log_exp,Real.log_exp]
  rw [div_lt_iff₀ hp] at hl
  linarith

end
end MarbleWalk.Quantitative
