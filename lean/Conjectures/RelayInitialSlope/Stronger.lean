import Conjectures.RelayInitialSlope.UnitSlope

/-!
# A relay which sees some active mixture better

If an active mixture has larger divergence at the relay than at the destination, a block test which
separates the two means gives unit slope. No degradation is assumed.
-/

set_option linter.unusedSectionVars false

open Finset Filter Topology
open scoped Classical

namespace RelayInitialSlope

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {W : X → Y → ℝ} {V : X → Z → ℝ}
  {Ps P : X → ℝ}

section gap
variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {f g : Ω → ℝ} {F G d : ℝ} {n : ℕ}

lemma sum_center (f : Ω → ℝ) (F : ℝ) (ω : Fin n → Ω) :
    ∑ i, (f (ω i) - F) = ∑ i, f (ω i) - n * F := by
  rw [sum_sub_distrib]; simp

/-- The mean overshoot above a level larger than the mean. -/
lemma gap_overshoot (hp : IsLaw p) (mf : ∑ ω, p ω * f ω = F) (n0 : 0 < n) (d0 : 0 < d) :
    ∑ ω : Fin n → Ω, piLaw (fun _ => p) ω * max (∑ i, f (ω i) - n * (F + 2 * d)) 0 ≤
      (∑ ω, p ω * (f ω - F) ^ 2) / (8 * d) := by
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have hl := piLaw_isLaw fun _ : Fin n => hp
  have c0 : ∑ ω, p ω * (f ω - F) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp.sum_one, mf]; ring
  have h4 : ∀ ω : Fin n → Ω, piLaw (fun _ => p) ω * max (∑ i, f (ω i) - n * (F + 2 * d)) 0 ≤
      piLaw (fun _ => p) ω * (∑ i, (f (ω i) - F)) ^ 2 * (1 / (8 * (n * d))) := fun ω => by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (by positivity)) (hl.nonneg ω)
    rw [sum_center, mul_one_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (∑ i, f (ω i) - n * F - 4 * (n * d))]
  refine (sum_le_sum fun ω _ => h4 ω).trans_eq ?_
  rw [← sum_mul, sum_sq hp c0 n]; field_simp

/-- Two sums are both close to their means. -/
lemma gap_joint (hp : IsLaw p) (mf : ∑ ω, p ω * f ω = F) (mg : ∑ ω, p ω * g ω = G) (n0 : 0 < n)
    (d0 : 0 < d)
    (hn : 4 * (∑ ω, p ω * (f ω - F) ^ 2 + ∑ ω, p ω * (g ω - G) ^ 2) ≤ n * d ^ 2) :
    1 / 2 ≤ ∑ ω : Fin n → Ω, if ∑ i, f (ω i) ≤ n * (F + d) ∧ n * (G - d) ≤ ∑ i, g (ω i) then
      piLaw (fun _ => p) ω else 0 := by
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have hl := piLaw_isLaw fun _ : Fin n => hp
  have c1 := chebyshev hp f n (c := n * d) (by positivity)
  have c2 := chebyshev hp g n (c := n * d) (by positivity)
  rw [mf] at c1; rw [mg] at c2
  have c3 : n * (∑ ω, p ω * (f ω - F) ^ 2) / (n * d) ^ 2 +
      n * (∑ ω, p ω * (g ω - G) ^ 2) / (n * d) ^ 2 ≤ 1 / 2 := by
    rw [← add_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hn n0'.le
    have h1 : 0 ≤ ((n : ℝ) * d) ^ 2 := by positivity
    linarith
  have c4 : 1 - (∑ ω : Fin n → Ω, if n * d ≤ |∑ i, (f (ω i) - F)| then piLaw (fun _ => p) ω else 0) -
      (∑ ω : Fin n → Ω, if n * d ≤ |∑ i, (g (ω i) - G)| then piLaw (fun _ => p) ω else 0) ≤
      ∑ ω : Fin n → Ω, if ∑ i, f (ω i) ≤ n * (F + d) ∧ n * (G - d) ≤ ∑ i, g (ω i) then
        piLaw (fun _ => p) ω else 0 := by
    rw [← hl.sum_one, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun ω _ => ?_
    have q0 := hl.nonneg ω
    by_cases b1 : n * d ≤ |∑ i, (f (ω i) - F)|
    · rw [ite_eq_left b1]; split_ifs <;> linarith
    by_cases b2 : n * d ≤ |∑ i, (g (ω i) - G)|
    · rw [ite_eq_left b2]; split_ifs <;> linarith
    have b3 : ∑ i, f (ω i) ≤ n * (F + d) ∧ n * (G - d) ≤ ∑ i, g (ω i) := by
      rw [not_le, sum_center, abs_lt] at b1 b2
      constructor <;> linarith [b1.2, b2.1]
    rw [ite_eq_right b1, ite_eq_right b2, ite_eq_left b3]; linarith
  linarith

end gap

/-- **Unit slope for a relay with larger divergence.** The input law `P` lives on rows of zero gap,
charges every input used at capacity, and its relay output charges no letter of probability zero at
capacity. -/
theorem unit_slope_of_lt [Nonempty X] (hW : IsChannel W) (hV : IsChannel V)
    (hPs : CapacityAchieving W Ps) (hP : IsLaw P) (h1 : ∀ x, Ps x ≠ 0 → P x ≠ 0)
    (h2V : ∀ z, 0 < out P V z → 0 < out Ps V z) (ha : ∀ x, P x ≠ 0 → gapAt W Ps x = 0)
    (hlt : dv (out P W) (out Ps W) < dv (out P V) (out Ps V)) :
    HasDerivWithinAt (capacity W V) 1 (Set.Ici 0) 0 := by
  have hp := hPs.1
  have h2W : ∀ y, 0 < out P W y → 0 < out Ps W y := fun y h => out_pos_of_out hW hPs h
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lt := triLaw_isLaw hP hW hV
  set F := dv (out P W) (out Ps W) with hF
  set G := dv (out P V) (out Ps V) with hG
  have F0 : 0 ≤ F := dv_nonneg (out_isLaw hP hW) (out_isLaw hp hW) h2W
  obtain ⟨d, d0, hd⟩ : ∃ d : ℝ, 0 < d ∧ G = F + 4 * d := ⟨(G - F) / 4, by linarith, by ring⟩
  let f : X × Y × Z → ℝ := fun ω => llr W P Ps ω.2.1
  let g : X × Y × Z → ℝ := fun ω => llr V P Ps ω.2.2
  have mf : ∑ ω, triLaw P W V ω * f ω = F := tri_mean_fst hV P W (llr W P Ps)
  have mg : ∑ ω, triLaw P W V ω * g ω = G := tri_mean_snd hW P V (llr V P Ps)
  set vf := ∑ ω, triLaw P W V ω * (f ω - F) ^ 2 with hvf
  set vg := ∑ ω, triLaw P W V ω * (g ω - G) ^ 2 with hvg
  have vf0 : 0 ≤ vf := sum_nonneg fun ω _ => mul_nonneg (lt.nonneg ω) (sq_nonneg _)
  have vg0 : 0 ≤ vg := sum_nonneg fun ω _ => mul_nonneg (lt.nonneg ω) (sq_nonneg _)
  refine unit_slope_of_tests hW hPs hV fun δ hδ => ?_
  have nat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have E1 := nat.eventually_ge_atTop (4 * (vf + vg) / d ^ 2)
  have E2 := eventually_quadratic_le (b := 1) one_pos 2 0 (F + 3 * d)
  have E3 := nat.eventually_ge_atTop (1 / (d * Real.log 2) ^ 2)
  have E4 := nat.eventually_ge_atTop ((3 + vf / (8 * d) + 2 * δ) / (δ * (d / 2)))
  have E5 := nat.eventually_ge_atTop (1 / d)
  obtain ⟨n, E1, E2, E3, E4, E5, n0⟩ :=
    (E1.and (E2.and (E3.and (E4.and (E5.and (eventually_gt_atTop 0)))))).exists
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  rw [div_le_iff₀ (by positivity)] at E1 E3 E4 E5
  set t := n * (F + 2 * d) with ht
  set t' := n * (F + 3 * d) with ht'
  have t1 : 1 ≤ t := by rw [ht]; nlinarith [mul_nonneg n0'.le F0]
  have t1' : 1 ≤ t' := by rw [ht']; nlinarith [mul_nonneg n0'.le F0]
  have b0 : (0 : ℝ) < 2 ^ (-t) := by positivity
  have bhalf : (2 : ℝ) ^ (-t) ≤ 1 / 2 := by
    have : (2 : ℝ) ^ (-t) ≤ 2 ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rwa [Real.rpow_neg_one, ← one_div] at this
  have hsmall : (2 : ℝ) ^ (-t') * (t' + 2) ≤ 2 ^ (-t) := by
    have e1 : (2 : ℝ) ^ (-t') = 2 ^ (-t) * (2 ^ (n * d))⁻¹ := by
      rw [show -t' = -t + -(n * d) by rw [ht, ht']; ring, Real.rpow_add (by norm_num),
        Real.rpow_neg (by norm_num) (n * d)]
    have e2 : t' + 2 ≤ 2 ^ (n * d) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      refine le_trans (le_of_eq (by rw [ht']; ring)) (E2.trans (Real.exp_le_exp.2 ?_))
      have s0 := Real.sqrt_nonneg (n : ℝ)
      have s1 := Real.sq_sqrt n0'.le
      have s2 : 1 ≤ √(n : ℝ) * (d * Real.log 2) := by
        rw [← abs_of_nonneg (show 0 ≤ √(n : ℝ) * (d * Real.log 2) by positivity), ← one_le_sq_iff_one_le_abs,
          mul_pow, s1]
        exact E3
      have s3 := mul_le_mul_of_nonneg_left s2 s0
      nlinarith
    rw [e1, mul_assoc]
    refine mul_le_of_le_one_right b0.le ?_
    rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact e2
  obtain ⟨R, hR, J, hloss, hnoise, hcost⟩ :=
    block_test hW hV hPs hP h1 h2W h2V ha (n := n) (t := t) (t' := t') (κ := n * d) (by linarith) t1'
  refine ⟨n, n0, R, hR, J, ?_⟩
  have L1 : ∑ ω, piLaw (fun _ : Fin n => triLaw P W V) ω * max (∑ i, llr W P Ps (ω i).2.1 - t) 0 ≤
      vf / (8 * d) := by
    have h3 := gap_overshoot lt (f := f) mf n0 d0
    rwa [← hvf] at h3
  have L2 : 1 / 2 ≤ ∑ ω, if ∑ i, llr W P Ps (ω i).2.1 ≤ t - n * d ∧ t' ≤ ∑ i, llr V P Ps (ω i).2.2
      then piLaw (fun _ : Fin n => triLaw P W V) ω else 0 := by
    have h3 := gap_joint lt (f := f) (g := g) mf mg n0 d0 E1
    have i1 : n * (F + d) = t - n * d := by rw [ht]; ring
    have i2 : n * (G - d) = t' := by rw [ht', hd]; ring
    rwa [i1, i2] at h3
  have L3 : -1 ≤ Real.logb 2 (1 - 2 ^ (-t)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_neg_one]
    linarith
  have L4 : (2 : ℝ) ^ (-t') / Real.log 2 ≤ 2 ^ (-t) := by
    refine le_trans ?_ hsmall
    rw [div_le_iff₀ l2, mul_assoc]
    refine le_mul_of_one_le_right (by positivity) ?_
    have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    nlinarith
  have C1 : 2 ^ (-t) * (n * d / 2 - 2) ≤ reportCost R (blk W) (blk V) J := by
    have h3 := mul_le_mul_of_nonneg_left L2 (by positivity : 0 ≤ 2 ^ (-t) * (n * d))
    have h4 := mul_le_mul_of_nonneg_left L3 b0.le
    linarith
  have C2 : n * mutInfo Ps W - mutInfo R (blk W) + reportNoise R (blk W) (blk V) J ≤
      2 ^ (-t) * (3 + vf / (8 * d)) := by
    have h3 := mul_le_mul_of_nonneg_left L1 b0.le
    linarith
  have C5 : 3 + vf / (8 * d) ≤ δ * (n * d / 2 - 2) := by linarith
  have C6 : 0 < n * d / 2 - 2 := by
    have : 0 < 3 + vf / (8 * d) := by positivity
    exact pos_of_mul_pos_right (this.trans_le C5) hδ.le
  refine ⟨(mul_pos b0 C6).trans_le C1, C2.trans ?_⟩
  have h5 := mul_le_mul_of_nonneg_left C5 b0.le
  have h6 := mul_le_mul_of_nonneg_left C1 hδ.le
  linarith

end RelayInitialSlope
