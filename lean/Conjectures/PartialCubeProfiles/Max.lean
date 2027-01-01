import Conjectures.PartialCubeProfiles.Rad
import Mathlib.Analysis.PSeries

/-! # The walk stays within distance `n^(1/2+o(1))` -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d]

/-- **The displacement is almost surely `n^(1/2+o(1))`.** -/
theorem max_dist : ∀ᵐ ω ∂(W d), ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, ‖emb (pos ω m)‖ ≤ (n : ℝ) ^ (1 / 2 + ε) := by
  have hd := d_pos (d := d)
  have key : ∀ᵐ ω ∂(W d), ∀ q : ℚ, 0 < (q : ℝ) → ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, ‖emb (pos ω m)‖ ≤ (n : ℝ) ^ (1 / 2 + (q : ℝ)) := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun hq => ?_
    let A : ℕ → Set (Steps d) := fun n => {ω | ∃ m ≤ n, ((n : ℝ) ^ (1 / 2 + (q : ℝ))) ^ 2 ≤ sq (pos ω m)}
    have hs : Summable fun n : ℕ => 2 * (d : ℝ) * ((n : ℝ) ^ 2)⁻¹ := (Real.summable_nat_pow_inv.2 one_lt_two).mul_left _
    have hP : ∀ᶠ n : ℕ in atTop, Pr (A n) ≤ 2 * (d : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by
      have h1 := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 2 * q by positivity)).def (show (0 : ℝ) < 1 / (4 * d) by positivity))
      filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, eventually_ge_atTop 1] with n h2 h3
      have hn : (0 : ℝ) < n := by exact_mod_cast h3
      rw [Real.norm_of_nonneg (Real.log_natCast_nonneg n), Real.norm_of_nonneg (by positivity)] at h2
      refine (max_disp h3 (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hT : ((n : ℝ) ^ (1 / 2 + (q : ℝ))) ^ 2 = n * (n : ℝ) ^ (2 * (q : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, show (1 / 2 + (q : ℝ)) * ((2 : ℕ) : ℝ) = 1 + 2 * q by push_cast; ring, Real.rpow_add hn, Real.rpow_one]
      have h4 : ((n : ℝ) ^ (1 / 2 + (q : ℝ))) ^ 2 / (2 * d * n) = 2 * (1 / (4 * d) * (n : ℝ) ^ (2 * (q : ℝ))) := by rw [hT]; field_simp; norm_num
      rw [h4]
      calc _ ≤ Real.exp (-(2 * Real.log n)) := Real.exp_le_exp.2 (by linarith)
        _ = _ := by rw [Real.exp_neg, show 2 * Real.log n = Real.log (n ^ 2) by rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    have hfin : ∑' n : ℕ, W d (A n) ≠ ∞ := by
      obtain ⟨N, hN⟩ := eventually_atTop.1 hP
      have h1 : Summable fun n : ℕ => Pr (A n) :=
        Summable.of_norm_bounded_eventually_nat hs (eventually_atTop.2 ⟨N, fun n hn => by rw [Real.norm_of_nonneg (Pr_nonneg _)]; exact hN n hn⟩)
      have h2 : ∀ n : ℕ, W d (A n) = ENNReal.ofReal (Pr (A n)) := fun n => (ofReal_measureReal (measure_ne_top _ _)).symm
      simp only [h2]; exact h1.tsum_ofReal_ne_top
    refine (ae_eventually_notMem hfin).mono fun ω h => h.mono fun n hn m hm => ?_
    by_contra hcon
    refine hn ⟨m, hm, ?_⟩
    have h5 : ‖emb (pos ω m)‖ ^ 2 = sq (pos ω m) := by rw [EuclideanSpace.norm_sq_eq]; simp [sq, emb]
    rw [← h5]; exact pow_le_pow_left₀ (by positivity) (not_le.1 hcon).le 2
  filter_upwards [key] with ω hω ε hε
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hε
  filter_upwards [hω q h1, eventually_ge_atTop 1] with n h3 h4 m hm
  exact (h3 m hm).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h4) (by linarith))

/-- **Centres of cubes with a visited point are not further away.** -/
theorem escape_upper (hd : 3 ≤ d) : ∀ᵐ ω ∂(W d), ∀ p : ℝ, 0 < p → ∀ b : ℝ≥0∞, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ l z i j, Qual ω p b n l z i j → ‖emb z‖ ≤ (n : ℝ) ^ (1 / 2 + ε) := by
  filter_upwards [max_dist (d := d), upper_all hd] with ω h1 hu p hp b ε hε
  obtain ⟨K, hK, hbd⟩ := wit_bdd hd hu hp b
  have h2 : ∀ᶠ n : ℕ in atTop, rad d n ≤ (n : ℝ) ^ (1 / 2 + ε / 2) := by
    have h3 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).def (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h3, eventually_ge_atTop 1, log_nat_tendsto.eventually_ge_atTop 1] with n h4 h5 h6
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast h5
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity), one_mul] at h4
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    calc rad d n ≤ Real.log n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h6 ((div_le_one (by linarith)).2 (by linarith))
      _ = Real.log n := Real.rpow_one _
      _ ≤ _ := h4.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
  have h7 : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 2)) atTop atTop := (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1 (ε / 2) (by positivity), hbd, h2, h7.eventually_ge_atTop (1 + d * K), eventually_ge_atTop 1] with n a1 a2 a3 a4 a5 l z i j hq
  have hn : (0 : ℝ) < n := by exact_mod_cast a5
  have hpos : 0 < ((cube z l ∩ sites ω i j).card : ℝ) := lt_of_lt_of_le (by rw [cube_card]; positivity) hq.cov
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.cast_pos.1 hpos)
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.1 hx
  simp only [sites, Finset.mem_image] at hx2
  obtain ⟨k, hk, rfl⟩ := hx2
  have h8 := a1 k ((Finset.mem_Icc.1 hk).2.trans hq.le_n)
  have h9 : ‖emb (pos ω k) - emb z‖ ≤ d * l := by
    refine norm_le_of_coord (by positivity) fun i => ?_
    have := mem_cube.1 hx1 i
    have h10 : |((pos ω k i - z i : ℤ) : ℝ)| ≤ l := by exact_mod_cast this
    simpa [emb] using h10
  have h10 := norm_sub_norm_le (emb z) (emb (pos ω k))
  rw [norm_sub_rev] at h10
  have h11 : (d : ℝ) * l ≤ d * K * (n : ℝ) ^ (1 / 2 + ε / 2) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((a2 l z i j hq).trans (mul_le_mul_of_nonneg_left a3 hK.le)) (by positivity)
  calc ‖emb z‖ ≤ (1 + d * K) * (n : ℝ) ^ (1 / 2 + ε / 2) := by linarith
    _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (1 / 2 + ε / 2) := mul_le_mul_of_nonneg_right a4 (by positivity)
    _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring

/-- **Theorem 2.** Almost surely, simultaneously for all `0 < p < 1` and `0 < b ≤ ∞`, the largest radius satisfies `D_n / R_n → ρ(p,b)`
and its volume has the corresponding limit. All centres of cubes of the largest radius have norm `n^(1/2+o(1))`. The same holds for the centres
in every sequence of witnesses with `l / R_n → ρ(p,b)`, and its statistics converge to those of the unique profile `H_(p,b)`. -/
theorem largest_cubes (hd : 3 ≤ d) : ∀ᵐ ω ∂(W d), ∀ p : ℝ, 0 < p → p < 1 → ∀ b : ℝ≥0∞, 0 < b →
    Tendsto (fun n => (Dn ω p b n : ℝ) / rad d n) atTop (𝓝 (rho d p b)) ∧
    Tendsto (fun n => (2 * (Dn ω p b n : ℝ) + 1) ^ d / rad d n ^ d) atTop (𝓝 (2 ^ d * rho d p b ^ d)) ∧
    (∀ᶠ n in atTop, ∃ z i j, Qual ω p b n (Dn ω p b n) z i j) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ z i j, Qual ω p b n (Dn ω p b n) z i j → (n : ℝ) ^ (1 / 2 - ε) ≤ ‖emb z‖ ∧ ‖emb z‖ ≤ (n : ℝ) ^ (1 / 2 + ε)) ∧
    ∀ {ι : Type} {L : Filter ι} {n l i j : ι → ℕ} {z : ι → Site d}, Tendsto n L atTop → (∀ᶠ a in L, Qual ω p b (n a) (l a) (z a) (i a) (j a)) →
      Tendsto (fun a => l a / rad d (n a)) L (𝓝 (rho d p b)) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ a in L, (n a : ℝ) ^ (1 / 2 - ε) ≤ ‖emb (z a)‖ ∧ ‖emb (z a)‖ ≤ (n a : ℝ) ^ (1 / 2 + ε)) ∧
        Tendsto (fun a => gam (rad d (n a)) (z a) ω (i a - 1) (j a + 1 - i a)) L (𝓝 (prof (Hpb d p b))) := by
  filter_upwards [upper_all hd, lower_all hd, escape_lower hd, escape_upper hd] with ω hu hlo h1 h2 p hp hp1 b hb
  have hr := radius_lim hd hu hlo hp hp1 hb
  have hesc : ∀ {ι : Type} {L : Filter ι} {n l i j : ι → ℕ} {z : ι → Site d}, Tendsto n L atTop → (∀ᶠ a in L, Qual ω p b (n a) (l a) (z a) (i a) (j a)) →
      Tendsto (fun a => l a / rad d (n a)) L (𝓝 (rho d p b)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ a in L, (n a : ℝ) ^ (1 / 2 - ε) ≤ ‖emb (z a)‖ ∧ ‖emb (z a)‖ ≤ (n a : ℝ) ^ (1 / 2 + ε) := by
    intro ι L n l i j z hn hq hl ε hε
    filter_upwards [h1 p hp hp1 b hb hn hq hl (1 / 2 - ε) (by linarith), hn.eventually (h2 p hp b ε hε), hq] with a a1 a2 a3
    exact ⟨a1.le, a2 _ _ _ _ a3⟩
  refine ⟨hr, ?_, ?_, fun ε hε => ?_, fun hn hq hl => ⟨hesc hn hq hl, profile_lim hd hu hp hp1 hb hn hq hl⟩⟩
  · have h3 := ((hr.const_mul 2).add (tendsto_const_nhds.div_atTop (rad_tendsto hd) : Tendsto (fun n => 1 / rad d n) atTop (𝓝 0))).pow d
    rw [add_zero, mul_pow] at h3
    refine h3.congr fun n => ?_
    rw [← div_pow]; congr 1; ring
  · have hρ := (rho_spec hd hp hp1 hb).1
    exact (wit_exists hd hlo hp hp1 hb (half_pos hρ) (by linarith)).mono fun n ⟨z, i, j, h⟩ => Dn_mem (by omega) hp ⟨_, z, i, j, h⟩
  · by_contra hcon
    have : ∀ m : ℕ, ∃ n ≥ m, ∃ z i j, Qual ω p b n (Dn ω p b n) z i j ∧ ¬((n : ℝ) ^ (1 / 2 - ε) ≤ ‖emb z‖ ∧ ‖emb z‖ ≤ (n : ℝ) ^ (1 / 2 + ε)) := fun m => by
      obtain ⟨n, h1, h2⟩ := ((not_eventually.1 hcon).and_eventually (eventually_ge_atTop m)).exists
      simp only [not_forall] at h1
      obtain ⟨z, i, j, h3, h4⟩ := h1
      exact ⟨n, h2, z, i, j, h3, h4⟩
    choose n hn z i j hq1 hq2 using this
    have hnt : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
    obtain ⟨m, hm⟩ := (hesc hnt (Eventually.of_forall hq1) (hr.comp hnt) ε hε).exists
    exact hq2 m hm

end PartialCubeProfiles
