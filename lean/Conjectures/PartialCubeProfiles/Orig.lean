import Conjectures.PartialCubeProfiles.Wit
import Mathlib.Analysis.PSeries

/-! # Comparison with cubes centred at the origin -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d]

/-- The largest radius of a cube centred at the origin that is visited to the fraction `p` at the times `1, …, n`, or `0` if there is none. -/
noncomputable def D0 (ω : Steps d) (p : ℝ) (n : ℕ) : ℕ :=
  sSup {l | p * (cube (0 : Site d) l).card ≤ ((cube (0 : Site d) l ∩ sites ω 1 n).card : ℝ)}

/-- **At the fixed origin the largest radius does not grow.** Almost surely, for every `p > 0`, it is constant from some time on. -/
theorem origin_stable (hd : 3 ≤ d) : ∀ᵐ ω ∂(W d), ∀ p : ℝ, 0 < p → ∃ l₀ : ℕ, ∀ᶠ n in atTop, D0 ω p n = l₀ := by
  have hd0 := d_pos (d := d)
  set R : ℝ := d + 1
  have hR : 1 ≤ R := by simp only [R]; linarith
  have key : ∀ᵐ ω ∂(W d), ∀ A : ℚ, 0 < (A : ℝ) → ∀ᶠ l : ℕ in atTop, ∀ N : ℕ, occT l 0 ω N (indicator (Metric.ball 0 R) 1) ≤ gC * A * R ^ 2 := by
    refine ae_all_iff.2 fun A => ae_all_iff.2 fun hA => ?_
    let E : ℕ → Set (Steps d) := fun l => {ω | ∃ N : ℕ, gC * A * R ^ 2 < occT l 0 ω N (indicator (Metric.ball 0 R) 1)}
    have hs : Summable fun l : ℕ => 2 * Real.exp (l * -(A : ℝ)) := (Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos hA)).mul_left 2
    have hP : ∀ᶠ l : ℕ in atTop, Pr (E l) ≤ 2 * Real.exp (l * -(A : ℝ)) := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 20000 (d : ℝ))] with l hl
      have h1 : (20000 : ℝ) ≤ l := (le_max_left _ _).trans hl
      refine (growth_prob hd h1 ((le_max_right _ _).trans hl) 0 0 hA.le hR).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
      have h2 : (l : ℝ) ≤ (l : ℝ) ^ (d - 2) := le_self_pow₀ (by linarith) (by omega)
      nlinarith
    have hfin : ∑' l : ℕ, W d (E l) ≠ ∞ := by
      obtain ⟨N, hN⟩ := eventually_atTop.1 hP
      have h1 : Summable fun l : ℕ => Pr (E l) :=
        Summable.of_norm_bounded_eventually_nat hs (eventually_atTop.2 ⟨N, fun n hn => by rw [Real.norm_of_nonneg (Pr_nonneg _)]; exact hN n hn⟩)
      have h2 : ∀ l : ℕ, W d (E l) = ENNReal.ofReal (Pr (E l)) := fun n => (ofReal_measureReal (measure_ne_top _ _)).symm
      simp only [h2]; exact h1.tsum_ofReal_ne_top
    exact (ae_eventually_notMem hfin).mono fun ω h => h.mono fun l hl N => not_lt.1 fun h => hl ⟨N, h⟩
  filter_upwards [key] with ω hω p hp
  have hgC : 0 < gC := by unfold gC; norm_num
  obtain ⟨A, h1, h2⟩ := exists_rat_btwn (show 0 < p / (gC * R ^ 2) by positivity)
  have h3 : gC * A * R ^ 2 < p := by rw [lt_div_iff₀ (by positivity)] at h2; linarith
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hω A h1)
  have hbd : ∀ n l, p * (cube (0 : Site d) l).card ≤ ((cube (0 : Site d) l ∩ sites ω 1 n).card : ℝ) → l ≤ max L 1 := by
    intro n l hl
    by_contra hcon
    have hl1 : L ≤ l ∧ 1 ≤ l := by omega
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1.2
    have h4 := hL l hl1.1 (n + 1)
    have h5 : ((cube (0 : Site d) l ∩ sites ω 1 n).card : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), indicator (Metric.ball (0 : Eu d) R) 1 ((l : ℝ)⁻¹ • emb (0 + pos ω k)) := by
      classical
      have h6 : cube (0 : Site d) l ∩ sites ω 1 n ⊆ ((Finset.range (n + 1)).filter fun k => pos ω k ∈ cube (0 : Site d) l).image (pos ω) := fun x hx => by
        obtain ⟨c1, c2⟩ := Finset.mem_inter.1 hx
        simp only [sites, Finset.mem_image, Finset.mem_Icc] at c2
        obtain ⟨k, hk, rfl⟩ := c2
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), c1⟩)
      have h7 : ((cube (0 : Site d) l ∩ sites ω 1 n).card : ℝ) ≤ ((Finset.range (n + 1)).filter fun k => pos ω k ∈ cube (0 : Site d) l).card := by
        exact_mod_cast (Finset.card_le_card h6).trans Finset.card_image_le
      refine h7.trans ?_
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs with hk
      · rw [indicator_of_mem]; · rfl
        rw [mem_ball_zero_iff, zero_add, norm_smul, norm_inv, Real.norm_natCast, inv_mul_lt_iff₀ hl0]
        have h8 : ‖emb (pos ω k)‖ ≤ d * l := norm_le_of_coord hl0.le fun i => by
          have := mem_cube.1 hk i
          rw [Pi.zero_apply, sub_zero] at this
          have h9 : |((pos ω k i : ℤ) : ℝ)| ≤ l := by exact_mod_cast this
          simpa [emb] using h9
        simp only [R]; linarith
      · exact indicator_nonneg (fun _ _ => zero_le_one) _
    have h10 : p ≤ occT l 0 ω (n + 1) (indicator (Metric.ball 0 R) 1) := by
      rw [occT, le_div_iff₀ (by positivity)]
      refine le_trans ?_ (hl.trans h5)
      rw [cube_card]; push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0.le (by linarith) d) hp.le
    linarith
  have hbd' : ∀ n, BddAbove {l | p * (cube (0 : Site d) l).card ≤ ((cube (0 : Site d) l ∩ sites ω 1 n).card : ℝ)} := fun n => ⟨_, fun l hl => hbd n l hl⟩
  have hmono : Monotone (D0 ω p) := fun m n hmn => by
    rcases Set.eq_empty_or_nonempty {l | p * (cube (0 : Site d) l).card ≤ ((cube (0 : Site d) l ∩ sites ω 1 m).card : ℝ)} with h | h
    · rw [D0, h, csSup_empty]; exact Nat.zero_le _
    · refine csSup_le_csSup (hbd' n) h fun l (hl : p * (cube (0 : Site d) l).card ≤ ((cube (0 : Site d) l ∩ sites ω 1 m).card : ℝ)) => hl.trans ?_
      classical
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left (by
        intro x hx
        simp only [sites, Finset.mem_image, Finset.mem_Icc] at hx ⊢
        obtain ⟨k, hk, rfl⟩ := hx; exact ⟨k, ⟨hk.1, hk.2.trans hmn⟩, rfl⟩))
  have hle : ∀ n, D0 ω p n ≤ max L 1 := fun n => by
    rcases Set.eq_empty_or_nonempty {l | p * (cube (0 : Site d) l).card ≤ ((cube (0 : Site d) l ∩ sites ω 1 n).card : ℝ)} with h | h
    · rw [D0, h, csSup_empty]; exact Nat.zero_le _
    · exact csSup_le h fun l hl => hbd n l hl
  have hfin : (range (D0 ω p)).Finite := (Set.finite_Iic (max L 1)).subset (range_subset_iff.2 hle)
  obtain ⟨m, hm⟩ : ∃ m, D0 ω p m = sSup (range (D0 ω p)) := Nat.sSup_mem (range_nonempty _) hfin.bddAbove
  refine ⟨D0 ω p m, eventually_atTop.2 ⟨m, fun n hn => le_antisymm ?_ (hmono hn)⟩⟩
  rw [hm]; exact le_csSup hfin.bddAbove (mem_range_self n)

end PartialCubeProfiles
