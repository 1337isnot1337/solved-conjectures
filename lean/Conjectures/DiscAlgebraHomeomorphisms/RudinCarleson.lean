import Conjectures.DiscAlgebraHomeomorphisms.Peak
import Mathlib.Analysis.Normed.Group.ControlledClosure
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# The Rudin–Carleson theorem

Every continuous function on a compact subset `E` of the unit circle of linear measure zero is the
restriction of a disc algebra function with the same bound.  The proof uses Fatou's peak function,
the Stone–Weierstrass theorem on `E` and a series of powers of the peak function.
-/

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace DiscAlgebraHomeomorphisms

noncomputable section

/-- The disc algebra as a subalgebra of the continuous functions on the closed disc. -/
def discSubalgebra : Subalgebra ℂ C(closedBall (0 : ℂ) 1, ℂ) where
  carrier := {F | ∃ f, InDiscAlgebra f ∧ ∀ x, F x = f x}
  mul_mem' := by
    rintro F G ⟨f, hf, hF⟩ ⟨g, hg, hG⟩
    exact ⟨fun z => f z * g z, inDiscAlgebra_iff.2 ⟨hf.differentiableOn.mul hg.differentiableOn,
      hf.continuousOn.mul hg.continuousOn⟩, fun x => by simp [hF, hG]⟩
  add_mem' := by
    rintro F G ⟨f, hf, hF⟩ ⟨g, hg, hG⟩
    exact ⟨fun z => f z + g z, inDiscAlgebra_iff.2 ⟨hf.differentiableOn.add hg.differentiableOn,
      hf.continuousOn.add hg.continuousOn⟩, fun x => by simp [hF, hG]⟩
  algebraMap_mem' c := ⟨fun _ => c, diffContOnCl_const, fun x => rfl⟩

theorem InDiscAlgebra.exists_mem {f : ℂ → ℂ} (hf : InDiscAlgebra f) :
    ∃ F ∈ discSubalgebra, ∀ x, F x = f x :=
  ⟨⟨fun x => f x, continuousOn_iff_continuous_domRestrict.1 hf.continuousOn⟩, ⟨f, hf, fun _ => rfl⟩,
    fun _ => rfl⟩

theorem isClosed_discSubalgebra :
    IsClosed (discSubalgebra : Set C(closedBall (0 : ℂ) 1, ℂ)) := by
  refine isClosed_of_closure_subset fun F hF => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hF
  choose f hf hfu using hu
  classical
  let g : ℂ → ℂ := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then F ⟨z, h⟩ else 0
  have hg : ∀ x : closedBall (0 : ℂ) 1, g x = F x := fun x => dite_eq_left x.2
  have hunif : TendstoUniformlyOn f g atTop (closedBall 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 hlim) ε hε] with n hn z hz
    have := (ContinuousMap.dist_apply_le_dist (f := u n) (g := F) ⟨z, hz⟩).trans_lt hn
    rw [hfu n ⟨z, hz⟩, ← hg ⟨z, hz⟩, dist_comm] at this
    exact this
  refine ⟨g, inDiscAlgebra_iff.2 ⟨?_, ?_⟩, fun x => (hg x).symm⟩
  · exact (hunif.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (hf n).differentiableOn) isOpen_ball
  · exact hunif.continuousOn (Eventually.of_forall fun n => (hf n).continuousOn).frequently

variable {E : Set ℂ}

/-- The coordinate function has its conjugate on `E` in the restriction of the disc algebra. -/
theorem exists_conj {p : ℂ → ℂ} (hp : InDiscAlgebra p) (hEs : E ⊆ sphere 0 1)
    (hpE : ∀ w ∈ E, p w = 1) (hp0 : ‖p 0‖ < 1) :
    ∃ f, InDiscAlgebra f ∧ ∀ w ∈ E, f w = (starRingEnd ℂ) w := by
  have h1 : (1 - p 0) ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h, norm_one] at hp0; exact lt_irrefl _ hp0
  have hn : closedBall (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := closedBall_mem_nhds _ one_pos
  have hd : DifferentiableAt ℂ p 0 := hp.differentiableOn.differentiableAt (ball_mem_nhds _ one_pos)
  refine ⟨fun w => dslope p 0 w / (1 - p 0), inDiscAlgebra_iff.2 ⟨?_, ?_⟩, fun w hw => ?_⟩
  · exact ((Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).2
      hp.differentiableOn).div_const _
  · exact ((continuousOn_dslope hn).2 ⟨hp.continuousOn, hd⟩).div_const _
  · have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 (hEs hw)
    have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw1]; exact one_ne_zero)
    simp only [dslope_of_ne _ hw0, slope_def_field, hpE w hw, sub_zero]
    rw [div_div, mul_comm, ← div_div, div_self h1, one_div, Complex.inv_def,
      Complex.normSq_eq_norm_sq, hw1]
    simp

/-- Off a peak set the powers of the peak function become small, uniformly on closed sets. -/
theorem exists_pow_small {p : ℂ → ℂ} (hp : InDiscAlgebra p)
    (hpo : ∀ w, ‖w‖ ≤ 1 → w ∉ E → ‖p w‖ < 1) {φ : ℂ → ℝ} (hφ : ContinuousOn φ (closedBall 0 1))
    {a c : ℝ} (hE : ∀ w ∈ E, φ w < a) (hc : 0 < c) :
    ∃ k : ℕ, ∀ w, ‖w‖ ≤ 1 → a ≤ φ w → ‖p w‖ ^ k ≤ c := by
  have hK : IsCompact (closedBall (0 : ℂ) 1 ∩ φ ⁻¹' Ici a) :=
    (isCompact_closedBall _ _).of_isClosed_subset
      (hφ.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici) inter_subset_left
  rcases (closedBall (0 : ℂ) 1 ∩ φ ⁻¹' Ici a).eq_empty_or_nonempty with h | hne
  · exact ⟨0, fun w hw ha => by
      have : w ∈ closedBall (0 : ℂ) 1 ∩ φ ⁻¹' Ici a := ⟨mem_closedBall_zero_iff.2 hw, ha⟩
      rw [h] at this; exact this.elim⟩
  obtain ⟨w₀, hw₀, hmax⟩ := hK.exists_isMaxOn hne (hp.continuousOn.norm.mono inter_subset_left)
  have hlt : ‖p w₀‖ < 1 := hpo _ (mem_closedBall_zero_iff.1 hw₀.1) fun h =>
    (hE _ h).not_ge hw₀.2
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hc hlt
  exact ⟨k, fun w hw ha => (pow_le_pow_left₀ (norm_nonneg _)
    (hmax (show w ∈ _ from ⟨mem_closedBall_zero_iff.2 hw, ha⟩)) k).trans hk.le⟩

theorem inDiscAlgebra_pow {p : ℂ → ℂ} (hp : InDiscAlgebra p) (k : ℕ) :
    InDiscAlgebra fun w => p w ^ k :=
  inDiscAlgebra_iff.2 ⟨hp.differentiableOn.pow k, hp.continuousOn.pow k⟩

theorem inDiscAlgebra_mul {p q : ℂ → ℂ} (hp : InDiscAlgebra p) (hq : InDiscAlgebra q) :
    InDiscAlgebra fun w => p w * q w :=
  inDiscAlgebra_iff.2 ⟨hp.differentiableOn.mul hq.differentiableOn,
    hp.continuousOn.mul hq.continuousOn⟩

/-- The inclusion of `E` in the closed disc. -/
def inclusionMap (hEs : E ⊆ sphere (0 : ℂ) 1) : C(E, closedBall (0 : ℂ) 1) :=
  ⟨fun x => ⟨x, sphere_subset_closedBall (hEs x.2)⟩, by fun_prop⟩

/-- Every continuous function on `E` extends to the disc algebra (without a sharp bound). -/
theorem exists_interpolant (hE : IsCompact E) (hEs : E ⊆ sphere 0 1) (h0 : μH[1] E = 0)
    (h : C(E, ℂ)) : ∃ f, InDiscAlgebra f ∧ ∀ x : E, f x = h x := by
  have : CompactSpace E := isCompact_iff_compactSpace.1 hE
  obtain ⟨p, hp, hpE, hpo⟩ := exists_peak hE hEs h0
  have h0E : (0 : ℂ) ∉ E := fun hh => by simpa using hEs hh
  let ι := inclusionMap hEs
  let G := discSubalgebra.toSubmodule.toAddSubgroup
  have : CompleteSpace G := (isClosed_discSubalgebra.isComplete).completeSpace_coe
  let res : NormedAddGroupHom G C(E, ℂ) :=
    { toFun := fun F => F.1.comp ι
      map_add' := fun _ _ => rfl
      bound' := ⟨1, fun F => by
        rw [one_mul]
        exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => F.1.norm_coe_le_norm (ι x)⟩ }
  have hres : ∀ (F : G) (x : E), res F x = F.1 (ι x) := fun _ _ => rfl
  -- approximation by restrictions
  have hdense : res.range.topologicalClosure = ⊤ := by
    let R : Subalgebra ℂ C(E, ℂ) :=
      discSubalgebra.map (ContinuousMap.compRightAlgHom ℂ ℂ ι)
    let S : StarSubalgebra ℂ C(E, ℂ) := StarAlgebra.adjoin ℂ {ContinuousMap.restrict E (.id ℂ)}
    have hS : S.topologicalClosure = ⊤ :=
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S fun x y hxy =>
        ⟨_, ⟨ContinuousMap.restrict E (.id ℂ), StarAlgebra.self_mem_adjoin_singleton _ _, rfl⟩,
          fun hh => hxy (Subtype.ext hh)⟩
    have hSR : (S : Set C(E, ℂ)) ⊆ R := by
      have : S.toSubalgebra ≤ R := by
        rw [StarAlgebra.adjoin_toSubalgebra]
        refine Algebra.adjoin_le ?_
        rw [star_singleton]
        rintro F (hF | hF)
        · rw [mem_singleton_iff] at hF
          obtain ⟨F', hF', e⟩ := InDiscAlgebra.exists_mem (f := fun z => z)
            differentiable_id.diffContOnCl
          exact ⟨F', hF', by rw [hF]; ext x; exact e (ι x)⟩
        · rw [mem_singleton_iff] at hF
          obtain ⟨f, hf, hfE⟩ := exists_conj hp hEs hpE (hpo 0 (by simp) h0E)
          obtain ⟨F', hF', e⟩ := hf.exists_mem
          exact ⟨F', hF', by rw [hF]; ext x; exact (e (ι x)).trans (hfE x x.2)⟩
      exact this
    have hRr : (R : Set C(E, ℂ)) ⊆ res.range := by
      rintro _ ⟨F, hF, rfl⟩
      exact ⟨⟨F, hF⟩, rfl⟩
    rw [eq_top_iff]
    intro F _
    have hF : F ∈ S.topologicalClosure := by rw [hS]; trivial
    exact closure_mono (hSR.trans hRr) hF
  -- controlled lifting on the range
  have hsurj : res.SurjectiveOnWith res.range 2 := by
    rintro u ⟨F, rfl⟩
    obtain ⟨f, hf, hFf⟩ := F.2
    change ∃ g : G, res g = res F ∧ ‖g.1‖ ≤ 2 * ‖res F‖
    by_cases hu : ‖res F‖ = 0
    · exact ⟨0, by rw [map_zero, norm_eq_zero.1 hu], by simp⟩
    have hupos : 0 < ‖res F‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
    obtain ⟨k, hk⟩ := exists_pow_small (c := 2 * ‖res F‖ / (‖F.1‖ + 1)) (a := 2 * ‖res F‖) hp hpo
      hf.continuousOn.norm (fun w hw => by
        have := (res F).norm_coe_le_norm ⟨w, hw⟩
        rw [hres, hFf] at this
        have e : ((ι ⟨w, hw⟩ : closedBall (0 : ℂ) 1) : ℂ) = w := rfl
        rw [e] at this
        linarith) (by positivity)
    obtain ⟨P, hP, hPp⟩ := (inDiscAlgebra_mul hf (inDiscAlgebra_pow hp k)).exists_mem
    refine ⟨⟨P, hP⟩, ?_, ?_⟩
    · ext x
      rw [hres, hres, hFf]
      refine (hPp _).trans ?_
      have : p (ι x) = 1 := hpE _ x.2
      rw [this, one_pow, mul_one]
    · refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
      have hx := mem_closedBall_zero_iff.1 x.2
      have hfx : ‖f x‖ ≤ ‖F.1‖ := by rw [← hFf]; exact F.1.norm_coe_le_norm x
      rw [hPp, norm_mul, norm_pow]
      by_cases hle : 2 * ‖res F‖ ≤ ‖f x‖
      · have := hk x hx hle
        calc ‖f x‖ * ‖p x‖ ^ k ≤ ‖F.1‖ * (2 * ‖res F‖ / (‖F.1‖ + 1)) := by gcongr
          _ = (‖F.1‖ / (‖F.1‖ + 1)) * (2 * ‖res F‖) := by ring
          _ ≤ 1 * (2 * ‖res F‖) := by
            gcongr; rw [div_le_one (by positivity)]; linarith [norm_nonneg F.1]
          _ = _ := one_mul _
      · push Not at hle
        have hp1 : ‖p x‖ ≤ 1 := by
          by_cases hxE : (x : ℂ) ∈ E
          · rw [hpE _ hxE, norm_one]
          · exact (hpo _ hx hxE).le
        calc ‖f x‖ * ‖p x‖ ^ k ≤ ‖f x‖ * 1 := by
              gcongr; exact pow_le_one₀ (norm_nonneg _) hp1
          _ ≤ _ := by linarith
  have := controlled_closure_of_complete (by norm_num) one_pos hsurj
  rw [hdense] at this
  obtain ⟨F, hF, -⟩ := this h trivial
  obtain ⟨f, hf, hFf⟩ := F.2
  exact ⟨f, hf, fun x => by rw [← hF, hres, hFf]; rfl⟩

theorem sum_half_pow (m : ℕ) :
    ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2) ^ m := by
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- **The Rudin–Carleson theorem.** Let `E` be a compact subset of the unit circle of linear
measure zero.  Every continuous `h` on `E` with `|h| ≤ B` is the restriction to `E` of a disc
algebra function `f` with `|f| ≤ B` on the closed disc. -/
theorem rudin_carleson (hE : IsCompact E) (hEs : E ⊆ sphere 0 1) (h0 : μH[1] E = 0)
    {h : ℂ → ℂ} (hh : ContinuousOn h E) {B : ℝ} (hB : 0 ≤ B) (hhB : ∀ w ∈ E, ‖h w‖ ≤ B) :
    ∃ f, InDiscAlgebra f ∧ (∀ w ∈ E, f w = h w) ∧ ∀ w, ‖w‖ ≤ 1 → ‖f w‖ ≤ B := by
  rcases hB.eq_or_lt with rfl | hB
  · exact ⟨fun _ => 0, diffContOnCl_const, fun w hw => (norm_le_zero_iff.1 (hhB w hw)).symm,
      by simp⟩
  obtain ⟨p, hp, hpE, hpo⟩ := exists_peak hE hEs h0
  obtain ⟨f, hf, hfE⟩ := exists_interpolant hE hEs h0
    ⟨fun x : E => h x, continuousOn_iff_continuous_domRestrict.1 hh⟩
  have hfE' : ∀ w ∈ E, f w = h w := fun w hw => hfE ⟨w, hw⟩
  have hp1 : ∀ w, ‖w‖ ≤ 1 → ‖p w‖ ≤ 1 := fun w hw => by
    by_cases hxE : w ∈ E
    · rw [hpE _ hxE, norm_one]
    · exact (hpo _ hw hxE).le
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
  set M₁ := max (M / B) 1 with hM₁
  have hM1 : 1 ≤ M₁ := le_max_right _ _
  let φ : ℂ → ℝ := fun w => ‖f w‖ / B
  have hφM : ∀ w, ‖w‖ ≤ 1 → φ w ≤ M₁ := fun w hw =>
    (div_le_div_of_nonneg_right (hM w (mem_closedBall_zero_iff.2 hw)) hB.le).trans
      (le_max_left _ _)
  have hφ0 : ∀ w, 0 ≤ φ w := fun w => by positivity
  set c : ℝ := 1 / (2 * M₁) with hc
  have hcpos : 0 < c := by positivity
  have hc2 : c ≤ 1 / 2 := by
    rw [hc]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hcM : M₁ * c ≤ 1 := by rw [hc]; field_simp; norm_num
  choose k hk using fun i : ℕ => exists_pow_small (φ := φ) (a := 1 + (1 / 2) ^ (i + 2)) (c := c)
    hp hpo (hf.continuousOn.norm.div_const B) (fun w hw => by
      have : φ w ≤ 1 := by
        rw [div_le_one hB, hfE' w hw]; exact hhB w hw
      have : (0 : ℝ) < (1 / 2) ^ (i + 2) := by positivity
      linarith) hcpos
  let g : ℂ → ℂ := fun w => ∑' i : ℕ, (1 / 2 : ℂ) ^ (i + 1) * p w ^ k i
  have hhalf : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1)) 1 := by
    have := hasSum_geometric_two.mul_left (1 / 2 : ℝ)
    convert! this using 1
    · funext i; ring
    · norm_num
  have hterm : ∀ i w, ‖w‖ ≤ 1 → ‖(1 / 2 : ℂ) ^ (i + 1) * p w ^ k i‖ ≤ (1 / 2 : ℝ) ^ (i + 1) := by
    intro i w hw
    rw [norm_mul, norm_pow, norm_pow]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (hp1 w hw))
  have hg : InDiscAlgebra g := by
    refine inDiscAlgebra_iff.2 ⟨?_, ?_⟩
    · exact Complex.differentiableOn_tsum_of_summable_norm hhalf.summable
        (fun i => ((inDiscAlgebra_pow hp (k i)).differentiableOn.const_mul _)) isOpen_ball
        fun i w hw => hterm i w (mem_ball_zero_iff.1 hw).le
    · exact continuousOn_tsum (fun i => (inDiscAlgebra_pow hp (k i)).continuousOn.const_mul _)
        hhalf.summable fun i w hw => hterm i w (mem_closedBall_zero_iff.1 hw)
  refine ⟨fun w => f w * g w, inDiscAlgebra_mul hf hg, fun w hw => ?_, fun w hw => ?_⟩
  · have : g w = 1 := by
      have h1 : HasSum (fun i : ℕ => (((1 / 2 : ℝ) ^ (i + 1) : ℝ) : ℂ)) ((1 : ℝ) : ℂ) :=
        Complex.hasSum_ofReal.2 hhalf
      simp only [g, hpE w hw, one_pow, mul_one]
      push_cast at h1
      exact h1.tsum_eq
    simp only [this, mul_one, hfE' w hw]
  · -- the bound
    have hsn : Summable fun i : ℕ => ‖(1 / 2 : ℂ) ^ (i + 1) * p w ^ k i‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hterm i w hw) hhalf.summable
    have hg1 : ‖g w‖ ≤ 1 := (norm_tsum_le_tsum_norm hsn).trans
      ((hsn.tsum_le_tsum (fun i => hterm i w hw) hhalf.summable).trans hhalf.tsum_eq.le)
    have key : φ w * ‖g w‖ ≤ 1 := by
      by_cases hφ1 : φ w ≤ 1
      · exact (mul_le_mul hφ1 hg1 (norm_nonneg _) zero_le_one).trans (one_mul _).le
      push Not at hφ1
      have hex : ∃ i : ℕ, 1 + (1 / 2 : ℝ) ^ (i + 2) ≤ φ w := by
        obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hφ1) (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨i, ?_⟩
        have : (1 / 2 : ℝ) ^ (i + 2) ≤ (1 / 2) ^ i :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      classical
      set m := Nat.find hex with hm
      have hmle : ∀ i, m ≤ i → 1 + (1 / 2 : ℝ) ^ (i + 2) ≤ φ w := fun i hi => by
        have h1 := Nat.find_spec hex
        have : (1 / 2 : ℝ) ^ (i + 2) ≤ (1 / 2) ^ (m + 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      have hbound : ‖g w‖ ≤ 1 - (1 / 2) ^ m * (1 - c) := by
        refine (norm_tsum_le_tsum_norm hsn).trans ?_
        rw [← hsn.sum_add_tsum_nat_add m]
        have h1 : ∑ i ∈ Finset.range m, ‖(1 / 2 : ℂ) ^ (i + 1) * p w ^ k i‖ ≤ 1 - (1 / 2) ^ m := by
          refine (Finset.sum_le_sum fun i _ => hterm i w hw).trans (sum_half_pow m).le
        have h2 : ∑' i : ℕ, ‖(1 / 2 : ℂ) ^ (i + m + 1) * p w ^ k (i + m)‖ ≤ (1 / 2) ^ m * c := by
          have hs : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1) * ((1 / 2) ^ m * c))
            (1 * ((1 / 2) ^ m * c)) := hhalf.mul_right _
          rw [one_mul] at hs
          rw [← hs.tsum_eq]
          refine Summable.tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff m).2 hsn) hs.summable
          rw [norm_mul, norm_pow, norm_pow]
          have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          rw [this]
          calc (1 / 2 : ℝ) ^ (i + m + 1) * ‖p w‖ ^ k (i + m) ≤ (1 / 2 : ℝ) ^ (i + m + 1) * c := by
                gcongr; exact hk _ w hw (hmle _ (by omega))
            _ = _ := by ring
        linarith
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · rw [hm0] at hbound
        have : ‖g w‖ ≤ c := by linarith
        calc φ w * ‖g w‖ ≤ M₁ * c := mul_le_mul (hφM w hw) this (norm_nonneg _) (by linarith)
          _ ≤ 1 := hcM
      · have h1 : ¬ 1 + (1 / 2 : ℝ) ^ (m - 1 + 2) ≤ φ w := Nat.find_min hex (by omega)
        push Not at h1
        have e : m - 1 + 2 = m + 1 := by omega
        rw [e] at h1
        set x : ℝ := (1 / 2) ^ m
        have hx : 0 < x := by positivity
        have h2 : φ w < 1 + x / 2 := by rw [pow_succ] at h1; linarith
        have h3 : ‖g w‖ ≤ 1 - x / 2 := by nlinarith
        nlinarith [norm_nonneg (g w), hφ0 w]
    have : ‖f w‖ = φ w * B := by simp only [φ]; field_simp
    rw [norm_mul, this]
    nlinarith

end

end DiscAlgebraHomeomorphisms
