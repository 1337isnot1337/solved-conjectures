import Conjectures.BerndtssonZeros.Mollify
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Existence of the Riesz measure

The Laplacian of a plurisubharmonic function `u ≢ -∞` is a positive measure.
-/

open MeasureTheory Set Filter Metric Topology
open scoped ContDiff CompactlySupported

namespace BerndtssonZeros

variable {n : ℕ} {u : (Fin n → ℂ) → EReal} {Ω : Set (Fin n → ℂ)}

/-- Test functions in `Ω`. -/
structure IsTest (Ω : Set (Fin n → ℂ)) (φ : (Fin n → ℂ) → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  supp : tsupport φ ⊆ Ω

lemma IsTest.c2 {φ : (Fin n → ℂ) → ℝ} (h : IsTest Ω φ) : ContDiff ℝ 2 φ :=
  h.smooth.of_le (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))

/-- The mollification with radius `1/(j+1)`. -/
noncomputable def mol (f : (Fin n → ℂ) → ℝ) (j : ℕ) : (Fin n → ℂ) → ℝ :=
  moll f ((bump (n := n) (1 / ((j : ℝ) + 1)) Nat.one_div_pos_of_nat).normed volume)

lemma mol_smooth {f : (Fin n → ℂ) → ℝ} (hf : Continuous f) (j : ℕ) : ContDiff ℝ ∞ (mol f j) := by
  rw [mol, moll_eq]
  exact (ContDiffBump.hasCompactSupport_normed _).contDiff_convolution_right _
    hf.locallyIntegrable (ContDiffBump.contDiff_normed _)

lemma mol_near {f : (Fin n → ℂ) → ℝ} {j : ℕ} {z : Fin n → ℂ}
    (h : mol f j z ≠ 0) : ∃ ξ, f ξ ≠ 0 ∧ dist z ξ ≤ 1 / ((j : ℝ) + 1) := by
  by_contra! hc
  refine h (integral_eq_zero_of_ae (Eventually.of_forall fun ξ => ?_))
  by_contra h0
  have h1 : f ξ ≠ 0 := fun h' => h0 (mul_eq_zero_of_left h' _)
  have h2 : (bump (n := n) (1 / ((j : ℝ) + 1)) Nat.one_div_pos_of_nat).normed volume (z - ξ) ≠ 0 :=
    fun h' => h0 (mul_eq_zero_of_right _ h')
  have h3 := subset_tsupport _ (Function.mem_support.2 h2)
  rw [ContDiffBump.tsupport_normed_eq, mem_closedBall_zero_iff] at h3
  have := hc ξ h1
  rw [dist_eq_norm] at this
  exact absurd (lt_of_lt_of_le this h3) (lt_irrefl _)

/-- Mollifications converge uniformly, with supports in a fixed compact set. -/
lemma mol_conv {f : (Fin n → ℂ) → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) {e : ℝ}
    (he : 0 < e) : ∀ᶠ j in atTop, ∀ z, |mol f j z - f z| ≤ e := by
  have uc := hc.uniformContinuous_of_continuous hf
  obtain ⟨d, hd, hosc⟩ := Metric.uniformContinuous_iff.1 uc e he
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [t.eventually (gt_mem_nhds hd)] with j hj z
  set b := bump (n := n) (1 / ((j : ℝ) + 1)) Nat.one_div_pos_of_nat with hb
  have iψ : Integrable (b.normed volume) := b.integrable_normed
  have iψ' : Integrable fun ξ => b.normed volume (z - ξ) := iψ.comp_sub_left z
  have cψ : Continuous (b.normed volume) := b.continuous_normed
  have i1 : Integrable fun ξ => f ξ * b.normed volume (z - ξ) :=
    (by fun_prop : Continuous fun ξ => f ξ * b.normed volume (z - ξ)).integrable_of_hasCompactSupport
      hc.mul_right
  have one : ∫ ξ, b.normed volume (z - ξ) = 1 := by
    rw [integral_sub_left_eq_self (fun ξ => b.normed volume ξ)]; exact b.integral_normed
  have e3 : mol f j z - f z = ∫ ξ, (f ξ - f z) * b.normed volume (z - ξ) := by
    simp_rw [sub_mul]
    rw [integral_sub i1 (iψ'.const_mul _), integral_const_mul, one, mul_one]; rfl
  rw [e3]
  calc ‖∫ ξ, (f ξ - f z) * b.normed volume (z - ξ)‖ ≤ ∫ ξ, e * b.normed volume (z - ξ) := by
        refine norm_integral_le_of_norm_le (iψ'.const_mul _) (Eventually.of_forall fun ξ => ?_)
        rw [norm_mul, Real.norm_of_nonneg (b.nonneg_normed _)]
        by_cases h1 : b.normed volume (z - ξ) = 0
        · simp [h1]
        refine mul_le_mul_of_nonneg_right ?_ (b.nonneg_normed _)
        have h3 := subset_tsupport _ (Function.mem_support.2 h1)
        rw [ContDiffBump.tsupport_normed_eq, mem_closedBall_zero_iff] at h3
        rw [← dist_eq_norm]
        refine (hosc ?_).le
        rw [dist_comm, dist_eq_norm]; exact lt_of_le_of_lt h3 hj
    _ = e := by rw [integral_const_mul, one, mul_one]

lemma mol_test (hΩ : IsOpen Ω) {f : (Fin n → ℂ) → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω) : ∃ Q, IsCompact Q ∧ Q ⊆ Ω ∧ tsupport f ⊆ Q ∧
      ∀ᶠ j in atTop, IsTest Ω (mol f j) ∧ ∀ z, z ∉ Q → mol f j z = 0 := by
  obtain ⟨d, hd, hdW⟩ := hc.isCompact.exists_cthickening_subset_open hΩ hs
  have hQ : IsCompact (cthickening d (tsupport f)) := hc.isCompact.cthickening
  refine ⟨_, hQ, hdW, self_subset_cthickening _, ?_⟩
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [t.eventually (gt_mem_nhds hd)] with j hj
  have h0 : ∀ z, z ∉ cthickening d (tsupport f) → mol f j z = 0 := fun z hz => by
    by_contra h
    obtain ⟨ξ, h1, h2⟩ := mol_near h
    exact hz (mem_cthickening_of_dist_le _ _ _ _ (subset_tsupport _ h1) (h2.trans (le_of_lt hj)))
  refine ⟨⟨mol_smooth hf j, HasCompactSupport.intro hQ h0, ?_⟩, h0⟩
  refine (closure_minimal (fun z hz => ?_) hQ.isClosed).trans hdW
  by_contra h'; exact hz (h0 z h')

/-- The distribution `Δu`. -/
noncomputable def dist' (u : (Fin n → ℂ) → EReal) (φ : (Fin n → ℂ) → ℝ) : ℝ :=
  ∫ z, (u z).toReal * lap φ z

lemma test_int (hl : LocallyIntegrableOn (fun z => (u z).toReal) Ω) {φ : (Fin n → ℂ) → ℝ}
    (h : IsTest Ω φ) : Integrable fun z => (u z).toReal * lap φ z := by
  have a1 : IntegrableOn (fun z => (u z).toReal * lap φ z) (tsupport φ) :=
    (hl.integrableOn_compact_subset h.supp h.compact).mul_continuousOn
      (continuous_lap h.c2).continuousOn h.compact
  rwa [integrableOn_iff_integrable_of_support_subset] at a1
  intro z hz
  by_contra h'
  exact hz (by simp [lap_zero h'])

lemma IsTest.lin {φ ψ : (Fin n → ℂ) → ℝ} (h : IsTest Ω φ) (k : IsTest Ω ψ) (a b : ℝ) :
    IsTest Ω (fun z => a * φ z + b * ψ z) := by
  have hz : ∀ z, z ∉ tsupport φ ∪ tsupport ψ → a * φ z + b * ψ z = 0 := fun z hz => by
    simp only [mem_union, not_or] at hz
    rw [image_eq_zero_of_notMem_tsupport hz.1, image_eq_zero_of_notMem_tsupport hz.2]; simp
  refine ⟨(contDiff_const.mul h.smooth).add (contDiff_const.mul k.smooth),
    HasCompactSupport.intro (h.compact.isCompact.union k.compact.isCompact) hz, ?_⟩
  refine (closure_minimal (fun z h' => ?_)
    ((isClosed_tsupport φ).union (isClosed_tsupport ψ))).trans (union_subset h.supp k.supp)
  by_contra h2; exact h' (hz z h2)

lemma dist'_lin (hl : LocallyIntegrableOn (fun z => (u z).toReal) Ω) {φ ψ : (Fin n → ℂ) → ℝ}
    (h : IsTest Ω φ) (k : IsTest Ω ψ) (a b : ℝ) :
    dist' u (fun z => a * φ z + b * ψ z) = a * dist' u φ + b * dist' u ψ := by
  have e : ∀ z, lap (fun z => a * φ z + b * ψ z) z = a * lap φ z + b * lap ψ z := fun z => by
    have : ∀ w, fderiv ℝ (fderiv ℝ fun z => a * φ z + b * ψ z) z w w =
        a * fderiv ℝ (fderiv ℝ φ) z w w + b * fderiv ℝ (fderiv ℝ ψ) z w w := fun w => by
      have ha : ContDiff ℝ 2 fun z => a * φ z := contDiff_const.mul h.c2
      have hb : ContDiff ℝ 2 fun z => b * ψ z := contDiff_const.mul k.c2
      have l : ∀ {f : (Fin n → ℂ) → ℝ}, ContDiff ℝ 2 f → Differentiable ℝ fun t : ℝ => f (z + t • w) :=
        fun hf => (hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).differentiable
          two_ne_zero
      have l2 : ∀ {f : (Fin n → ℂ) → ℝ}, ContDiff ℝ 2 f →
          Differentiable ℝ (deriv fun t : ℝ => f (z + t • w)) := fun {f} hf => by
        have h2 : ContDiff ℝ (1 + 1) fun t : ℝ => f (z + t • w) := by
          norm_num
          exact hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
        exact (contDiff_succ_iff_deriv.1 h2).2.2.differentiable one_ne_zero
      rw [← second_line h.c2, ← second_line k.c2, ← second_line (ha.add hb)]
      have h1 : (deriv fun t : ℝ => a * φ (z + t • w) + b * ψ (z + t • w)) =
          fun t => a * deriv (fun t : ℝ => φ (z + t • w)) t +
            b * deriv (fun t : ℝ => ψ (z + t • w)) t := by
        ext t
        rw [deriv_fun_add ((l h.c2 t).const_mul a) ((l k.c2 t).const_mul b), deriv_const_mul_field,
          deriv_const_mul_field]
      rw [h1, deriv_fun_add ((l2 h.c2 0).const_mul a) ((l2 k.c2 0).const_mul b),
        deriv_const_mul_field, deriv_const_mul_field]
    simp only [lap, levi, this, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [dist', dist', dist', ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((test_int hl h).const_mul a) ((test_int hl k).const_mul b)]
  congr 1; ext z; rw [e]; ring

/-- The positive functional. -/
structure Dat (u : (Fin n → ℂ) → EReal) (Ω : Set (Fin n → ℂ)) : Prop where
  opn : IsOpen Ω
  pre : IsPreconnected Ω
  psh : PSH u Ω
  ne : ∃ z ∈ Ω, u z ≠ ⊥

lemma Dat.loc (h : Dat u Ω) : LocallyIntegrableOn (fun z => (u z).toReal) Ω :=
  (h.psh.locallyIntegrable (μ := volume) h.opn h.pre h.ne).2

lemma Dat.pos (h : Dat u Ω) {φ : (Fin n → ℂ) → ℝ} (hφ : IsTest Ω φ) (h0 : ∀ z, 0 ≤ φ z) :
    0 ≤ dist' u φ := by
  have i : ∀ w, Integrable fun z => (u z).toReal * levi φ z w := fun w => by
    have a1 : IntegrableOn (fun z => (u z).toReal * levi φ z w) (tsupport φ) :=
      (h.loc.integrableOn_compact_subset hφ.supp hφ.compact).mul_continuousOn
        (continuous_levi hφ.c2 w).continuousOn hφ.compact
    rwa [integrableOn_iff_integrable_of_support_subset] at a1
    intro z hz
    by_contra h'
    exact hz (by simp [levi_eq_zero h' w])
  simp_rw [dist', lap, Finset.mul_sum]
  rw [integral_finsetSum _ fun _ _ => i _]
  exact Finset.sum_nonneg fun i _ => h.psh.levi_integral_nonneg h.opn h.pre h.ne hφ.c2 hφ.compact
    hφ.supp h0 _

/-- The distribution is bounded by the maximum norm on compact sets. -/
lemma Dat.bound (h : Dat u Ω) {Q : Set (Fin n → ℂ)} (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω) :
    ∃ C, 0 ≤ C ∧ ∀ φ, IsTest Ω φ → (∀ z, z ∉ Q → φ z = 0) → ∀ e, 0 ≤ e → (∀ z, |φ z| ≤ e) →
      |dist' u φ| ≤ C * e := by
  obtain ⟨O, hO, hQO, hOΩ, hOc⟩ := exists_open_between_and_isCompact_closure hQ h.opn hQΩ
  obtain ⟨g, g1, g0, gc, gb⟩ := exists_continuous_one_zero_of_isCompact hQ hO.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hQO)
  have gs : tsupport g ⊆ Ω := by
    refine (closure_mono fun z hz => ?_ : tsupport g ⊆ closure O).trans hOΩ
    by_contra h'; exact hz (g0 h')
  obtain ⟨_, _, _, _, ht⟩ := mol_test h.opn g.continuous gc gs
  obtain ⟨j, ⟨jt, _⟩, jc⟩ := (ht.and (mol_conv g.continuous gc (e := 1/2) (by norm_num))).exists
  set χ := mol g j
  have χ0 : ∀ z, 0 ≤ χ z := fun z => integral_nonneg fun ξ =>
    mul_nonneg (gb ξ).1 (ContDiffBump.nonneg_normed _ _)
  have χ1 : ∀ z ∈ Q, 1 ≤ 2 * χ z := fun z hz => by
    have h1 := (abs_le.1 (jc z)).1
    have h2 : g z = 1 := g1 hz
    linarith
  refine ⟨2 * dist' u χ, mul_nonneg two_pos.le (h.pos jt χ0), fun φ hφ hz e he hb => ?_⟩
  have key : ∀ σ : ℝ, |σ| = 1 → 0 ≤ 2 * e * dist' u χ + σ * dist' u φ := fun σ hσ => by
    rw [← dist'_lin h.loc jt hφ]
    refine h.pos (jt.lin hφ _ _) fun z => ?_
    by_cases hzQ : z ∈ Q
    · have h1 := χ1 z hzQ
      have h2 : -(σ * φ z) ≤ e := (neg_le_abs _).trans (by rw [abs_mul, hσ, one_mul]; exact hb z)
      nlinarith
    · rw [hz z hzQ, mul_zero, add_zero]; have := χ0 z; positivity
  have k1 := key 1 (by simp); have k2 := key (-1) (by simp)
  rw [abs_le]; constructor <;> linarith

/-- The functional converges along mollifications. -/
lemma Dat.cauchy (h : Dat u Ω) {f : (Fin n → ℂ) → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω) :
    ∃ l, Tendsto (fun j => dist' u (mol f j)) atTop (𝓝 l) := by
  obtain ⟨Q, hQ, hQΩ, _, ht⟩ := mol_test h.opn hf hc hs
  obtain ⟨C, hC, hb⟩ := h.bound hQ hQΩ
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun e he => ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.and (mol_conv hf hc (e := e / (2 * (C + 1) * 2))
    (by positivity)))
  refine ⟨N, fun j hj => ?_⟩
  obtain ⟨⟨t1, z1⟩, c1⟩ := hN j hj
  obtain ⟨⟨t2, z2⟩, c2⟩ := hN N le_rfl
  have e1 : dist' u (mol f j) - dist' u (mol f N) =
      dist' u (fun z => 1 * mol f j z + (-1) * mol f N z) := by
    rw [dist'_lin h.loc t1 t2]; ring
  rw [Real.dist_eq, e1]
  refine (hb _ (t1.lin t2 _ _) (fun z hz => by rw [z1 z hz, z2 z hz]; simp) (e / (2 * (C + 1)))
    (by positivity) fun z => ?_).trans_lt ?_
  · have a1 := abs_le.1 (c1 z); have a2 := abs_le.1 (c2 z)
    have : e / (2 * (C + 1)) = e / (2 * (C + 1) * 2) + e / (2 * (C + 1) * 2) := by
      field_simp; norm_num
    rw [this, abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

/-- For test functions the limit is the original value. -/
lemma Dat.tendsto_test (h : Dat u Ω) {f : (Fin n → ℂ) → ℝ} (hf : IsTest Ω f) :
    Tendsto (fun j => dist' u (mol f j)) atTop (𝓝 (dist' u f)) := by
  obtain ⟨Q, hQ, hQΩ, hfQ, ht⟩ := mol_test h.opn hf.smooth.continuous hf.compact hf.supp
  obtain ⟨C, hC, hb⟩ := h.bound hQ hQΩ
  refine Metric.tendsto_nhds.2 fun e he => ?_
  filter_upwards [ht, mol_conv hf.smooth.continuous hf.compact (e := e / (C + 1))
    (by positivity)] with j ⟨t1, z1⟩ c1
  have e1 : dist' u (mol f j) - dist' u f = dist' u (fun z => 1 * mol f j z + (-1) * f z) := by
    rw [dist'_lin h.loc t1 hf]; ring
  rw [Real.dist_eq, e1]
  refine (hb _ (t1.lin hf _ _) (fun z hz => by
    rw [z1 z hz, image_eq_zero_of_notMem_tsupport fun h' => hz (hfQ h')]; simp) (e / (C + 1))
    (by positivity) fun z => ?_).trans_lt ?_
  · rw [show 1 * mol f j z + (-1) * f z = mol f j z - f z by ring]; exact c1 z
  · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

/-- Extension by zero. -/
noncomputable def ext0 (f : Ω → ℝ) : (Fin n → ℂ) → ℝ := Function.extend Subtype.val f 0

lemma ext0_coe (f : Ω → ℝ) (x : Ω) : ext0 f x = f x := Subtype.val_injective.extend_apply _ _ _

lemma ext0_props (hΩ : IsOpen Ω) (f : C_c(Ω, ℝ)) : Continuous (ext0 f) ∧
    HasCompactSupport (ext0 f) ∧ tsupport (ext0 f) ⊆ Ω := by
  have hT : IsCompact (Subtype.val '' tsupport f) :=
    f.hasCompactSupport.isCompact.image continuous_subtype_val
  have h0 : ∀ z, z ∉ Subtype.val '' tsupport f → ext0 f z = 0 := fun z hz => by
    by_cases hzΩ : z ∈ Ω
    · have := ext0_coe f ⟨z, hzΩ⟩
      rw [this]
      exact image_eq_zero_of_notMem_tsupport fun h => hz ⟨_, h, rfl⟩
    · exact Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hzΩ (hx ▸ x.2)
  have hs : tsupport (ext0 f) ⊆ Subtype.val '' tsupport f := closure_minimal (fun z hz => by
    by_contra h'; exact hz (h0 z h')) hT.isClosed
  refine ⟨?_, HasCompactSupport.intro hT h0, hs.trans (by rintro _ ⟨x, _, rfl⟩; exact x.2)⟩
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ Ω
  · have : ContinuousAt (ext0 f ∘ Subtype.val) (⟨z, hz⟩ : Ω) := by
      have e : ext0 f ∘ Subtype.val = f := funext fun x => ext0_coe f x
      rw [e]; exact f.continuous.continuousAt
    exact (hΩ.isOpenEmbedding_subtypeVal.continuousAt_iff).1 this
  · have : ext0 f =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hT.isClosed.isOpen_compl.mem_nhds fun h => hz (by
        obtain ⟨x, _, rfl⟩ := h; exact x.2)] with w hw using h0 w hw
    exact this.continuousAt

lemma mol_lin {f g : (Fin n → ℂ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (a b : ℝ) (j : ℕ) :
    mol (fun z => a * f z + b * g z) j = fun z => a * mol f j z + b * mol g j z := by
  ext z
  set ψ := (bump (n := n) (1 / ((j : ℝ) + 1)) Nat.one_div_pos_of_nat).normed volume with hψ
  have c : Continuous ψ := ContDiffBump.continuous_normed _
  have i : ∀ h : (Fin n → ℂ) → ℝ, Continuous h → HasCompactSupport h →
      Integrable fun ξ => h ξ * ψ (z - ξ) := fun h hh hc =>
    (by fun_prop : Continuous fun ξ => h ξ * ψ (z - ξ)).integrable_of_hasCompactSupport hc.mul_right
  simp only [mol, moll]
  change ∫ ξ, (a * f ξ + b * g ξ) * ψ (z - ξ) =
    a * (∫ ξ, f ξ * ψ (z - ξ)) + b * ∫ ξ, g ξ * ψ (z - ξ)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((i f hf hfc).const_mul a) ((i g hg hgc).const_mul b)]
  congr 1; ext ξ; ring

/-- **The Riesz measure exists.** -/
theorem exists_riesz (hΩ : IsOpen Ω) (hpre : IsPreconnected Ω) (hu : PSH u Ω)
    (hne : ∃ z ∈ Ω, u z ≠ ⊥) : ∃ μ, IsRieszMeasure u Ω μ := by
  have h : Dat u Ω := ⟨hΩ, hpre, hu, hne⟩
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  choose L hL using fun f : C_c(Ω, ℝ) => h.cauchy (ext0_props hΩ f).1 (ext0_props hΩ f).2.1
    (ext0_props hΩ f).2.2
  have lin : ∀ (f g k : C_c(Ω, ℝ)) (a b : ℝ), (∀ x, k x = a * f x + b * g x) →
      L k = a * L f + b * L g := fun f g k a b hk => by
    obtain ⟨f1, f2, f3⟩ := ext0_props hΩ f
    obtain ⟨g1, g2, g3⟩ := ext0_props hΩ g
    have e : ext0 k = fun z => a * ext0 f z + b * ext0 g z := by
      ext z
      by_cases hz : z ∈ Ω
      · have := fun q : C_c(Ω, ℝ) => ext0_coe q ⟨z, hz⟩
        simp only at this
        rw [this, this, this, hk]
      · have : ∀ q : C_c(Ω, ℝ), ext0 q z = 0 := fun q =>
          Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hz (hx ▸ x.2)
        rw [this, this, this]; simp
    refine tendsto_nhds_unique (hL k) ((((hL f).const_mul a).add ((hL g).const_mul b)).congr' ?_)
    obtain ⟨_, _, _, _, t1⟩ := mol_test hΩ f1 f2 f3
    obtain ⟨_, _, _, _, t2⟩ := mol_test hΩ g1 g2 g3
    filter_upwards [t1, t2] with j t1 t2
    rw [e, mol_lin f1 g1 f2 g2, dist'_lin h.loc t1.1 t2.1]
  let Λ₀ : C_c(Ω, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g => by
        have := lin f g (f + g) 1 1 (fun x => by simp); simpa using this
      map_smul' := fun c f => by
        have := lin f f (c • f) c 0 (fun x => by simp); simpa using this }
  have pos : ∀ f : C_c(Ω, ℝ), 0 ≤ f → 0 ≤ Λ₀ f := fun f hf => by
    obtain ⟨f1, f2, f3⟩ := ext0_props hΩ f
    obtain ⟨_, _, _, _, t1⟩ := mol_test hΩ f1 f2 f3
    refine ge_of_tendsto (hL f) ?_
    filter_upwards [t1] with j t1
    refine h.pos t1.1 fun z => integral_nonneg fun ξ => ?_
    refine mul_nonneg ?_ (ContDiffBump.nonneg_normed _ _)
    by_cases hξ : ξ ∈ Ω
    · have := ext0_coe f ⟨ξ, hξ⟩
      simp only at this
      change 0 ≤ ext0 f ξ
      rw [this]; exact hf _
    · have : ext0 f ξ = 0 := Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hξ (hx ▸ x.2)
      exact this.ge
  let Λ : C_c(Ω, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λ₀ pos
  have me : MeasurableEmbedding (Subtype.val : Ω → Fin n → ℂ) :=
    MeasurableEmbedding.subtype_coe hΩ.measurableSet
  refine ⟨(RealRMK.rieszMeasure Λ).map Subtype.val, ?_, h.loc, fun Q hQ hQΩ => ?_,
    fun φ h1 h2 h3 => ?_⟩
  · exact (hu.locallyIntegrable (μ := volume) hΩ hpre hne).1
  · rw [me.map_apply]
    have : IsCompact (Subtype.val ⁻¹' Q : Set Ω) :=
      (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hQΩ)).2 hQ
    exact this.measure_lt_top
  · have hφ : IsTest Ω φ := ⟨h1, h2, h3⟩
    have hc : HasCompactSupport (φ ∘ (Subtype.val : Ω → Fin n → ℂ)) := by
      refine HasCompactSupport.intro ((Topology.IsInducing.subtypeVal.isCompact_preimage_iff
        (by simpa using h3)).2 h2.isCompact) fun x hx => ?_
      exact image_eq_zero_of_notMem_tsupport (f := φ) (x := x.1) hx
    let f : C_c(Ω, ℝ) := ⟨⟨φ ∘ Subtype.val, h1.continuous.comp continuous_subtype_val⟩, hc⟩
    have e : ext0 f = φ := by
      ext z
      by_cases hz : z ∈ Ω
      · exact ext0_coe f ⟨z, hz⟩
      · rw [image_eq_zero_of_notMem_tsupport fun h' => hz (h3 h')]
        exact Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hz (hx ▸ x.2)
    have a := hL f
    rw [e] at a
    rw [me.integral_map]
    change ∫ x, f x ∂(RealRMK.rieszMeasure Λ) = _
    rw [RealRMK.integral_rieszMeasure]
    exact tendsto_nhds_unique a (h.tendsto_test hφ)

end BerndtssonZeros
