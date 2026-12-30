import Conjectures.VolterraValues.Planar
import Conjectures.VolterraValues.Pseudo

/-!
# Several parameters

(c) ⇒ (a) of Theorem 1 for a pseudoconvex open set of a finite dimensional complex space, from
three published theorems that are hypotheses here: `HullTheorem`, `OkaWeil` and `CousinOne`.

The gluing in Step 2 of the written proof is simplified. The Cousin problem is solved for the
logarithm of the given function, and the solution on one side is corrected by a global function
that is close to it. So the open mapping theorem is not used, and the normalisation at `u = 0` is
restored at the end.
-/

open Set Metric Filter Topology

namespace VolterraValues

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### A logarithm near a compact set -/

/-- The set of all `(z, u)` for which the quotients of the values of `F` at consecutive points
`(z, i u / m)` are in the slit plane. -/
def logDom (F : E × ℂ → ℂ) (Ω : Set (E × ℂ)) (m : ℕ) : Set (E × ℂ) :=
  {p | p ∈ Ω ∧ (∀ i ∈ Finset.range m, F (p.1, (i / m : ℂ) * p.2) ≠ 0) ∧
    ∀ i ∈ Finset.range m, F (p.1, ((i + 1 : ℕ) / m : ℂ) * p.2) / F (p.1, (i / m : ℂ) * p.2) ∈
      Complex.slitPlane}

/-- A logarithm of `F` on `logDom F Ω m`. -/
noncomputable def logSum (F : E × ℂ → ℂ) (m : ℕ) (p : E × ℂ) : ℂ :=
  ∑ i ∈ Finset.range m, Complex.log (F (p.1, ((i + 1 : ℕ) / m : ℂ) * p.2) /
    F (p.1, (i / m : ℂ) * p.2))

variable {D : Set E} {F : E × ℂ → ℂ}

lemma scale_differentiableOn (hF : DifferentiableOn ℂ F (D ×ˢ univ)) (t : ℂ) :
    DifferentiableOn ℂ (fun p : E × ℂ => F (p.1, t * p.2)) (D ×ˢ univ) :=
  hF.comp (by fun_prop) fun p hp => ⟨hp.1, trivial⟩

lemma isOpen_logDom (hD : IsOpen D) (hF : DifferentiableOn ℂ F (D ×ˢ univ)) (m : ℕ) :
    IsOpen (logDom F (D ×ˢ univ) m) := by
  have hO : IsOpen (D ×ˢ (univ : Set ℂ)) := hD.prod isOpen_univ
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hp, h1, h2⟩
  have hc : ∀ t : ℂ, ContinuousAt (fun p : E × ℂ => F (p.1, t * p.2)) p := fun t =>
    (scale_differentiableOn hF t).continuousOn.continuousAt (hO.mem_nhds hp)
  refine inter_mem (hO.mem_nhds hp) (inter_mem ?_ ?_)
  · exact (eventually_all_finset _).2 fun i hi => (hc _).eventually_ne (h1 i hi)
  · exact (eventually_all_finset _).2 fun i hi => ((hc _).div (hc _) (h1 i hi)).eventually
      (Complex.isOpen_slitPlane.mem_nhds (h2 i hi))

lemma differentiableOn_logSum (hF : DifferentiableOn ℂ F (D ×ˢ univ)) (m : ℕ) :
    DifferentiableOn ℂ (logSum F m) (logDom F (D ×ˢ univ) m) := by
  refine DifferentiableOn.fun_sum fun i hi => DifferentiableOn.clog ?_ fun p hp => hp.2.2 i hi
  have hsub : logDom F (D ×ˢ univ) m ⊆ D ×ˢ univ := fun p hp => hp.1
  simp only [div_eq_mul_inv]
  exact ((scale_differentiableOn hF _).mono hsub).fun_mul
    (((scale_differentiableOn hF _).mono hsub).fun_inv fun p hp => hp.2.1 i hi)

lemma exp_logSum (hF : EntFam D F) {m : ℕ} (hm : m ≠ 0) {p : E × ℂ}
    (hp : p ∈ logDom F (D ×ˢ univ) m) : Complex.exp (logSum F m p) = F p := by
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have key : ∀ j ≤ m, Complex.exp (∑ i ∈ Finset.range j, Complex.log
      (F (p.1, ((i + 1 : ℕ) / m : ℂ) * p.2) / F (p.1, (i / m : ℂ) * p.2))) =
        F (p.1, (j / m : ℂ) * p.2) := by
    intro j
    induction j with
    | zero => intro _; simp [hF.2 p.1 hp.1.1]
    | succ j ih =>
      intro hj
      have hj' : j ∈ Finset.range m := Finset.mem_range.2 hj
      rw [Finset.sum_range_succ, Complex.exp_add, ih (by omega),
        Complex.exp_log (Complex.slitPlane_ne_zero (hp.2.2 j hj')),
        mul_div_cancel₀ _ (hp.2.1 j hj')]
  rw [logSum, key m le_rfl, div_self hm', one_mul]

/-- The logarithm exists near a compact set of discs on which `F` has no zeros. -/
lemma exists_logDom (hF : EntFam D F) {Q : Set E} (hQ : IsCompact Q)
    (hQD : Q ⊆ D) {s : ℝ} (hne : ∀ z ∈ Q, ∀ u, ‖u‖ ≤ s → F (z, u) ≠ 0) :
    ∃ m : ℕ, m ≠ 0 ∧ Q ×ˢ closedBall (0 : ℂ) s ⊆ logDom F (D ×ˢ univ) m := by
  have hC : IsCompact (Q ×ˢ closedBall (0 : ℂ) s) := hQ.prod (isCompact_closedBall _ _)
  have hcont : ContinuousOn F (Q ×ˢ closedBall (0 : ℂ) s) :=
    hF.1.continuousOn.mono fun p hp => ⟨hQD hp.1, trivial⟩
  obtain ⟨μ, hμ, hmin⟩ : ∃ μ > 0, ∀ p ∈ Q ×ˢ closedBall (0 : ℂ) s, μ ≤ ‖F p‖ := by
    rcases (Q ×ˢ closedBall (0 : ℂ) s).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun p hp => by rw [h] at hp; exact absurd hp (notMem_empty p)⟩
    · obtain ⟨p, hp, hle⟩ := hC.exists_isMinOn h hcont.norm
      exact ⟨_, norm_pos_iff.2 (hne p.1 hp.1 p.2 (mem_closedBall_zero_iff.1 hp.2)),
        fun q hq => hle hq⟩
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hC.uniformContinuousOn_of_continuous hcont) μ hμ
  obtain ⟨m', hm'⟩ := exists_nat_gt (s / δ)
  refine ⟨m' + 1, Nat.succ_ne_zero _, ?_⟩
  set m := m' + 1 with hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.succ_pos m'
  have hsm : s / m < δ := by
    rw [div_lt_iff₀ hmpos, mul_comm, ← div_lt_iff₀ hδ]
    exact hm'.trans (by exact_mod_cast Nat.lt_succ_self m')
  rintro ⟨z, u⟩ ⟨hz, hu⟩
  have hu' : ‖u‖ ≤ s := mem_closedBall_zero_iff.1 hu
  have hmem : ∀ i ≤ m, (z, (i / m : ℂ) * u) ∈ Q ×ˢ closedBall (0 : ℂ) s := fun i hi => by
    refine ⟨hz, mem_closedBall_zero_iff.2 ?_⟩
    change ‖(i / m : ℂ) * u‖ ≤ s
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have h1 : (i : ℝ) / m ≤ 1 := (div_le_one hmpos).2 (by exact_mod_cast hi)
    calc _ ≤ 1 * s := mul_le_mul h1 hu' (norm_nonneg _) zero_le_one
      _ = s := one_mul s
  have h0 : ∀ i ∈ Finset.range m, F (z, (i / m : ℂ) * u) ≠ 0 := fun i hi =>
    norm_pos_iff.1 (hμ.trans_le (hmin _ (hmem i (Finset.mem_range.1 hi).le)))
  refine ⟨⟨hQD hz, trivial⟩, h0, fun i hi => ?_⟩
  have hi' := Finset.mem_range.1 hi
  have h1 := hunif _ (hmem (i + 1) hi') _ (hmem i hi'.le) (by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, ← sub_mul]
    have : ((i + 1 : ℕ) / m - i / m : ℂ) = 1 / m := by push_cast; ring
    rw [this, norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div_mul_eq_div]
    exact (div_le_div_of_nonneg_right hu' hmpos.le).trans_lt hsm)
  have h2 : ‖F (z, ((i + 1 : ℕ) / m : ℂ) * u) / F (z, (i / m : ℂ) * u) - 1‖ < 1 := by
    rw [div_sub_one (h0 i hi), norm_div, div_lt_one (norm_pos_iff.2 (h0 i hi)), ← dist_eq_norm]
    exact h1.trans_le (hmin _ (hmem i hi'.le))
  have h3 := Complex.mem_slitPlane_of_norm_lt_one h2
  rwa [add_sub_cancel] at h3

/-! ### Convex compact sets -/

variable [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
lemma usc_bound {v : E → EReal} {Ω K : Set E} (hv : PSH v Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ M : ℝ, ∀ z ∈ K, v z ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun z hz => absurd hz (notMem_empty z)⟩
  obtain ⟨z₀, hz₀, hmax⟩ := (hv.1.mono hKΩ).exists_isMaxOn hne hK
  obtain ⟨M, hM, -⟩ := EReal.lt_iff_exists_real_btwn.1 (hv.2.1 z₀ (hKΩ hz₀))
  exact ⟨M, fun z hz => (hmax hz).trans hM.le⟩

/-- `v z + t (θ z - c)` is larger at a point with `v > -∞`, `θ > c` than on `K`, for large `t`. -/
lemma exists_large {x : EReal} (hx : x ≠ ⊥) {a c M : ℝ} (hac : c < a) :
    ∃ t > 0, ((M + t * c : ℝ) : EReal) < x + (t * a : ℝ) := by
  induction x with
  | bot => exact absurd rfl hx
  | top => exact ⟨1, one_pos, by rw [EReal.top_add_coe]; exact EReal.coe_lt_top _⟩
  | coe x =>
    refine ⟨(|M - x| + 1) / (a - c), div_pos (by positivity) (sub_pos.2 hac), ?_⟩
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
    have h1 : (|M - x| + 1) / (a - c) * (a - c) = |M - x| + 1 :=
      div_mul_cancel₀ _ (sub_pos.2 hac).ne'
    have h2 := le_abs_self (M - x)
    nlinarith

omit [FiniteDimensional ℂ E] in
/-- The convexity statements of Step 1. The compact sets `K ⊆ K'` are sublevel sets of continuous
plurisubharmonic functions `θ` and `φ`. -/
lemma convex_sets {D P : Set E} (hD : IsPseudoconvex D) (hull : HullTheoremOn (E × ℂ))
    {v : E → EReal} (hv : PSH v D) (hPv : ∀ z ∈ D, z ∈ P ↔ v z = ⊥)
    {θ φ : E → ℝ} (hθc : ContinuousOn θ D) (hθ : PSH (fun z => (θ z : EReal)) D)
    (hφ : PSH (fun z => (φ z : EReal)) D) {c c' s s' : ℝ}
    (hK : IsCompact {z | z ∈ D ∧ θ z ≤ c})
    (hKK : {z | z ∈ D ∧ θ z ≤ c} ⊆ {z | z ∈ D ∧ φ z ≤ c'}) (hss : s ≤ s')
    (hPc : IsCompact (P ∩ {z | z ∈ D ∧ φ z ≤ c'})) :
    HolConvex ({z | z ∈ D ∧ θ z ≤ c} ×ˢ closedBall (0 : ℂ) s) (D ×ˢ univ) ∧
    HolConvex ({z | z ∈ D ∧ θ z ≤ c} ×ˢ closedBall (0 : ℂ) s ∪
      (P ∩ {z | z ∈ D ∧ φ z ≤ c'}) ×ˢ closedBall (0 : ℂ) s') (D ×ˢ univ) := by
  have hO : IsOpen (D ×ˢ (univ : Set ℂ)) := hD.1.prod isOpen_univ
  have hfst : ∀ {w : E → EReal}, PSH w D → PSH (fun p : E × ℂ => w p.1) (D ×ˢ univ) := by
    intro w hw
    have h := hw.comp_affine (ContinuousLinearMap.fst ℂ E ℂ) 0
    simp only [ContinuousLinearMap.coe_fst', add_zero] at h
    exact h.mono fun p hp => hp.1
  have hu : PSH (fun p : E × ℂ => ((‖p.2‖ : ℝ) : EReal)) (D ×ˢ univ) := psh_norm hO (by fun_prop)
  have huc : ContinuousOn (fun p : E × ℂ => ‖p.2‖) (D ×ˢ univ) := by fun_prop
  have hθ' := hfst hθ
  have hθc' : ContinuousOn (fun p : E × ℂ => θ p.1) (D ×ˢ univ) :=
    hθc.comp continuousOn_fst fun p hp => hp.1
  have hXc := hK.prod (isCompact_closedBall (0 : ℂ) s)
  have hYc := hPc.prod (isCompact_closedBall (0 : ℂ) s')
  have hXD : {z | z ∈ D ∧ θ z ≤ c} ×ˢ closedBall (0 : ℂ) s ⊆ D ×ˢ univ := fun p hp =>
    ⟨hp.1.1, trivial⟩
  have hYD : (P ∩ {z | z ∈ D ∧ φ z ≤ c'}) ×ˢ closedBall (0 : ℂ) s' ⊆ D ×ˢ univ := fun p hp =>
    ⟨hp.1.2.1, trivial⟩
  constructor
  · rintro ⟨z, u⟩ ⟨⟨hz, -⟩, hzu⟩
    refine hull _ hD.prod_univ _ hXD hXc _ ⟨hz, trivial⟩ ?_
    by_cases hzK : θ z ≤ c
    · refine ⟨_, hu, fun p hp => EReal.coe_lt_coe_iff.2 ?_⟩
      have h1 : s < ‖u‖ := not_le.1 fun h => hzu ⟨⟨hz, hzK⟩, mem_closedBall_zero_iff.2 h⟩
      exact (mem_closedBall_zero_iff.1 hp.2).trans_lt h1
    · exact ⟨_, hθ', fun p hp => EReal.coe_lt_coe_iff.2 (hp.1.2.trans_lt (not_le.1 hzK))⟩
  · rintro ⟨z, u⟩ ⟨⟨hz, -⟩, hzu⟩
    refine hull _ hD.prod_univ _ (union_subset hXD hYD) (hXc.union hYc) _ ⟨hz, trivial⟩ ?_
    by_cases hzP : z ∈ P
    · by_cases hzK : φ z ≤ c'
      · have h1 : s' < ‖u‖ := not_le.1 fun h =>
          hzu (Or.inr ⟨⟨hzP, hz, hzK⟩, mem_closedBall_zero_iff.2 h⟩)
        refine ⟨_, hu, fun p hp => EReal.coe_lt_coe_iff.2 ?_⟩
        rcases hp with hp | hp
        · exact ((mem_closedBall_zero_iff.1 hp.2).trans hss).trans_lt h1
        · exact (mem_closedBall_zero_iff.1 hp.2).trans_lt h1
      · refine ⟨_, hfst hφ, fun p hp => EReal.coe_lt_coe_iff.2 ?_⟩
        rcases hp with hp | hp
        · exact (hKK hp.1).2.trans_lt (not_le.1 hzK)
        · exact hp.1.2.2.trans_lt (not_le.1 hzK)
    · have hvz : v z ≠ ⊥ := fun h => hzP ((hPv z hz).2 h)
      obtain ⟨M, hM⟩ := usc_bound hv hK fun z hz => hz.1
      -- the two cases differ only in the second summand
      have hgen : ∀ (g : E × ℂ → ℝ) (c₀ : ℝ), PSH (fun p => (g p : EReal)) (D ×ˢ univ) →
          ContinuousOn g (D ×ˢ univ) → c₀ < g (z, u) →
          (∀ p ∈ {z | z ∈ D ∧ θ z ≤ c} ×ˢ closedBall (0 : ℂ) s, g p ≤ c₀) →
          ∃ ψ : E × ℂ → EReal, PSH ψ (D ×ˢ univ) ∧
            ∀ p ∈ {z | z ∈ D ∧ θ z ≤ c} ×ˢ closedBall (0 : ℂ) s ∪
              (P ∩ {z | z ∈ D ∧ φ z ≤ c'}) ×ˢ closedBall (0 : ℂ) s', ψ p < ψ (z, u) := by
        intro g c₀ hg hgc hgz hgX
        obtain ⟨t, ht, hlt⟩ := exists_large (M := M) hvz hgz
        refine ⟨fun p => v p.1 + ((t * g p : ℝ) : EReal), (hfst hv).add_continuous
          (psh_mul_real hg ht) (continuousOn_const.mul hgc), fun p hp => lt_of_le_of_lt ?_ hlt⟩
        beta_reduce
        rcases hp with hp | hp
        · rw [EReal.coe_add]
          exact add_le_add (hM p.1 hp.1) (EReal.coe_le_coe_iff.2
            (mul_le_mul_of_nonneg_left (hgX p hp) ht.le))
        · rw [(hPv p.1 hp.1.2.1).1 hp.1.1, EReal.bot_add]
          exact bot_le
      by_cases hzK : θ z ≤ c
      · have h1 : s < ‖u‖ := not_le.1 fun h =>
          hzu (Or.inl ⟨⟨hz, hzK⟩, mem_closedBall_zero_iff.2 h⟩)
        exact hgen (fun p => ‖p.2‖) s hu huc h1 fun p hp => mem_closedBall_zero_iff.1 hp.2
      · exact hgen (fun p => θ p.1) c hθ' hθc' (not_le.1 hzK) fun p hp => hp.1.2

/-! ### The gluing -/

omit [FiniteDimensional ℂ E] in
/-- Steps 2 and 3 of the written proof: a function without zeros on the smaller product
`(Q ∩ K) × {|u| ≤ s}` is approximated on `K × {|u| ≤ s}` by one without zeros on
`Q × {|u| ≤ s'}`. -/
lemma glue {D K Q : Set E} (hD : IsPseudoconvex D) (oka : OkaWeilOn (E × ℂ))
    (cousin : CousinOneOn (E × ℂ)) (hK : IsCompact K) (hKne : K.Nonempty) (hKD : K ⊆ D)
    (hQ : IsCompact Q) (hQD : Q ⊆ D) {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s')
    (hX : HolConvex (K ×ˢ closedBall (0 : ℂ) s) (D ×ˢ univ))
    (hXY : HolConvex (K ×ˢ closedBall (0 : ℂ) s ∪ Q ×ˢ closedBall (0 : ℂ) s') (D ×ˢ univ))
    {F : E × ℂ → ℂ} (hF : EntFam D F) (hne : ∀ z ∈ Q ∩ K, ∀ u, ‖u‖ ≤ s → F (z, u) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F', EntFam D F' ∧ (∀ z ∈ K, ∀ u, ‖u‖ ≤ s → ‖F' (z, u) - F (z, u)‖ ≤ ε) ∧
      ∀ z ∈ Q, ∀ u, ‖u‖ ≤ s' → F' (z, u) ≠ 0 := by
  have hs' : 0 < s' := hs.trans_le hss
  have hΩ := hD.prod_univ
  set X := K ×ˢ closedBall (0 : ℂ) s with hXdef
  set Y := Q ×ˢ closedBall (0 : ℂ) s' with hYdef
  have hXc : IsCompact X := hK.prod (isCompact_closedBall _ _)
  have hYc : IsCompact Y := hQ.prod (isCompact_closedBall _ _)
  have hXD : X ⊆ D ×ˢ univ := fun p hp => ⟨hKD hp.1, trivial⟩
  have hYD : Y ⊆ D ×ˢ univ := fun p hp => ⟨hQD hp.1, trivial⟩
  have hXne : X.Nonempty := hKne.prod ⟨0, mem_closedBall_self hs.le⟩
  -- the logarithm
  obtain ⟨m, hm, hlog⟩ := exists_logDom hF (hQ.inter hK) (inter_subset_left.trans hQD) hne
  set ω := logDom F (D ×ˢ univ) m with hω
  have hωo : IsOpen ω := isOpen_logDom hD.1 hF.1 m
  have hdisj : Disjoint (X \ ω) (Y \ ω) := by
    rw [Set.disjoint_left]
    rintro p ⟨hp, hpω⟩ ⟨hp', -⟩
    exact hpω (hlog ⟨⟨hp'.1, hp.1⟩, hp.2⟩)
  obtain ⟨O₁, O₂, hO₁, hO₂, hXO, hYO, hOO⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hXc.diff hωo) (hYc.diff hωo) hdisj
  -- the pseudoconvex neighbourhood
  obtain ⟨W, hW, hEW, hWω, hWΩ⟩ := exists_pseudoconvex_nhd hΩ (hXc.union hYc)
    (hXne.mono subset_union_left) (union_subset hXD hYD) hXY
    ((hO₁.union hO₂).union hωo) (union_subset (fun p hp => by
      by_cases h : p ∈ ω
      · exact Or.inr h
      · exact Or.inl (Or.inl (hXO ⟨hp, h⟩))) fun p hp => by
      by_cases h : p ∈ ω
      · exact Or.inr h
      · exact Or.inl (Or.inr (hYO ⟨hp, h⟩)))
  set A := W ∩ (O₁ ∪ ω) with hA
  set B := W ∩ (O₂ ∪ ω) with hB
  have hAo : IsOpen A := hW.1.inter (hO₁.union hωo)
  have hBo : IsOpen B := hW.1.inter (hO₂.union hωo)
  have hAB : A ∪ B = W := by
    ext p
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases hWω h with (h1 | h1) | h1
      · exact Or.inl ⟨h, Or.inl h1⟩
      · exact Or.inr ⟨h, Or.inl h1⟩
      · exact Or.inl ⟨h, Or.inr h1⟩
  have hABω : A ∩ B ⊆ ω := by
    rintro p ⟨⟨-, h1 | h1⟩, ⟨-, h2 | h2⟩⟩
    · exact absurd h2 (Set.disjoint_left.1 hOO h1)
    · exact h2
    · exact h1
    · exact h1
  have hXA : X ⊆ A := fun p hp => ⟨hEW (Or.inl hp), by
    by_cases h : p ∈ ω
    · exact Or.inr h
    · exact Or.inl (hXO ⟨hp, h⟩)⟩
  have hYB : Y ⊆ B := fun p hp => ⟨hEW (Or.inr hp), by
    by_cases h : p ∈ ω
    · exact Or.inr h
    · exact Or.inl (hYO ⟨hp, h⟩)⟩
  -- the Cousin problem
  obtain ⟨a, b, ha, hb, hab⟩ := cousin A B hAo hBo (hAB ▸ hW) (logSum F m)
    ((differentiableOn_logSum hF.1 m).mono hABω)
  obtain ⟨M, hM⟩ := hXc.exists_bound_of_continuousOn (hF.1.continuousOn.mono hXD)
  have hη : ∃ η > 0, ∀ w : ℂ, ‖w‖ ≤ 2 * η → |M| * ‖Complex.exp w - 1‖ ≤ ε / 2 := by
    have h1 : Tendsto (fun w : ℂ => |M| * ‖Complex.exp w - 1‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun w : ℂ => |M| * ‖Complex.exp w - 1‖ := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually_le_const (half_pos hε))
    exact ⟨δ / 4, by positivity, fun w hw => h2 (by rw [dist_zero_right]; linarith)⟩
  obtain ⟨η, hη, hηM⟩ := hη
  obtain ⟨a', ha', haa⟩ := oka _ hΩ X hXD hXc hX A a hAo hXA ha η hη
  -- the glued function
  classical
  set G : E × ℂ → ℂ := fun p =>
    if p ∈ A then F p * Complex.exp (a p - a' p) else Complex.exp (b p - a' p) with hG
  have hGA : ∀ p ∈ A, G p = F p * Complex.exp (a p - a' p) := fun p hp => ite_eq_left hp
  have hGB : ∀ p ∈ B, G p = Complex.exp (b p - a' p) := by
    intro p hp
    by_cases h : p ∈ A
    · rw [hGA p h, ← exp_logSum hF hm (hABω ⟨h, hp⟩), ← Complex.exp_add, hab p ⟨h, hp⟩]
      congr 1; ring
    · exact ite_eq_right h
  have hGd : DifferentiableOn ℂ G W := by
    intro p hp
    rw [← hAB] at hp
    refine DifferentiableAt.differentiableWithinAt ?_
    have ha'p : DifferentiableAt ℂ a' p := (ha' p (hWΩ (hAB ▸ hp))).differentiableAt
      (hΩ.1.mem_nhds (hWΩ (hAB ▸ hp)))
    rcases hp with hp | hp
    · have h1 : DifferentiableAt ℂ (fun p => F p * Complex.exp (a p - a' p)) p :=
        ((hF.1 p (hWΩ hp.1)).differentiableAt (hΩ.1.mem_nhds (hWΩ hp.1))).fun_mul
          (((ha p hp).differentiableAt (hAo.mem_nhds hp)).fun_sub ha'p).cexp
      exact h1.congr_of_eventuallyEq (eventually_of_mem (hAo.mem_nhds hp) hGA)
    · have h1 : DifferentiableAt ℂ (fun p => Complex.exp (b p - a' p)) p :=
        (((hb p hp).differentiableAt (hBo.mem_nhds hp)).fun_sub ha'p).cexp
      exact h1.congr_of_eventuallyEq (eventually_of_mem (hBo.mem_nhds hp) hGB)
  -- the normalisation at `u = 0`
  have hz0 : Continuous fun p : E × ℂ => (p.1, (0 : ℂ)) := by fun_prop
  set W' : Set (E × ℂ) := W ∩ (fun p => (p.1, (0 : ℂ))) ⁻¹' W with hW'
  have hW'o : IsOpen W' := hW.1.inter (hW.1.preimage hz0)
  have hG0 : ∀ p ∈ W', G (p.1, 0) ≠ 0 := by
    rintro p ⟨-, hp⟩
    have hp' : (p.1, (0 : ℂ)) ∈ W := hp
    have hpD : p.1 ∈ D := (hWΩ hp').1
    rw [← hAB] at hp'
    rcases hp' with h | h
    · rw [hGA _ h, hF.2 _ hpD, one_mul]; exact Complex.exp_ne_zero _
    · rw [hGB _ h]; exact Complex.exp_ne_zero _
  have hEW' : X ∪ Y ⊆ W' := by
    rintro p (hp | hp)
    · exact ⟨hEW (Or.inl hp), hEW (Or.inl ⟨hp.1, mem_closedBall_self hs.le⟩)⟩
    · exact ⟨hEW (Or.inr hp), hEW (Or.inr ⟨hp.1, mem_closedBall_self hs'.le⟩)⟩
  set G' : E × ℂ → ℂ := fun p => G p / G (p.1, 0) with hG'
  have hG'd : DifferentiableOn ℂ G' W' := by
    have h1 : DifferentiableOn ℂ (fun p : E × ℂ => G (p.1, 0)) W' :=
      hGd.comp (by fun_prop) fun p hp => hp.2
    simp only [hG', div_eq_mul_inv]
    exact (hGd.mono inter_subset_left).fun_mul (h1.fun_inv hG0)
  have hG'X : ∀ p ∈ X, ‖G' p - F p‖ ≤ ε / 2 := by
    intro p hp
    have hp0 : (p.1, (0 : ℂ)) ∈ X := ⟨hp.1, mem_closedBall_self hs.le⟩
    have h1 : G' p = F p * Complex.exp ((a p - a' p) - (a (p.1, 0) - a' (p.1, 0))) := by
      simp only [hG']
      rw [hGA p (hXA hp), hGA _ (hXA hp0), hF.2 _ (hKD hp.1), one_mul, Complex.exp_sub (a p - a' p),
        mul_div_assoc]
    have h2 : ‖(a p - a' p) - (a (p.1, 0) - a' (p.1, 0))‖ ≤ 2 * η := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_sub_rev (a p), norm_sub_rev (a (p.1, 0))]
      linarith [haa p hp, haa _ hp0]
    rw [h1, ← mul_sub_one, norm_mul]
    exact (mul_le_mul_of_nonneg_right ((hM p hp).trans (le_abs_self M)) (norm_nonneg _)).trans
      (hηM _ h2)
  have hG'Y : ∀ p ∈ Y, G' p ≠ 0 := fun p hp => div_ne_zero
    (by rw [hGB p (hYB hp)]; exact Complex.exp_ne_zero _) (hG0 p (hEW' (Or.inr hp)))
  obtain ⟨μ, hμ, hmin⟩ : ∃ μ > 0, ∀ p ∈ Y, μ ≤ ‖G' p‖ := by
    rcases Y.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun p hp => by rw [h] at hp; exact absurd hp (notMem_empty p)⟩
    · obtain ⟨p, hp, hle⟩ := hYc.exists_isMinOn h
        (hG'd.continuousOn.mono (subset_union_right.trans hEW')).norm
      exact ⟨_, norm_pos_iff.2 (hG'Y p hp), fun q hq => hle hq⟩
  -- the global approximation
  obtain ⟨T, hT, hTG⟩ := oka _ hΩ (X ∪ Y) (union_subset hXD hYD) (hXc.union hYc) hXY W' G' hW'o hEW'
    hG'd (min (ε / 4) (μ / 4)) (by positivity)
  have hzero : ∀ p ∈ X ∪ Y, (p.1, (0 : ℂ)) ∈ X ∪ Y := by
    rintro p (hp | hp)
    · exact Or.inl ⟨hp.1, mem_closedBall_self hs.le⟩
    · exact Or.inr ⟨hp.1, mem_closedBall_self hs'.le⟩
  have hclose : ∀ p ∈ X ∪ Y, ‖(T p - T (p.1, 0) + 1) - G' p‖ ≤ 2 * min (ε / 4) (μ / 4) := by
    intro p hp
    have h1 : G' (p.1, 0) = 1 := div_self (hG0 p (hEW' hp))
    have h2 := hTG _ (hzero p hp)
    rw [h1] at h2
    calc _ = ‖(T p - G' p) - (T (p.1, 0) - 1)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith [hTG p hp])
  refine ⟨fun p => T p - T (p.1, 0) + 1, ⟨?_, fun z _ => by simp⟩, fun z hz u hu => ?_,
    fun z hz u hu h0 => ?_⟩
  · refine DifferentiableOn.add_const _ (hT.fun_sub ?_)
    exact hT.comp (by fun_prop) fun p hp => ⟨hp.1, trivial⟩
  · have hp : (z, u) ∈ X := ⟨hz, mem_closedBall_zero_iff.2 hu⟩
    have h1 := hclose _ (Or.inl hp)
    have h2 := hG'X _ hp
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (G' (z, u)) _
      _ ≤ ε := by linarith [min_le_left (ε / 4) (μ / 4)]
  · have hp : (z, u) ∈ Y := ⟨hz, mem_closedBall_zero_iff.2 hu⟩
    have h1 := hclose _ (Or.inr hp)
    have h0' : T (z, u) - T (z, 0) + 1 = 0 := h0
    rw [h0', zero_sub, norm_neg] at h1
    linarith [hmin _ hp, min_le_right (ε / 4) (μ / 4)]

/-- **Proposition 5** for the space `E × ℂ`, from the three published theorems. -/
theorem prop5_of {D P : Set E} (hull : HullTheoremOn (E × ℂ)) (oka : OkaWeilOn (E × ℂ))
    (cousin : CousinOneOn (E × ℂ)) (hD : IsPseudoconvex D) (hPD : P ⊆ D) (hcl : IsOpen (D \ P))
    {v : E → EReal} (hv : PSH v D) (hPv : P = {z | z ∈ D ∧ v z = ⊥}) {z₁ : E} (hz₁ : z₁ ∈ D \ P) :
    ∃ F, EntFam D F ∧ (∀ z ∈ P, ∀ u, F (z, u) ≠ 0) ∧ ∃ u, F (z₁, u) = 0 := by
  obtain ⟨hDo, φ, hφc, hφ, hφK⟩ := id hD
  have hPv' : ∀ z ∈ D, z ∈ P ↔ v z = ⊥ := fun z hz => by rw [hPv]; exact and_iff_right hz
  -- the exhaustion
  let θ : ℕ → E → ℝ := fun n => match n with
    | 0 => fun z => ‖z - z₁‖
    | _ + 1 => φ
  let r : ℕ → ℝ := fun n => match n with
    | 0 => 0
    | n + 1 => φ z₁ + n
  let A : ℕ → Set E := fun n => {z | z ∈ D ∧ θ n z ≤ r n}
  have hθc : ∀ n, ContinuousOn (θ n) D := fun n => by
    rcases n with _ | n
    · exact (by fun_prop : Continuous fun z => ‖z - z₁‖).continuousOn
    · exact hφc
  have hθ : ∀ n, PSH (fun z => (θ n z : EReal)) D := fun n => by
    rcases n with _ | n
    · exact psh_norm hDo (by fun_prop : DifferentiableOn ℂ (fun z => z - z₁) D)
    · exact hφ
  have hA0 : A 0 = {z₁} := by
    ext z
    constructor
    · rintro ⟨-, h⟩
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
    · rintro rfl
      exact ⟨hz₁.1, by change ‖z - z‖ ≤ 0; simp⟩
  have hz₁A : ∀ n, z₁ ∈ A n := fun n => by
    rcases n with _ | n
    · rw [hA0]; exact mem_singleton _
    · exact ⟨hz₁.1, by change φ z₁ ≤ φ z₁ + n; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  have hA : Monotone A := monotone_nat_of_le_succ fun n => by
    rcases n with _ | n
    · rw [hA0]; exact singleton_subset_iff.2 (hz₁A 1)
    · refine fun z hz => ⟨hz.1, hz.2.trans ?_⟩
      change φ z₁ + n ≤ φ z₁ + (n + 1 : ℕ)
      push_cast; linarith
  have hAc : ∀ n, IsCompact (A n) := fun n => by
    rcases n with _ | n
    · rw [hA0]; exact isCompact_singleton
    · exact hφK _
  have hAD : ∀ n, A n ⊆ D := fun n z hz => hz.1
  have hAcov : ∀ z ∈ D, ∃ n, A n ∈ 𝓝 z := fun z hz => by
    obtain ⟨n, hn⟩ := exists_nat_gt (φ z - φ z₁)
    refine ⟨n + 1, mem_of_superset ((hφc.isOpen_inter_preimage hDo isOpen_Iio).mem_nhds
      ⟨hz, (by linarith : φ z < φ z₁ + n)⟩) fun w hw => ⟨hw.1, le_of_lt hw.2⟩⟩
  have hPA : ∀ n, IsCompact (P ∩ A n) := fun n => by
    have : P ∩ A n = A n \ (D \ P) := by
      ext z
      constructor
      · exact fun h => ⟨h.2, fun h' => h'.2 h.1⟩
      · exact fun h => ⟨by_contra fun h' => h.2 ⟨hAD n h.1, h'⟩, h.1⟩
    rw [this]
    exact (hAc n).diff hcl
  -- the construction
  let Good : ℕ → (E × ℂ → ℂ) → Prop := fun n F => EntFam D F ∧
    ∀ z ∈ P ∩ A n, ∀ u : ℂ, ‖u‖ ≤ n + 2 → F (z, u) ≠ 0
  have hstep : ∀ n F, Good n F → ∃ F', Good (n + 1) F' ∧ ∀ z ∈ A n, ∀ u : ℂ, ‖u‖ ≤ n + 2 →
      ‖F' (z, u) - F (z, u)‖ ≤ 1 / 8 * (1 / 2) ^ n := by
    rintro n F ⟨hF, hne⟩
    have hss : (n : ℝ) + 2 ≤ ((n + 1 : ℕ) : ℝ) + 2 := by push_cast; linarith
    obtain ⟨hX, hXY⟩ := convex_sets hD hull hv hPv' (hθc n) (hθ n) hφ (hAc n)
      (hA (Nat.le_succ n)) hss (hPA (n + 1))
    obtain ⟨F', hF', h1, h2⟩ := glue hD oka cousin (hAc n) ⟨z₁, hz₁A n⟩ (hAD n) (hPA (n + 1))
      (inter_subset_left.trans hPD) (by positivity) hss hX hXY hF
      (fun z hz => hne z ⟨hz.1.1, hz.2⟩) (by positivity : (0 : ℝ) < 1 / 8 * (1 / 2) ^ n)
    exact ⟨F', ⟨hF', h2⟩, h1⟩
  have hG₀ : Good 0 fun p => 1 - p.2 := ⟨⟨by fun_prop, fun z _ => by simp⟩, fun z hz =>
    absurd hz.1 (by rw [hA0] at hz; rw [mem_singleton_iff.1 hz.2]; exact hz₁.2)⟩
  let S : ℕ → Type _ := fun n => {F // Good n F}
  let seq : ∀ n, S n := fun n => Nat.rec (motive := S) ⟨_, hG₀⟩
    (fun n F => ⟨(hstep n F.1 F.2).choose, (hstep n F.1 F.2).choose_spec.1⟩) n
  have hseq : ∀ n, ∀ z ∈ A n, ∀ u : ℂ, ‖u‖ ≤ n + 2 →
      ‖(seq (n + 1)).1 (z, u) - (seq n).1 (z, u)‖ ≤ 1 / 8 * (1 / 2) ^ n := fun n =>
    (hstep n (seq n).1 (seq n).2).choose_spec.2
  exact exists_limit_zero_free hDo hPD hA hz₁A hz₁.1 hAcov (f := fun n => (seq n).1)
    (fun n => (seq n).2.1) (fun u => rfl) (fun n z hz u hu => (seq n).2.2 z hz u hu) hseq

/-- **(c) ⇒ (a) of Theorem 1** for a pseudoconvex open set of a finite dimensional complex space,
from the three published theorems, with infinitely many zeros outside `P`. -/
theorem exists_function_of (hull : HullTheorem) (oka : OkaWeil) (cousin : CousinOne)
    {D P : Set E} (hD : IsPseudoconvex D) (hPD : P ⊆ D) (hcl : IsOpen (D \ P)) {v : E → EReal}
    (hv : PSH v D) (hPv : P = {z | z ∈ D ∧ v z = ⊥}) :
    ∃ F, EntFam D F ∧ (∀ z ∈ P, ∀ u, F (z, u) ≠ 0) ∧ ∀ z ∈ D \ P, {u | F (z, u) = 0}.Infinite :=
  exists_product hD.1 hcl (fun _ hz => prop5_of ((hull _).equiv (coords _)) ((oka _).equiv (coords _))
    ((cousin _).equiv (coords _)) hD hPD hcl hv hPv hz) hPD

end VolterraValues
