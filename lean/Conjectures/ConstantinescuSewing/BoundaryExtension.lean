import Conjectures.ConstantinescuSewing.BoundaryLocal
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The boundary extension of a conformal map

This is Carathéodory's theorem for the domains in `CutDomain`. The boundary of such a domain is an
analytic arc outside a countable set of points, and this allows a short proof: the limits of the
conformal map exist because its cluster sets are connected and, off the arcs, countable. The
extension is injective because a boundary value at a regular point is taken only once.
-/

open Set Filter Topology Metric Complex

namespace ConstantinescuSewing

/-- A bounded coordinate on the closed right half-plane, with value `0` at `∞`. -/
noncomputable def J (w : ℂ) : ℂ := (w + 1)⁻¹

/-- The boundary curve in the bounded coordinate, closed up by the point at `∞`. -/
noncomputable def shat (σ : ℝ → ℂ) (t : OnePoint ℝ) : ℂ := OnePoint.elim t 0 (fun τ => J (σ τ))

@[simp] lemma shat_infty (σ : ℝ → ℂ) : shat σ OnePoint.infty = 0 := rfl
@[simp] lemma shat_coe (σ : ℝ → ℂ) (τ : ℝ) : shat σ (τ : OnePoint ℝ) = J (σ τ) := rfl

lemma J_ne {w : ℂ} (hw : 0 ≤ w.re) : w + 1 ≠ 0 := by
  intro h
  have := congrArg re h
  simp at this; linarith

lemma J_ne_zero {w : ℂ} (hw : 0 ≤ w.re) : J w ≠ 0 := inv_ne_zero (J_ne hw)

lemma J_inv {w : ℂ} : (J w)⁻¹ - 1 = w := by simp [J]

lemma J_inj {w z : ℂ} (h : J w = J z) : w = z := by rw [← J_inv (w := w), h, J_inv]

lemma J_norm {w : ℂ} (hw : 0 ≤ w.re) : ‖J w‖ ≤ 1 := by
  rw [J, norm_inv]
  refine inv_le_one_of_one_le₀ ?_
  have := (le_abs_self _).trans (abs_re_le_norm (w + 1))
  simp at this; linarith

lemma J_cont {w : ℂ} (hw : 0 ≤ w.re) : ContinuousAt J w :=
  ContinuousAt.inv₀ (by fun_prop) (J_ne hw)

lemma J_tendsto : Tendsto J (cocompact ℂ) (𝓝 0) := by
  have h1 : Tendsto (fun w : ℂ => w + 1) (cocompact ℂ) (cocompact ℂ) :=
    (Homeomorph.addRight (1 : ℂ)).isClosedEmbedding.tendsto_cocompact
  rw [← Metric.cobounded_eq_cocompact] at h1 ⊢
  exact tendsto_inv₀_cobounded.comp h1

variable {D : Set ℂ} {σ : ℝ → ℂ} {Q : Set ℝ} {f g : ℂ → ℂ}

lemma CutDomain.mem_closure (h : CutDomain D σ Q) (τ : ℝ) : σ τ ∈ closure D := by
  have h1 : ∀ τ ∈ Qᶜ, σ τ ∈ closure D := by
    intro τ hτ
    obtain ⟨r, hr, χ, hd, -, h3, h4, -⟩ := h.regular τ hτ
    have hm := mem_ball_self (x := (τ : ℂ)) hr
    have ht : Tendsto (fun y : ℝ => χ (τ + y * I)) (𝓝[>] 0) (𝓝 (σ τ)) := by
      rw [← h3 τ hm]
      refine (hd.continuousOn.continuousAt (isOpen_ball.mem_nhds hm)).tendsto.comp ?_
      have : Tendsto (fun y : ℝ => (τ + y * I : ℂ)) (𝓝 0) (𝓝 (τ + (0 : ℝ) * I)) :=
        Continuous.tendsto (by fun_prop) 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with y hy
    refine h4 _ ?_ (by simpa using hy.1)
    rw [mem_ball, dist_eq_norm]
    simpa [abs_of_pos hy.1] using hy.2
  have hd : Dense Qᶜ := h.countable.dense_compl ℝ
  have h2 : IsClosed {τ | σ τ ∈ closure D} := isClosed_closure.preimage h.cont
  exact (h2.closure_subset_iff.2 h1) (hd τ)

lemma CutDomain.re_closure (h : CutDomain D σ Q) {z : ℂ} (hz : z ∈ closure D) : 0 ≤ z.re :=
  (closure_minimal (fun w hw => (h.re_pos w hw).le)
    (isClosed_le continuous_const continuous_re) : closure D ⊆ {w | 0 ≤ w.re}) hz

lemma CutDomain.re_nonneg (h : CutDomain D σ Q) (τ : ℝ) : 0 ≤ (σ τ).re :=
  h.re_closure (h.mem_closure τ)

lemma CutDomain.shat_cont (h : CutDomain D σ Q) : Continuous (shat σ) := by
  rw [continuous_iff_continuousAt]
  intro t
  induction t using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact]
    exact J_tendsto.comp h.tendsto
  | coe τ =>
    rw [OnePoint.continuousAt_coe]
    exact (J_cont (h.re_nonneg τ)).comp h.cont.continuousAt

lemma CutDomain.shat_inj (h : CutDomain D σ Q) : Function.Injective (shat σ) := by
  intro s t hst
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => rfl
    | coe τ => exact absurd hst.symm (J_ne_zero (h.re_nonneg τ))
  | coe τ =>
    induction t using OnePoint.rec with
    | infty => exact absurd hst (J_ne_zero (h.re_nonneg τ))
    | coe τ' => rw [h.inj (J_inj hst)]

section Cluster

/-- Cluster values of the inverse map at a point of the circle. -/
lemma CutDomain.cluster (h : CutDomain D σ Q) (m : DiscMap D f g) {e c : ℂ} (he : ‖e‖ = 1)
    (hc : MapClusterPt c (𝓝[ball 0 1] e) (fun y => J (g y))) :
    c = 0 ∨ ∃ τ, c = J (σ τ) ∧ ∀ δ χ G, LocalData D σ f g τ δ χ G → e = exp (I * G τ) := by
  rw [mapClusterPt_iff_ultrafilter] at hc
  obtain ⟨U, hU, hUc⟩ := hc
  by_cases hc0 : c = 0
  · exact Or.inl hc0
  right
  have hUb : ∀ᶠ y in (U : Filter ℂ), y ∈ ball (0 : ℂ) 1 := hU self_mem_nhdsWithin
  have hUe : Tendsto id (U : Filter ℂ) (𝓝 e) := hU.trans nhdsWithin_le_nhds
  have hg : Tendsto g U (𝓝 (c⁻¹ - 1)) :=
    ((hUc.inv₀ hc0).sub_const 1).congr fun y => J_inv
  have hgD : Tendsto g U (𝓝[D] (c⁻¹ - 1)) :=
    tendsto_nhdsWithin_iff.2 ⟨hg, hUb.mono fun y hy => m.mg hy⟩
  have hfg : ∀ᶠ y in (U : Filter ℂ), f (g y) = y := hUb.mono fun y hy => m.fg y hy
  rcases h.closure_subset (mem_closure_of_tendsto hg (hUb.mono fun y hy => m.mg hy)) with hp | ⟨τ, hτ⟩
  · exfalso
    have h1 := (m.df.continuousOn _ hp).tendsto.comp hgD
    have h2 := tendsto_nhds_unique (h1.congr' hfg) hUe
    have h3 := m.mf hp
    rw [h2, mem_ball_zero_iff, he] at h3
    exact lt_irrefl _ h3
  · refine ⟨τ, by rw [hτ, J, sub_add_cancel, inv_inv], fun δ χ G hl => ?_⟩
    rw [← hτ] at hgD
    exact (tendsto_nhds_unique ((hl.tendsto_f.comp hgD).congr' hfg) hUe).symm

lemma neBot_ball {e : ℂ} (he : ‖e‖ ≤ 1) : (𝓝[ball (0 : ℂ) 1] e).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]
  simpa using he

/-- The inverse map has a limit at each point of the circle. -/
lemma CutDomain.exists_limit (h : CutDomain D σ Q) (m : DiscMap D f g) {e : ℂ} (he : ‖e‖ = 1) :
    ∃ c, Tendsto (fun y => J (g y)) (𝓝[ball 0 1] e) (𝓝 c) := by
  have := neBot_ball he.le
  have hJg : ∀ y ∈ ball (0 : ℂ) 1, ‖J (g y)‖ ≤ 1 := fun y hy => J_norm (h.re_pos _ (m.mg hy)).le
  have hmem : ∀ᶠ y in 𝓝[ball 0 1] e, J (g y) ∈ closedBall (0 : ℂ) 1 := by
    filter_upwards [self_mem_nhdsWithin] with y hy using by simpa using hJg y hy
  obtain ⟨c₁, -, hc₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_mapClusterPt_of_frequently
    hmem.frequently
  refine ⟨c₁, (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt hmem ?_⟩
  intro c₂ _ hc₂
  by_contra hne
  -- a regular value determines the limit
  by_cases hreg : ∃ τ δ χ G, LocalData D σ f g τ δ χ G ∧ e = exp (I * G τ)
  · obtain ⟨τ, δ, χ, G, hl, rfl⟩ := hreg
    have hlim : Tendsto (fun y => J (g y)) (𝓝[ball 0 1] (exp (I * G τ))) (𝓝 (J (σ τ))) :=
      (J_cont (h.re_nonneg τ)).tendsto.comp hl.tendsto_g
    have h1 : ∀ c, MapClusterPt c (𝓝[ball 0 1] (exp (I * G τ))) (fun y => J (g y)) →
        c = J (σ τ) := by
      intro c hc
      obtain ⟨U, hU, hUc⟩ := mapClusterPt_iff_ultrafilter.1 hc
      exact tendsto_nhds_unique hUc (hlim.mono_left hU)
    exact hne ((h1 _ hc₂).trans (h1 _ hc₁).symm)
  push Not at hreg
  -- all cluster values lie in a countable set
  set P : Set ℂ := insert 0 ((fun τ => J (σ τ)) '' Q)
  have hP : P.Countable := (h.countable.image _).insert 0
  have hcl : ∀ c, MapClusterPt c (𝓝[ball 0 1] e) (fun y => J (g y)) → c ∈ P := by
    intro c hc
    rcases h.cluster m he hc with rfl | ⟨τ, rfl, hτ⟩
    · exact mem_insert _ _
    · refine mem_insert_of_mem _ ⟨τ, ?_, rfl⟩
      by_contra hτQ
      obtain ⟨δ, χ, G, hl⟩ := (h.regular τ hτQ).localData h.notMem m
      exact hreg τ δ χ G hl (hτ δ χ G hl)
  have hd : 0 < dist c₂ c₁ := dist_pos.2 hne
  obtain ⟨r, hr, hrP⟩ : ∃ r ∈ Ioo 0 (dist c₂ c₁), r ∉ (fun p => dist p c₁) '' P := by
    by_contra hcon
    push Not at hcon
    have h1 : (Ioo 0 (dist c₂ c₁)).Countable := (hP.image _).mono hcon
    exact absurd h1 (by
      rw [← Cardinal.le_aleph0_iff_set_countable, not_le, Cardinal.mk_Ioo_real hd]
      exact Cardinal.aleph0_lt_continuum)
  have hfreq : ∃ᶠ y in 𝓝[ball 0 1] e, J (g y) ∈ sphere c₁ r := by
    rw [(nhdsWithin_hasBasis nhds_basis_ball _).frequently_iff]
    intro ε hε
    have hU : ball e ε ∩ ball 0 1 ∈ 𝓝[ball 0 1] e :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds e hε)) self_mem_nhdsWithin
    have a1 : ∃ y ∈ ball e ε ∩ ball 0 1, dist (J (g y)) c₁ < r := by
      have h1 := hc₁.frequently (ball_mem_nhds c₁ hr.1)
      obtain ⟨y, hy, hy2⟩ := (h1.and_eventually hU).exists
      exact ⟨y, hy2, hy⟩
    have a2 : ∃ y ∈ ball e ε ∩ ball 0 1, r < dist (J (g y)) c₁ := by
      have h1 := hc₂.frequently (ball_mem_nhds c₂ (sub_pos.2 hr.2))
      obtain ⟨y, hy, hy2⟩ := (h1.and_eventually hU).exists
      refine ⟨y, hy2, ?_⟩
      have h2 : dist (J (g y)) c₂ < dist c₂ c₁ - r := hy
      have h3 := dist_triangle_left c₂ c₁ (J (g y))
      linarith
    obtain ⟨y₁, hy₁, hy₁'⟩ := a1
    obtain ⟨y₂, hy₂, hy₂'⟩ := a2
    have hconv : IsPreconnected (ball e ε ∩ ball (0 : ℂ) 1) :=
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hcont : ContinuousOn (fun y => dist (J (g y)) c₁) (ball e ε ∩ ball 0 1) := by
      intro y hy
      have h1 : ContinuousWithinAt g (ball e ε ∩ ball 0 1) y :=
        (m.dg.continuousOn y hy.2).mono inter_subset_right
      exact ((J_cont (h.re_pos _ (m.mg hy.2)).le).comp_continuousWithinAt h1).dist
        continuousWithinAt_const
    obtain ⟨y, hy, hy2⟩ := hconv.intermediate_value hy₁ hy₂ hcont ⟨hy₁'.le, hy₂'.le⟩
    exact ⟨y, hy, hy2⟩
  obtain ⟨c, hc, hc2⟩ := (isCompact_sphere c₁ r).exists_mapClusterPt_of_frequently hfreq
  exact hrP ⟨c, hcl c hc2, hc⟩

end Cluster

/-- A continuous function on the closed disc that is holomorphic in the open disc and constant on
an arc of the circle has the same value at the centre. -/
lemma eq_center_of_arc {H : ℂ → ℂ} (hc : ContinuousOn H (closedBall 0 1))
    (hd : DifferentiableOn ℂ H (ball 0 1)) {b c : ℂ} (hb : ‖b‖ = 1) {α β : ℝ} (hαβ : α < β)
    (hH : ∀ θ ∈ Ioo α β, H (b * exp (θ * I)) = c) : H 0 = c := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / (β - α))
  have hba : 0 < β - α := sub_pos.2 hαβ
  have hN0 : 0 < (N : ℝ) := lt_trans (by positivity) hN
  have hstep : 2 * Real.pi / N < β - α := by
    rw [div_lt_iff₀ hba] at hN
    rw [div_lt_iff₀ hN0]; linarith
  set rot : ℕ → ℂ := fun k => exp ((2 * Real.pi / N * k : ℝ) * I)
  have hrot : ∀ k, ‖rot k‖ = 1 := fun k => norm_exp_ofReal_mul_I _
  have hmul : ∀ k, ∀ s, MapsTo (fun z => rot k * z) (closedBall 0 s) (closedBall 0 s) := by
    intro k s z hz
    simpa [hrot] using hz
  have hmul' : ∀ k, ∀ s, MapsTo (fun z => rot k * z) (ball 0 s) (ball 0 s) := by
    intro k s z hz
    simpa [hrot] using hz
  set P : ℂ → ℂ := fun z => ∏ k ∈ Finset.range N, (H (rot k * z) - c)
  have hP : DiffContOnCl ℂ P (ball 0 1) := by
    refine ⟨?_, ?_⟩
    · refine DifferentiableOn.fun_finsetProd fun k _ => ?_
      exact (hd.comp (by fun_prop) (hmul' k 1)).sub_const c
    · rw [closure_ball _ one_ne_zero]
      refine continuousOn_finsetProd _ fun k _ => ?_
      exact (hc.comp (by fun_prop) (hmul k 1)).sub continuousOn_const
  have h0 := norm_le_of_forall_mem_frontier_norm_le isBounded_ball hP (C := 0) ?_
    (subset_closure (mem_ball_self one_pos))
  · have h1 : P 0 = 0 := norm_le_zero_iff.1 h0
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h1
    rw [mul_zero] at hk
    exact sub_eq_zero.1 hk
  · intro z hz
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
    rw [norm_le_zero_iff]
    -- write `z = b * exp (i θ)` with `θ` in `[α - 2π, α)`
    have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hb]; exact one_ne_zero)
    have hzb : ‖z / b‖ = 1 := by rw [norm_div, hz, hb, div_one]
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, exp (θ * I) = z / b := (norm_eq_one_iff _).1 hzb
    obtain ⟨n, hn1, hn2⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos θ (α - 2 * Real.pi)).exists
    set θ' := θ - n • (2 * Real.pi)
    have hθ' : exp (θ' * I) = z / b := by
      rw [← hθ]
      have : (θ' * I : ℂ) = θ * I - n * (2 * Real.pi * I) := by
        simp only [θ', zsmul_eq_mul]; push_cast; ring
      rw [this, Complex.exp_sub, exp_int_mul_two_pi_mul_I, div_one]
    rw [sub_add_cancel] at hn2
    -- choose the rotation
    set s := 2 * Real.pi / N with hs
    have hs0 : 0 < s := div_pos Real.two_pi_pos hN0
    have hx0 : 0 < (α - θ') / s := div_pos (by linarith) hs0
    set k := ⌊(α - θ') / s⌋₊ + 1 with hk
    have hk1 : (α - θ') / s < k := by rw [hk]; push_cast; exact Nat.lt_floor_add_one _
    have hk2 : (k : ℝ) ≤ (α - θ') / s + 1 := by
      rw [hk]; push_cast; linarith [Nat.floor_le hx0.le]
    have e1 : α < θ' + s * k := by
      rw [div_lt_iff₀ hs0] at hk1; linarith
    have e2 : θ' + s * k < β := by
      have : s * k ≤ α - θ' + s := by
        calc s * k ≤ s * ((α - θ') / s + 1) := by gcongr
          _ = α - θ' + s := by field_simp
      linarith
    have hNpos : 0 < N := by exact_mod_cast hN0
    have hrotk : rot (k % N) = rot k := by
      have h1 : ((k : ℕ) : ℝ) = (k % N : ℕ) + N * (k / N : ℕ) := by
        exact_mod_cast (Nat.mod_add_div k N).symm
      have h2 : ((2 * Real.pi / N * k : ℝ) * I : ℂ) =
          (2 * Real.pi / N * (k % N : ℕ) : ℝ) * I + (k / N : ℕ) * (2 * Real.pi * I) := by
        rw [h1]
        have : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
        push_cast
        field_simp
      simp only [rot]
      rw [h2, Complex.exp_add, exp_nat_mul_two_pi_mul_I, mul_one]
    refine Finset.prod_eq_zero (Finset.mem_range.2 (Nat.mod_lt k hNpos)) ?_
    rw [hrotk, sub_eq_zero]
    have e3 : rot k * z = b * exp ((θ' + s * k : ℝ) * I) := by
      have h1 : z = b * exp (θ' * I) := by rw [hθ']; field_simp
      rw [h1]
      simp only [rot, hs]
      push_cast
      rw [add_mul, Complex.exp_add]; ring
    rw [e3]
    exact hH _ ⟨e1, e2⟩

end ConstantinescuSewing
