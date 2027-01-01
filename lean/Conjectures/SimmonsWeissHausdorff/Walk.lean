import Conjectures.SimmonsWeissHausdorff.Arithmetic
import Conjectures.SimmonsWeissHausdorff.Covolume
import Conjectures.SimmonsWeissHausdorff.Regular
import Conjectures.SimmonsWeissHausdorff.Trials
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Noncompactness of the block paths

For a law on two-digit blocks with uniformly positive conditional probabilities and a point
`x₀` with infinite `SL₂(ℤ)`-orbit, the path `M_{e₁ ⋯ eₙ}⁻¹ x₀` is almost surely not relatively
compact, given the Benoist–Quint theorem.
-/

open Filter Topology MeasureTheory Matrix
open scoped ENNReal MatrixGroups Pointwise

namespace SimmonsWeissHausdorff

variable {N : ℕ}

/-- The digit word of a block sequence. -/
def flat (ω : ℕ → Fin N × Fin N) : ℕ → Fin N :=
  fun i => if i % 2 = 0 then (ω (i / 2)).1 else (ω (i / 2)).2

/-- `M_{e₁ ⋯ eₙ}`. -/
def wordMat (ω : ℕ → Fin N × Fin N) (n : ℕ) : SL(2, ℤ) :=
  ((List.range n).map fun i => blk ((ω i).1.val + 1) ((ω i).2.val + 1)).prod

lemma wordMat_succ (ω : ℕ → Fin N × Fin N) (n : ℕ) :
    wordMat ω (n + 1) = wordMat ω n * blk ((ω n).1.val + 1) ((ω n).2.val + 1) := by
  simp [wordMat, List.range_succ]

lemma wordMat_congr {ω σ : ℕ → Fin N × Fin N} {n} (h : ∀ i < n, ω i = σ i) :
    wordMat ω n = wordMat σ n := by
  unfold wordMat
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [h i (List.mem_range.1 hi)]

/-- The block product is the continued-fraction matrix of the first `2n` digits. -/
lemma wordMat_coe (ω : ℕ → Fin N × Fin N) (n : ℕ) :
    (wordMat ω n).1 = mat (dig (flat ω)) (2 * n) := by
  induction n with
  | zero => simp [wordMat, mat_zero]
  | succ n ih =>
    have d0 : dig (flat ω) (2 * n) = (ω n).1.val + 1 := by
      simp [dig, flat]
    have d1 : dig (flat ω) (2 * n + 1) = (ω n).2.val + 1 := by
      have h1 : (2 * n + 1) % 2 = 1 := by omega
      have h2 : (2 * n + 1) / 2 = n := by omega
      simp [dig, flat, h1, h2]
    rw [wordMat_succ, SpecialLinearGroup.coe_mul, ih, Nat.mul_succ, mat_succ, mat_succ, d0, d1,
      mul_assoc]
    rfl

/-- The path `M_{e₁ ⋯ eₙ}⁻¹ x₀`. -/
def walk (x₀ : X2) (ω : ℕ → Fin N × Fin N) (n : ℕ) : X2 := (ι (wordMat ω n))⁻¹ • x₀

lemma walk_succ (x₀ : X2) (ω : ℕ → Fin N × Fin N) (n : ℕ) :
    walk x₀ ω (n + 1) = (ι (blk ((ω n).1.val + 1) ((ω n).2.val + 1)))⁻¹ • walk x₀ ω n := by
  unfold walk
  rw [wordMat_succ, map_mul, _root_.mul_inv_rev, mul_smul]

/-! ## The topology of `SL₂(ℝ)` and local charts of `X` -/

/-- The entries of `g`. -/
def coor (g : G2) : Fin 2 → Fin 2 → ℝ := g.1

lemma isInducing_coor : IsInducing coor :=
  SpecialLinearGroup.isClosedEmbedding_val.isInducing

lemma nhds_one_basis :
    (𝓝 (1 : G2)).HasBasis (fun r : ℝ => 0 < r) fun r => {g | dist (coor g) (coor 1) < r} := by
  rw [isInducing_coor.nhds_eq_comap]
  exact Metric.nhds_basis_ball.comap coor

instance : SecondCountableTopology G2 :=
  have : SecondCountableTopology (Fin 2 → Fin 2 → ℝ) := inferInstance
  isInducing_coor.secondCountableTopology

instance : SecondCountableTopology X2 := QuotientGroup.instSecondCountableTopology _

instance : IsClosed (Lam : Set G2) := Subgroup.isClosed_of_discreteTopology

/-- `y` is within `r` of `f`. -/
def Near (r : ℝ) (f y : X2) : Prop := ∃ g : G2, dist (coor g) (coor 1) < r ∧ y = g • f

lemma Near.mono {r s f y} (h : Near r f y) (hrs : r ≤ s) : Near s f y := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨g, lt_of_lt_of_le hg hrs, e⟩

lemma near_mem_nhds {r : ℝ} (hr : 0 < r) (f : X2) : {y | Near r f y} ∈ 𝓝 f := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective f
  have hopen : IsOpenMap fun g : G2 => g • (h : X2) := by
    have : (fun g : G2 => g • (h : X2)) = (QuotientGroup.mk : G2 → X2) ∘ Homeomorph.mulRight h :=
      rfl
    rw [this]
    exact QuotientGroup.isOpenMap_coe.comp (Homeomorph.mulRight h).isOpenMap
  have := hopen.image_mem_nhds (x := (1 : G2)) (nhds_one_basis.mem_of_mem hr)
  rw [one_smul] at this
  refine mem_of_superset this ?_
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, hg, rfl⟩

/-- Near the identity the action on a point of `X` is injective. -/
lemma exists_chart (f : X2) : ∃ r : ℝ, 0 < r ∧ ∀ g g' : G2,
    dist (coor g) (coor 1) < r → dist (coor g') (coor 1) < r → g • f = g' • f → g = g' := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective f
  set φ : G2 × G2 → G2 := fun p => h⁻¹ * (p.2⁻¹ * p.1) * h with hφ
  have hc : Continuous φ := by rw [hφ]; fun_prop
  have h11 : φ (1, 1) = 1 := by simp [hφ]
  have hU : {a : G2 | dist (coor a) (coor 1) < 1} ∈ 𝓝 (φ (1, 1)) := by
    rw [h11]
    exact nhds_one_basis.mem_of_mem one_pos
  have h1 := hc.continuousAt.preimage_mem_nhds hU
  rw [(nhds_one_basis.prod_nhds nhds_one_basis).mem_iff] at h1
  obtain ⟨⟨r, s⟩, ⟨hr, hs⟩, hsub⟩ := h1
  refine ⟨min r s, lt_min hr hs, fun g g' hg hg' e => ?_⟩
  have hmem : φ (g, g') ∈ Lam := by
    have e' : ((g * h : G2) : X2) = ((g' * h : G2) : X2) := e
    have h2 := QuotientGroup.eq.1 e'.symm
    have : φ (g, g') = (g' * h)⁻¹ * (g * h) := by simp only [hφ]; group
    rwa [this]
  have hsmall : dist (coor (φ (g, g'))) (coor 1) < 1 :=
    hsub ⟨lt_of_lt_of_le hg (min_le_left _ _), lt_of_lt_of_le hg' (min_le_right _ _)⟩
  have hone : φ (g, g') = 1 := by
    obtain ⟨z, hz⟩ := hmem
    rw [← hz] at hsmall ⊢
    have : z = 1 := by
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      have h3 := lt_of_le_of_lt (le_trans (dist_le_pi_dist (coor (ι z) i) (coor 1 i) j)
        (dist_le_pi_dist (coor (ι z)) (coor 1) i)) hsmall
      have h4 : coor (1 : G2) i j = ((1 : SL(2, ℤ)).1 i j : ℝ) := by
        show (1 : G2).1 i j = _
        rw [← ι_apply, map_one]
      rw [h4] at h3
      change dist (z.1 i j : ℝ) ((1 : SL(2, ℤ)).1 i j : ℝ) < 1 at h3
      rw [Real.dist_eq] at h3
      have h5 : |z.1 i j - (1 : SL(2, ℤ)).1 i j| < 1 := by exact_mod_cast h3
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h5)
    rw [this, map_one]
  have h6 : g'⁻¹ * g = 1 := by
    have := congrArg (fun a => h * a * h⁻¹) hone
    simpa [hφ, mul_assoc] using this
  exact (inv_mul_eq_one.1 h6).symm

/-! ## The tail is determined by the displacement -/

/-- If `M_w⁻¹ g M_w → 1` along the words of `ω` and `g ≠ 1`, then `g` determines the number
coded by `ω`. -/
lemma val_of_conj_tendsto (g : G2) (hg : g ≠ 1) (ω : ℕ → Fin N × Fin N)
    (h : Tendsto (fun k => (ι (wordMat ω k))⁻¹ * g * ι (wordMat ω k)) atTop (𝓝 1)) :
    pt (flat ω) = (g.1 0 0 - 1) / g.1 1 0 := by
  set a := dig (flat ω) with ha
  have hpos : Pos a := dig_pos _
  have hco : Tendsto (fun k => coor ((ι (wordMat ω k))⁻¹ * g * ι (wordMat ω k))) atTop
      (𝓝 (coor 1)) := (isInducing_coor.continuous.tendsto 1).comp h
  have ent : ∀ i j, Tendsto
      (fun k => ((ι (wordMat ω k))⁻¹ * g * ι (wordMat ω k)).1 i j) atTop (𝓝 ((1 : G2).1 i j)) :=
    fun i j => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hco i) j
  have inv_coe : ∀ A : G2, (A⁻¹).1 = !![A.1 1 1, -A.1 0 1; -A.1 1 0, A.1 0 0] := fun A => by
    rw [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  have trace : g.1 0 0 + g.1 1 1 = 2 := by
    have e : ∀ A : G2, (A⁻¹ * g * A).1 0 0 + (A⁻¹ * g * A).1 1 1 = g.1 0 0 + g.1 1 1 := by
      intro A
      have hd := det_two A
      simp only [SpecialLinearGroup.coe_mul, inv_coe, mul_apply, Fin.sum_univ_two, of_apply,
        cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
      linear_combination (g.1 0 0 + g.1 1 1) * hd
    have h1 := (ent 0 0).add (ent 1 1)
    simp only [e] at h1
    have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
    rw [← h2]
    norm_num [SpecialLinearGroup.coe_one]
  have nil : (g.1 0 0 - 1) ^ 2 + g.1 0 1 * g.1 1 0 = 0 := by
    have hd := det_two g
    linear_combination (g.1 0 0) * trace - hd
  have M : ∀ k i j, (ι (wordMat ω k)).1 i j = (mat a (2 * k) i j : ℝ) := fun k i j => by
    rw [ι_apply, wordMat_coe]
  have off : Tendsto (fun k => 2 * (g.1 0 0 - 1) * pp a (2 * k + 1) * qq a (2 * k + 1)
      + g.1 0 1 * (qq a (2 * k + 1) : ℝ) ^ 2 - g.1 1 0 * (pp a (2 * k + 1) : ℝ) ^ 2)
      atTop (𝓝 0) := by
    have h01 := ent 0 1
    have z : (1 : G2).1 0 1 = 0 := by simp [SpecialLinearGroup.coe_one]
    rw [z] at h01
    refine h01.congr fun k => ?_
    simp only [SpecialLinearGroup.coe_mul, inv_coe, mul_apply, Fin.sum_univ_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, M]
    simp only [mat, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one, Int.cast_natCast]
    have e : g.1 1 1 = 2 - g.1 0 0 := by linarith
    rw [e]
    ring
  have hq : ∀ k, (1 : ℝ) ≤ qq a (2 * k + 1) := fun k => by exact_mod_cast qq_pos hpos (2 * k)
  have hc : g.1 1 0 ≠ 0 := by
    intro hc
    have h00 : g.1 0 0 - 1 = 0 := by
      rw [hc, mul_zero, add_zero] at nil
      exact pow_eq_zero_iff two_ne_zero |>.1 nil
    have hb : g.1 0 1 ≠ 0 := by
      intro hb
      apply hg
      refine Subtype.ext ?_
      rw [SpecialLinearGroup.coe_one, eta_fin_two g.1, one_fin_two, hb, hc,
        show g.1 0 0 = 1 by linarith, show g.1 1 1 = 1 by linarith]
    have h1 := off.abs
    rw [abs_zero] at h1
    have h2 : |g.1 0 1| ≤ 0 := by
      refine ge_of_tendsto' h1 fun k => ?_
      rw [h00, hc]
      simp only [mul_zero, zero_mul, zero_add, sub_zero, abs_mul, abs_pow]
      refine le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ ?_)
      exact le_trans (hq k) (le_abs_self _)
    exact hb (abs_nonpos_iff.1 h2)
  have sq : Tendsto (fun k => (g.1 1 0 * pp a (2 * k + 1)
      - (g.1 0 0 - 1) * qq a (2 * k + 1)) ^ 2) atTop (𝓝 0) := by
    have := off.const_mul (-g.1 1 0)
    rw [mul_zero] at this
    refine this.congr fun k => ?_
    linear_combination (-(qq a (2 * k + 1) : ℝ) ^ 2) * nil
  have lin : Tendsto (fun k => g.1 1 0 * pp a (2 * k + 1)
      - (g.1 0 0 - 1) * qq a (2 * k + 1)) atTop (𝓝 0) := by
    have h1 := sq.sqrt
    rw [Real.sqrt_zero] at h1
    simp only [Real.sqrt_sq_eq_abs] at h1
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 h1
  have conv1 : Tendsto (fun k => conv a (2 * k)) atTop (𝓝 ((g.1 0 0 - 1) / g.1 1 0)) := by
    have h1 : Tendsto (fun k => conv a (2 * k) - (g.1 0 0 - 1) / g.1 1 0) atTop (𝓝 0) := by
      have h2 := (lin.abs).const_mul (|g.1 1 0|⁻¹)
      rw [abs_zero, mul_zero] at h2
      refine squeeze_zero_norm (fun k => ?_) h2
      have hq0 : (0 : ℝ) < qq a (2 * k + 1) := lt_of_lt_of_le one_pos (hq k)
      have e : conv a (2 * k) - (g.1 0 0 - 1) / g.1 1 0
          = (g.1 1 0 * pp a (2 * k + 1) - (g.1 0 0 - 1) * qq a (2 * k + 1))
            / (g.1 1 0 * qq a (2 * k + 1)) := by
        unfold conv frac
        rw [mul_zero, mul_zero, zero_add, zero_add, div_sub_div _ _ hq0.ne' hc,
          mul_comm (qq a (2 * k + 1) : ℝ) (g.1 1 0)]
        ring
      rw [Real.norm_eq_abs, e, abs_div, abs_mul, inv_mul_eq_div]
      refine div_le_div_of_nonneg_left (abs_nonneg _) (abs_pos.2 hc) ?_
      refine le_mul_of_one_le_right (abs_nonneg _) ?_
      exact le_trans (hq k) (le_abs_self _)
    simpa using h1.add_const ((g.1 0 0 - 1) / g.1 1 0)
  have conv2 : Tendsto (fun k => conv a (2 * k)) atTop (𝓝 (val a)) :=
    (tendsto_conv hpos).comp (tendsto_id.const_mul_atTop' two_pos)
  exact tendsto_nhds_unique conv2 conv1

lemma flat_injective : Function.Injective (flat (N := N)) := by
  intro ω σ h
  funext n
  have h0 := congrFun h (2 * n)
  have h1 := congrFun h (2 * n + 1)
  have a : (2 * n + 1) % 2 = 1 := by omega
  have b : (2 * n + 1) / 2 = n := by omega
  simp [flat, a, b] at h0 h1
  exact Prod.ext h0 h1

/-! ## Noncompactness -/

/-- A finite subset of `X` which is forward invariant under the block semigroup consists of
points with finite `SL₂(ℤ)`-orbit. -/
theorem finite_invariant_subset (hN : 2 ≤ N) {F : Set X2} (hF : F.Finite)
    (inv : ∀ γ ∈ Gam N, ∀ y ∈ F, γ • y ∈ F) : F ⊆ finiteOrbitPoints := by
  intro f hf
  have hstab : (Gam N : Set G2) ⊆ MulAction.stabilizer G2 F := by
    intro γ hγ
    have hmaps : Set.MapsTo (fun y : X2 => γ • y) F F := fun y hy => inv γ hγ y hy
    exact ((hF.injOn_iff_bijOn_of_mapsTo hmaps).1 (MulAction.injective γ).injOn).image_eq
  have hle : Lam ≤ MulAction.stabilizer G2 F :=
    (group_closure_Gam hN).ge.trans ((Subgroup.closure_le _).2 hstab)
  refine hF.subset ?_
  rintro _ ⟨γ, rfl⟩
  have h1 : ι γ • F = F := hle ⟨γ, rfl⟩
  rw [← h1]
  exact Set.smul_mem_smul_set hf

/-- Almost surely the set of accumulation points of the path is forward invariant under the
block semigroup. -/
theorem ae_accumulation_invariant (μ : Measure (ℕ → Fin N × Fin N)) [IsFiniteMeasure μ]
    {η : ℝ} (hη : 0 < η) (hb : Branching μ η) (x₀ : X2) :
    ∀ᵐ ω ∂μ, ∀ γ ∈ Gam N, ∀ y, MapClusterPt y atTop (walk x₀ ω) →
      MapClusterPt (γ • y) atTop (walk x₀ ω) := by
  rcases isEmpty_or_nonempty (Fin N × Fin N) with h | h
  · exact Eventually.of_forall fun ω => (h.false (ω 0)).elim
  -- prescribed words follow the visits
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis X2
  have words : ∀ᵐ ω ∂μ, ∀ O ∈ B, ∀ q : Σ ℓ, Fin ℓ → Fin N × Fin N,
      (∃ᶠ n in atTop, walk x₀ ω n ∈ O) → ∃ᶠ n in atTop, walk x₀ ω n ∈ O ∧
        ∀ i : Fin q.1, ω (n + i) = q.2 i := by
    rw [ae_ball_iff hBc]
    intro O _
    rw [ae_all_iff]
    rintro ⟨ℓ, v⟩
    set v' : ℕ → Fin N × Fin N := fun i => if h : i < ℓ then v ⟨i, h⟩ else Classical.arbitrary _
    have := ae_frequently_word μ hη hb (fun ω n => walk x₀ ω n ∈ O)
      (fun ω σ n hσ h => by
        unfold walk at *
        rwa [wordMat_congr hσ]) v' ℓ
    filter_upwards [this] with ω h hf
    refine (h hf).mono fun n hn => ⟨hn.1, fun i => ?_⟩
    rw [hn.2 i i.isLt]
    simp [v']
  filter_upwards [words] with ω hword γ hγ
  set F : Set X2 := {y | MapClusterPt y atTop (walk x₀ ω)} with hF
  have gen : ∀ e : Fin N × Fin N, ∀ y ∈ F,
      (ι (blk (e.1.val + 1) (e.2.val + 1)))⁻¹ • y ∈ F := by
    intro e y hy
    show MapClusterPt _ atTop _
    rw [mapClusterPt_iff_frequently]
    intro W hW
    have h1 : (fun z : X2 => (ι (blk (e.1.val + 1) (e.2.val + 1)))⁻¹ • z) ⁻¹' W ∈ 𝓝 y :=
      (continuous_const_smul _).continuousAt.preimage_mem_nhds hW
    obtain ⟨O, hOB, hyO, hOW⟩ := hB.mem_nhds_iff.1 h1
    have h2 : ∃ᶠ n in atTop, walk x₀ ω n ∈ O :=
      mapClusterPt_iff_frequently.1 hy O ((hB.isOpen hOB).mem_nhds hyO)
    have h3 := hword O hOB ⟨1, fun _ => e⟩ h2
    refine (tendsto_add_atTop_nat 1).frequently (h3.mono fun n hn => ?_)
    have h4 : ω n = e := by simpa using hn.2 0
    rw [walk_succ, h4]
    exact hOW hn.1
  have inv : ∀ γ ∈ Gam N, ∀ y ∈ F, γ • y ∈ F := by
    intro γ hγ
    induction hγ using Subsemigroup.closure_induction with
    | mem x hx =>
      obtain ⟨e, rfl⟩ := hx
      exact gen e
    | mul a b _ _ ha hb =>
      intro y hy
      rw [mul_smul]
      exact ha _ (hb y hy)
  exact inv γ hγ

/-- **Section 2.** For a law on two-digit blocks with uniformly positive conditional
probabilities, and `x₀` with infinite `SL₂(ℤ)`-orbit, the path `M_{e₁⋯eₙ}⁻¹ x₀` is almost
surely not relatively compact. -/
theorem ae_not_isCompact_closure_walk (hBQ : BenoistQuint) (hN : 2 ≤ N)
    (μ : Measure (ℕ → Fin N × Fin N)) [IsProbabilityMeasure μ] {η : ℝ} (hη : 0 < η)
    (hb : Branching μ η) (x₀ : X2) (hx₀ : x₀ ∉ finiteOrbitPoints) :
    ∀ᵐ ω ∂μ, ¬ IsCompact (closure (Set.range (walk x₀ ω))) := by
  have : Nontrivial (Fin N × Fin N) :=
    ⟨⟨(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩⟩
  have : Nonempty (Fin N × Fin N) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  choose r hr hchart using exists_chart
  -- the exceptional paths
  set Bad : (n : ℕ) → (Fin n → Fin N × Fin N) → X2 → Set (ℕ → Fin N × Fin N) := fun n u f =>
    {ω | (∀ i : Fin n, ω i = u i) ∧ ∃ g : G2, dist (coor g) (coor 1) < r f ∧ g ≠ 1 ∧
      walk x₀ ω n = g • f ∧ Tendsto (fun k => (ι (wordMat (fun i => ω (n + i)) k))⁻¹ * g
        * ι (wordMat (fun i => ω (n + i)) k)) atTop (𝓝 1)} with hBad
  have bad_sub : ∀ n u f, (Bad n u f).Subsingleton := by
    rintro n u f ω ⟨hu, g, hg, hg1, hw, ht⟩ σ ⟨hu', g', hg', hg1', hw', ht'⟩
    have hpre : ∀ i < n, ω i = σ i := fun i hi => by
      rw [hu ⟨i, hi⟩, hu' ⟨i, hi⟩]
    have hwalk : walk x₀ ω n = walk x₀ σ n := by
      unfold walk
      rw [wordMat_congr hpre]
    have hgg : g = g' := hchart f g g' hg hg' (by rw [← hw, ← hw', hwalk])
    subst hgg
    have hval : pt (flat fun i => ω (n + i)) = pt (flat fun i => σ (n + i)) := by
      rw [val_of_conj_tendsto g hg1 _ ht, val_of_conj_tendsto g hg1 _ ht']
    have htail := flat_injective (pt_injective hval)
    funext i
    by_cases hi : i < n
    · exact hpre i hi
    · have := congrFun htail (i - n)
      rwa [show n + (i - n) = i by omega] at this
  have bad_null : ∀ᵐ ω ∂μ, ∀ p : Σ n, Fin n → Fin N × Fin N, ∀ f ∈ finiteOrbitPoints,
      ω ∉ Bad p.1 p.2 f := by
    rw [ae_all_iff]
    intro p
    rw [ae_ball_iff countable_finiteOrbitPoints]
    intro f _
    rw [ae_iff]
    simp only [not_not]
    exact (bad_sub p.1 p.2 f).induction_on (p := fun s => μ s = 0) measure_empty
      fun ω => measure_singleton_eq_zero μ hη hb ω
  filter_upwards [bad_null, ae_accumulation_invariant μ hη hb x₀] with ω hbad inv hK
  set F : Set X2 := {y | MapClusterPt y atTop (walk x₀ ω)} with hF
  have hFclosed : IsClosed F := isClosed_setOfPred_clusterPt
  have hFsub : F ⊆ closure (Set.range (walk x₀ ω)) := by
    intro y hy
    refine mem_closure_iff_clusterPt.2 (ClusterPt.mono hy ?_)
    exact le_principal_iff.2 (range_mem_map)
  have gen : ∀ e : Fin N × Fin N, ∀ y ∈ F,
      (ι (blk (e.1.val + 1) (e.2.val + 1)))⁻¹ • y ∈ F :=
    fun e y hy => inv _ (inv_blk_mem_Gam e) y hy
  have hFfin : F.Finite := by
    by_contra hinf
    have huniv : F = Set.univ :=
      hBQ 2 le_rfl Lam isLatticeSL_Lam (Gam N) (zariskiDense_Gam hN) F hFclosed hinf inv
    refine not_compactSpace_X2 (hK.of_isClosed_subset isClosed_univ ?_)
    rw [← huniv]
    exact hFsub
  have orbit : ∀ f ∈ F, f ∈ finiteOrbitPoints := fun f hf =>
    finite_invariant_subset hN hFfin inv hf
  have hinfinite : ∀ n, walk x₀ ω n ∉ finiteOrbitPoints := by
    intro n hn
    apply hx₀
    refine Set.Finite.subset hn ?_
    rintro _ ⟨γ, rfl⟩
    refine ⟨γ * wordMat ω n, ?_⟩
    simp only [walk, map_mul, mul_smul, smul_inv_smul]
  -- the path converges to `F`, along charts
  have conv : ∀ U : Set X2, IsOpen U → F ⊆ U → ∀ᶠ n in atTop, walk x₀ ω n ∈ U := by
    intro U hU hFU
    by_contra hc
    have hfreq : ∃ᶠ n in atTop, walk x₀ ω n ∈ Uᶜ := not_eventually.1 hc
    obtain ⟨y, ⟨-, hyU⟩, hy⟩ :=
      (hK.inter_right hU.isClosed_compl).exists_mapClusterPt_of_frequently
        (l := atTop) (f := walk x₀ ω)
        (hfreq.mono fun n hn => ⟨subset_closure (⟨n, rfl⟩), hn⟩)
    exact hyU (hFU hy)
  obtain ⟨O, hO, hOd⟩ := hFfin.t2_separation
  have sep : ∀ f ∈ F, ∃ s : ℝ, 0 < s ∧ s ≤ r f ∧ ∀ y, Near s f y → y ∈ O f := by
    intro f _
    have h1 : (fun g : G2 => g • f) ⁻¹' O f ∈ 𝓝 (1 : G2) := by
      refine (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds ?_
      show O f ∈ 𝓝 ((1 : G2) • f)
      rw [one_smul]
      exact (hO f).2.mem_nhds (hO f).1
    obtain ⟨s, hs, hsub⟩ := nhds_one_basis.mem_iff.1 h1
    refine ⟨min s (r f), lt_min hs (hr f), min_le_right _ _, ?_⟩
    rintro y ⟨g, hg, rfl⟩
    exact hsub (lt_of_lt_of_le hg (min_le_left _ _))
  choose! s hs hsr hsO using sep
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ ∀ f ∈ F, t ≤ s f := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ f ∈ F, t ≤ s f := by
      rw [hFfin.eventually_all]
      intro f hf
      exact eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hs f hf))
    obtain ⟨t, ht, ht0⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨t, ht0, ht⟩
  set γ : Fin N × Fin N → G2 := fun e => (ι (blk (e.1.val + 1) (e.2.val + 1)))⁻¹ with hγ
  obtain ⟨t', ht'0, ht'⟩ : ∃ t' : ℝ, 0 < t' ∧ ∀ g : G2, dist (coor g) (coor 1) < t' →
      ∀ e, dist (coor (γ e * g * (γ e)⁻¹)) (coor 1) < t := by
    have h1 : ∀ᶠ g in 𝓝 (1 : G2), ∀ e, dist (coor (γ e * g * (γ e)⁻¹)) (coor 1) < t := by
      rw [eventually_all]
      intro e
      have hc : Continuous fun g : G2 => γ e * g * (γ e)⁻¹ := by fun_prop
      refine hc.continuousAt.preimage_mem_nhds (t := {a | dist (coor a) (coor 1) < t}) ?_
      have : γ e * 1 * (γ e)⁻¹ = 1 := by group
      rw [this]
      exact nhds_one_basis.mem_of_mem ht0
    obtain ⟨t', ht', hsub⟩ := nhds_one_basis.mem_iff.1 h1
    exact ⟨t', ht', fun g hg => hsub hg⟩
  have near : ∀ u : ℝ, 0 < u → ∀ᶠ n in atTop, ∃ f ∈ F, Near u f (walk x₀ ω n) := by
    intro u hu
    have h1 := conv (⋃ f ∈ F, interior {y | Near u f y})
      (isOpen_biUnion fun _ _ => isOpen_interior) fun f hf =>
        Set.mem_biUnion hf (mem_interior_iff_mem_nhds.2 (near_mem_nhds hu f))
    refine h1.mono fun n hn => ?_
    obtain ⟨f, hf⟩ := Set.mem_iUnion.1 hn
    obtain ⟨hfF, h⟩ := Set.mem_iUnion.1 hf
    have h' : walk x₀ ω n ∈ {y | Near u f y} := interior_subset h
    exact ⟨f, hfF, h'⟩
  set u : ℝ := min t t' with hu
  have hu0 : 0 < u := lt_min ht0 ht'0
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (near u hu0)
  obtain ⟨f0, hf0, g0, hg0, e0⟩ := hn0 n0 le_rfl
  set σ : ℕ → Fin N × Fin N := fun i => ω (n0 + i) with hσ
  set M : ℕ → G2 := fun k => ι (wordMat σ k) with hM
  have track : ∀ k, ∃ f ∈ F, dist (coor ((M k)⁻¹ * g0 * M k)) (coor 1) < u ∧
      walk x₀ ω (n0 + k) = ((M k)⁻¹ * g0 * M k) • f := by
    intro k
    induction k with
    | zero =>
      have : M 0 = 1 := by simp [hM, wordMat]
      refine ⟨f0, hf0, ?_, ?_⟩
      · simpa [this] using hg0
      · simpa [this] using e0
    | succ k ih =>
      obtain ⟨f, hf, hd, he⟩ := ih
      set e := ω (n0 + k) with hee
      set g := (M k)⁻¹ * g0 * M k with hg
      have hstep : (M (k + 1))⁻¹ * g0 * M (k + 1) = γ e * g * (γ e)⁻¹ := by
        have : M (k + 1) = M k * (γ e)⁻¹ := by
          simp only [hM, hγ, inv_inv]
          rw [wordMat_succ, map_mul]
        rw [this, hg]
        group
      have hwalk : walk x₀ ω (n0 + (k + 1)) = (γ e * g * (γ e)⁻¹) • (γ e • f) := by
        rw [← Nat.add_assoc, walk_succ, he, ← hee]
        rw [mul_smul (γ e * g), inv_smul_smul, mul_smul]
        simp only [hγ, hg, mul_smul]
      have hsmall : dist (coor (γ e * g * (γ e)⁻¹)) (coor 1) < t :=
        ht' g (lt_of_lt_of_le hd (min_le_right _ _)) e
      have hγf : γ e • f ∈ F := gen e f hf
      obtain ⟨f', hf', g', hg', e'⟩ := hn0 (n0 + (k + 1)) (by omega)
      have m1 : walk x₀ ω (n0 + (k + 1)) ∈ O (γ e • f) :=
        hsO _ hγf _ (Near.mono ⟨_, hsmall, hwalk⟩ (ht _ hγf))
      have m2 : walk x₀ ω (n0 + (k + 1)) ∈ O f' :=
        hsO _ hf' _ (Near.mono ⟨g', hg', e'⟩ (le_trans (min_le_left _ _) (ht _ hf')))
      have hff : f' = γ e • f := by
        by_contra hne
        exact Set.disjoint_left.1 (hOd hf' hγf hne) m2 m1
      have hgg : g' = γ e * g * (γ e)⁻¹ := by
        refine hchart f' g' _ (lt_of_lt_of_le hg' ?_) (lt_of_lt_of_le hsmall ?_) ?_
        · exact le_trans (min_le_left _ _) (le_trans (ht _ hf') (hsr _ hf'))
        · exact le_trans (ht _ hf') (hsr _ hf')
        · rw [← e', hwalk, hff]
      refine ⟨f', hf', ?_, ?_⟩
      · rw [hstep, ← hgg]
        exact hg'
      · rw [hstep, ← hgg]
        exact e'
  have hlim : Tendsto (fun k => (M k)⁻¹ * g0 * M k) atTop (𝓝 1) := by
    rw [nhds_one_basis.tendsto_right_iff]
    intro v hv
    set w := min v u with hw
    have hw0 : 0 < w := lt_min hv hu0
    have h1 := (tendsto_add_atTop_nat n0).eventually (near w hw0)
    refine h1.mono fun k hk => ?_
    rw [Nat.add_comm] at hk
    obtain ⟨f', hf', g', hg', e'⟩ := hk
    obtain ⟨f, hf, hd, he⟩ := track k
    have hwt : w ≤ t := le_trans (min_le_right _ _) (min_le_left _ _)
    have m1 : walk x₀ ω (n0 + k) ∈ O f :=
      hsO _ hf _ (Near.mono ⟨_, hd, he⟩ (le_trans (min_le_left _ _) (ht _ hf)))
    have m2 : walk x₀ ω (n0 + k) ∈ O f' :=
      hsO _ hf' _ (Near.mono ⟨g', hg', e'⟩ (le_trans hwt (ht _ hf')))
    have hff : f' = f := by
      by_contra hne
      exact Set.disjoint_left.1 (hOd hf' hf hne) m2 m1
    have hgg : g' = (M k)⁻¹ * g0 * M k := by
      refine hchart f g' _ (lt_of_lt_of_le hg' ?_) (lt_of_lt_of_le hd ?_) ?_
      · exact le_trans hwt (le_trans (ht _ hf) (hsr _ hf))
      · exact le_trans (min_le_left _ _) (le_trans (ht _ hf) (hsr _ hf))
      · rw [← he, e', hff]
    show dist (coor ((M k)⁻¹ * g0 * M k)) (coor 1) < v
    rw [← hgg]
    exact lt_of_lt_of_le hg' (min_le_left _ _)
  have hg01 : g0 ≠ 1 := by
    intro h
    rw [h, one_smul] at e0
    exact hinfinite n0 (e0 ▸ orbit f0 hf0)
  refine hbad ⟨n0, fun i => ω i⟩ f0 (orbit f0 hf0) ⟨fun _ => rfl, g0, ?_, hg01, e0, hlim⟩
  exact lt_of_lt_of_le hg0 (le_trans (min_le_left _ _) (le_trans (ht _ hf0) (hsr _ hf0)))

end SimmonsWeissHausdorff
