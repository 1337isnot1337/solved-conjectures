import Conjectures.HausdorffMeasuresPlaneLine.Discs

/-!
# Most small discs are good

The construction with families of discs that are not good leads to a contradiction.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

variable {g G : ℂ → ℝ}

/-- The mass of a piece in the preimage of a small set, for families of discs that are not good. -/
theorem Sys.be_le_of_discs {ι : Type*} {T : ι → Test} (S : Sys T) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 10) (hG : Measurable G) {X₁ : Set ℂ} (hX₁ : MeasurableSet X₁)
    (hX₁f : volume X₁ ≠ ∞) {C : ℝ} (hC : 0 < C)
    (hall : ∀ a b : ℝ, a ≤ b → ar (G ⁻¹' Icc a b ∩ X₁) ≤ C * (b - a)) {n₁ : ℕ}
    (hcell : ∀ c ∈ cells n₁, ∀ a b : ℝ, a ≤ b →
      ar (cell n₁ c ∩ G ⁻¹' Icc a b ∩ X₁) ≤ Real.pi / 4 * (1 + ε / 20) * (b - a))
    {i : ℕ} (hm : C * (S.F i).m ^ 2 ≤ (1 / 4) ^ i * ((1 / 2) ^ i * (1 / 4) ^ S.n i))
    (hF : ∀ p < (S.F i).K, ∃ x, ¬ GoodDisc G ε (S.F i).m x ∧
      (S.F i).set p = Metric.closedBall x ((S.F i).m / 2) ∧
        ∃ c ∈ cells n₁, (S.F i).set p ⊆ cell n₁ c)
    {st : St} (hst : S.V i st) {V : Set ℂ} (hV : IsClosed V) {D : ℝ} (hD : 0 < D)
    (hVD : ∀ y ∈ V, ∀ y' ∈ V, dist y y' ≤ D) :
    S.be i st ((fun x => (G x : ℂ)) ⁻¹' V ∩ X₁) ≤
      ENNReal.ofReal ((1 - ε / 20 + (1 / 2) ^ i) * D ^ (1 / 2 : ℝ)) := by
  have hpi := Real.pi_pos
  have hw := S.w_pos i
  have hwm := S.w_le i
  have hm0 := (S.valid i).m_pos
  have hP : 0 < ar (S.P i st) := hst.2.2
  have hPf : volume (S.P i st) ≠ ∞ := Fam.piece_finite _ _
  set t : ℝ := √D
  have ht : 0 < t := Real.sqrt_pos.2 hD
  have htD : t ^ 2 = D := Real.sq_sqrt hD.le
  have hp : (0 : ℝ) < (1 / 2) ^ i := by positivity
  obtain ⟨a, ha⟩ := exists_interval hVD
  have hmeas : MeasurableSet ((fun x => (G x : ℂ)) ⁻¹' V ∩ X₁) :=
    ((Complex.measurable_ofReal.comp hG) hV.measurableSet).inter hX₁
  rw [S.be_apply i st hmeas, ← Real.sqrt_eq_rpow]
  refine ENNReal.ofReal_le_ofReal ?_
  set A : ℝ := ar (S.P i st ∩ G ⁻¹' Icc a (a + D) ∩ X₁)
  have hA0 : 0 ≤ A := ar_nonneg _
  have hAle : ar ((fun x => (G x : ℂ)) ⁻¹' V ∩ X₁ ∩ S.P i st) ≤ A :=
    ar_mono (fun x hx => ⟨⟨hx.2, ha _ hx.1.1⟩, hx.1.2⟩)
      (ne_top_of_le_ne_top hPf (measure_mono (inter_subset_left.trans inter_subset_left)))
  have hAP : A ≤ ar (S.P i st) := ar_mono (inter_subset_left.trans inter_subset_left) hPf
  refine (mul_le_mul_of_nonneg_left hAle (by positivity)).trans ?_
  by_cases hK : st.2 < (S.F i).K
  · obtain ⟨x, hx, hxp, c, hc, hpc⟩ := hF _ hK
    have hPx : S.P i st = (S.F i).set st.2 := (S.valid i).piece_eq hK hP
    have hPa : ar (S.P i st) = Real.pi / 4 * (S.F i).m ^ 2 := by rw [hPx, hxp, ar_disc x hm0.le]
    have h1 : A ≤ Real.pi / 4 * (1 + ε / 20) * t ^ 2 := by
      have h2 := hcell c hc a (a + D) (by linarith)
      rw [add_sub_cancel_left] at h2
      rw [htD]
      refine le_trans (ar_mono (inter_subset_inter_left _ (inter_subset_inter_left _ ?_))
        (ne_top_of_le_ne_top (volume_cell_ne_top n₁ c)
          (measure_mono (inter_subset_left.trans inter_subset_left)))) h2
      rw [hPx]; exact hpc
    have h3 : t ^ 2 ≤ (1 + ε) * (S.F i).m ^ 2 → A ≤ (Real.pi / 4 - ε) * (S.F i).m ^ 2 := by
      intro h
      have h4 : ε * (S.F i).m ^ 2 < ar (S.P i st \ G ⁻¹' Icc a (a + D)) := by
        by_contra hc
        refine hx ⟨a, a + D, by linarith, by rw [add_sub_cancel_left, ← htD]; exact h, ?_⟩
        rw [← hxp, ← hPx]; exact not_lt.1 hc
      have h5 : ar (S.P i st ∩ G ⁻¹' Icc a (a + D)) + ar (S.P i st \ G ⁻¹' Icc a (a + D)) =
          ar (S.P i st) := measureReal_inter_add_sdiff (hG measurableSet_Icc) hPf
      have h6 : A ≤ ar (S.P i st ∩ G ⁻¹' Icc a (a + D)) :=
        ar_mono inter_subset_left (ne_top_of_le_ne_top hPf (measure_mono inter_subset_left))
      rw [hPa] at h5
      linarith
    have h7 := disc_estimate hε hε1 hm0 ht h1 (hAP.trans_eq hPa) h3
    rw [hPa]
    calc S.w i / (Real.pi / 4 * (S.F i).m ^ 2) * A
        ≤ (S.F i).m / (Real.pi / 4 * (S.F i).m ^ 2) *
          ((1 - ε / 20) * t * (Real.pi / 4 * (S.F i).m)) :=
          mul_le_mul (div_le_div_of_nonneg_right hwm (by positivity)) h7 hA0 (by positivity)
      _ = (1 - ε / 20) * t := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ht.le
  · have hst2 : st.2 = (S.F i).K := le_antisymm hst.2.1 (not_lt.1 hK)
    have hPr : (1 / 2) ^ i * (1 / 4) ^ S.n i ≤ ar (S.P i st) := by
      have h1 := (S.valid i).rest st.1 hst.1
      have h2 : S.P i st = cell (S.n i) st.1 \ ⋃ p ∈ Finset.range (S.F i).K, (S.F i).set p := by
        change (S.F i).piece (S.n i) st.1 st.2 = _
        rw [hst2, Fam.piece_rest]
      rw [h2]; exact h1
    have h1 : A ≤ C * t ^ 2 := by
      have h2 := hall a (a + D) (by linarith)
      rw [add_sub_cancel_left] at h2
      rw [htD]
      refine le_trans ?_ h2
      exact ar_mono (inter_subset_inter_left _ inter_subset_right)
        (ne_top_of_le_ne_top hX₁f (measure_mono inter_subset_right))
    have h2 : S.w i * A ≤ (1 / 2) ^ i * t * ar (S.P i st) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h3 : A ^ 2 ≤ C * t ^ 2 * ar (S.P i st) := by
        rw [sq]; exact mul_le_mul h1 hAP hA0 (by positivity)
      have h4 : C * S.w i ^ 2 ≤ (1 / 4) ^ i * ar (S.P i st) :=
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hwm 2) hC.le).trans hm).trans
          (mul_le_mul_of_nonneg_left hPr (by positivity))
      have h5 : (1 / 4 : ℝ) ^ i = ((1 / 2) ^ i) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc (S.w i * A) ^ 2 = S.w i ^ 2 * A ^ 2 := by ring
        _ ≤ S.w i ^ 2 * (C * t ^ 2 * ar (S.P i st)) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = C * S.w i ^ 2 * (t ^ 2 * ar (S.P i st)) := by ring
        _ ≤ (1 / 4) ^ i * ar (S.P i st) * (t ^ 2 * ar (S.P i st)) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = _ := by rw [h5]; ring
    calc S.w i / ar (S.P i st) * A = S.w i * A / ar (S.P i st) := by ring
      _ ≤ (1 / 2) ^ i * t := by rw [div_le_iff₀ hP]; exact h2
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ht.le

/-- **Proposition 11.** For all sufficiently small `d` most discs of diameter `d` in the unit square
are good. -/
theorem eventually_good (hG : Measurable G) (hH : ∀ A : Set ℂ, μH[1 / 2] (g '' A) = μH[1] A)
    (hgG : Agrees g G) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), volume {x | Metric.closedBall x (d / 2) ⊆ unitSq ∧ ¬ GoodDisc G ε d x} <
      ENNReal.ofReal η := by
  by_contra hcon
  simp only [not_eventually, not_lt] at hcon
  have hpi := Real.pi_pos
  obtain ⟨n₁, L, X₁, hX₁, hX₁u, hX₁a, hL, hcellE⟩ := exists_part hG hH hgG
    (by positivity : 0 < ε / 20) (by linarith) (by positivity : 0 < η / 128)
  have hX₁f : volume X₁ ≠ ∞ := ne_top_of_le_ne_top volume_unitSq_ne_top (measure_mono hX₁u)
  have hcell : ∀ c ∈ cells n₁, ∀ a b : ℝ, a ≤ b →
      ar (cell n₁ c ∩ G ⁻¹' Icc a b ∩ X₁) ≤ Real.pi / 4 * (1 + ε / 20) * (b - a) := by
    intro c hc a b hab
    refine ENNReal.toReal_le_of_le_ofReal (by have := sub_nonneg.2 hab; positivity) ?_
    refine (hcellE c hc _ measurableSet_Icc).trans_eq ?_
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  set C : ℝ := 4 ^ n₁ * 2
  have hC : 0 < C := by positivity
  have hall : ∀ a b : ℝ, a ≤ b → ar (G ⁻¹' Icc a b ∩ X₁) ≤ C * (b - a) := by
    intro a b hab
    have h1 := sum_ar_cell (A := G ⁻¹' Icc a b ∩ X₁) ((hG measurableSet_Icc).inter hX₁) n₁
    rw [inter_eq_right.2 (inter_subset_right.trans hX₁u)] at h1
    rw [← h1]
    calc _ ≤ ∑ c ∈ cells n₁, 2 * (b - a) := Finset.sum_le_sum fun c hc => by
          rw [← inter_assoc]
          refine (hcell c hc a b hab).trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hab))
          nlinarith [Real.pi_lt_four]
      _ = _ := by rw [Finset.sum_const, card_cells, nsmul_eq_mul]; push_cast; ring
  let T : Bool → Test := fun b => bif b then idTest else fnTest hG hX₁ hX₁u hL hC hall
  let Cen : ℝ → Set ℂ := fun d =>
    {x | Metric.closedBall x (d / 2) ⊆ unitSq ∧ ¬ GoodDisc G ε d x}
  let Good : ℕ → ℕ → Fam → Prop := fun i n F =>
    C * F.m ^ 2 ≤ (1 / 4) ^ i * ((1 / 2) ^ i * (1 / 4) ^ n) ∧ η / 8 ≤ F.total + 2 * (1 / 2) ^ i ∧
      ∀ p < F.K, ∃ x, ¬ GoodDisc G ε F.m x ∧ F.set p = Metric.closedBall x (F.m / 2) ∧
        ∃ c ∈ cells n₁, F.set p ⊆ cell n₁ c
  obtain ⟨S, hS⟩ := exists_sys T Good n₁ fun i _ n hn δ hδ => by
    set r : ℝ := (1 / 4) ^ i * ((1 / 2) ^ i * (1 / 4) ^ n) / C
    have hr : 0 < r := by positivity
    obtain ⟨F, h1, h2, h3, h4⟩ := exists_disc_fam i n n₁ hn (Cen := Cen) (fun d x hx => hx.1) hη
      hcon (lt_min hδ (Real.sqrt_pos.2 hr))
    refine ⟨F, h1, h2.trans (min_le_left _ _), ?_, h3, fun p hp => ?_⟩
    · have h5 := pow_le_pow_left₀ h1.m_pos.le (h2.trans (min_le_right _ _)) 2
      rw [Real.sq_sqrt hr.le, le_div_iff₀ hC] at h5
      linarith
    · obtain ⟨x, hx, h5⟩ := h4 p hp
      exact ⟨x, hx.2, h5⟩
  have hhalf := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hid := S.ae_density_id (t := true) rfl
  set φ : ℝ := 1 - ε / 20
  have hφ : 0 < φ := by simp only [φ]; linarith
  have hφ1 : φ < 1 := by simp only [φ]; linarith
  have hden : ∀ᵐ p ∂Sys.PP, S.pt p.1 p.2 ∈ X₁ →
      UpperDensityLE (S.mu p.1) (fun x => (G x : ℂ)) X₁ (1 / 2) φ (S.pt p.1 p.2) := by
    filter_upwards [S.ae_upperDensity false] with p hp hpX
    refine hp hpX φ hφ.le ?_
    filter_upwards [eventually_ge_atTop 1] with i hi V hV D hD hVD
    exact S.be_le_of_discs hε hε1 hG hX₁ hX₁f hC hall hcell (hS i hi).1.1 (hS i hi).1.2.2
      (S.sta_V p.1 p.2 i) hV hD hVD
  set J : Set ℕ := {i | 1 ≤ i}
  have hpos : Sys.PP {p | S.Hit J p.1 p.2 ∧ S.pt p.1 p.2 ∈ X₁} ≠ 0 := by
    intro h0
    have h1 : ENNReal.ofReal (1 / 2 * (η / 16)) ≤ Sys.PP {p | S.Hit J p.1 p.2} := by
      refine S.le_prob_hit ?_
      have h2 : ∀ᶠ i in atTop, 2 * (1 / 2 : ℝ) ^ i < η / 16 := by
        have := hhalf.const_mul 2
        rw [mul_zero] at this
        exact this.eventually (gt_mem_nhds (by positivity))
      refine (h2.and (eventually_ge_atTop 1)).frequently.mono fun i hi => ⟨hi.2, ?_⟩
      have := (hS i hi.2).1.2.1
      linarith [hi.1]
    have h2 : Sys.PP {p | S.pt p.1 p.2 ∈ X₁ᶜ} ≤ 2 * ENNReal.ofReal (η / 128) := by
      refine Sys.prob_prod_le (S.measurable_pt hX₁.compl) fun z => ?_
      refine (S.prob_pt_le z hX₁.compl).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
      exact hX₁a.le
    have h3 : Sys.PP {p | S.Hit J p.1 p.2} ≤ Sys.PP {p | S.pt p.1 p.2 ∈ X₁ᶜ} := by
      refine (measure_mono (t := {p | S.Hit J p.1 p.2 ∧ S.pt p.1 p.2 ∈ X₁} ∪
        {p | S.pt p.1 p.2 ∈ X₁ᶜ}) fun p hp => ?_).trans ((measure_union_le _ _).trans
          (by rw [h0, zero_add]))
      by_cases h : S.pt p.1 p.2 ∈ X₁
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr h
    have h4 := h1.trans (h3.trans h2)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    linarith
  have himgle : ∀ ω, ∀ Zs : Set (ℕ → unitInterval),
      (∀ z ∈ Zs, ∀ᶠ i in atTop, S.pt ω z ∈ S.P i (S.sta ω z i)) → (∀ z ∈ Zs, S.Hit J ω z) →
      μH[1] (S.pt ω '' Zs) ≤ PZ {z | S.Hit J ω z} := by
    intro ω Zs h1 h2
    have h3 := S.image_hausdorff_le (f := id) one_pos zero_le_one (J := J) (fun i hi => by
      have hm := (S.valid i).m_pos
      refine ⟨(S.F i).m, hm.le, by rw [Real.rpow_one, one_mul], fun p hp x hx y hy => ?_⟩
      obtain ⟨v, -, hv, -⟩ := (hS i hi).1.2.2 p hp
      rw [hv] at hx hy
      refine (dist_triangle_right _ _ v).trans ?_
      have h4 := Metric.mem_closedBall.1 hx
      have h5 := Metric.mem_closedBall.1 hy
      simp only [id]
      linarith) ω h1 h2
    rwa [image_id, ENNReal.ofReal_one, one_mul] at h3
  obtain ⟨ω, Zs, hZm, hZ, hZp, hZ0⟩ := S.exists_good hid hgG hX₁
    (Q := fun p => (∀ᶠ i in atTop, S.pt p.1 p.2 ∈ S.P i (S.sta p.1 p.2 i)) ∧
      UpperDensityLE (S.mu p.1) id unitSq 1 1 (S.pt p.1 p.2) ∧ S.pt p.1 p.2 ∈ unitSq ∧
      (S.pt p.1 p.2 ∈ X₁ →
        UpperDensityLE (S.mu p.1) (fun x => (G x : ℂ)) X₁ (1 / 2) φ (S.pt p.1 p.2)))
    (by filter_upwards [S.ae_mem_piece, hid, S.ae_mem_unitSq, hden] with p h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩) hpos fun ω Zs hZ => ne_top_of_le_ne_top (measure_ne_top _ _)
      (himgle ω Zs (fun z hz => (hZ z hz).1.1) fun z hz => (hZ z hz).2)
  set A : Set (ℕ → unitInterval) := {z | S.pt ω z ∈ X₁}
  have hA : MeasurableSet A := S.measurable_pt_right ω hX₁
  set E := S.pt ω '' Zs
  have hEin : E ∩ X₁ = S.pt ω '' (Zs ∩ A) := (image_inter_preimage _ _ _).symm
  have hEout : E \ X₁ = S.pt ω '' (Zs \ A) := by
    rw [Set.sdiff_eq, Set.sdiff_eq]; exact (image_inter_preimage _ _ X₁ᶜ).symm
  have hZe : ∀ z ∈ Zs, UpperDensityLE (S.mu ω) id unitSq 1 1 (S.pt ω z) :=
    fun z hz => (hZ z hz).1.2.1
  have hout : PZ (Zs \ A) ≤ μH[1] (E \ X₁) := by
    have h1 := (S.measure_branches_le ω (Zs \ A)).trans (le_hausdorff_of_density (f := id)
      (Y := unitSq) one_pos one_pos (image_subset_iff.2 fun z hz => (hZ z hz.1).1.2.2.1)
      (forall_mem_image.2 fun z hz => hZe z hz.1))
    rwa [ENNReal.ofReal_one, one_mul, image_id, ← hEout] at h1
  have htot : μH[1] E ≤ PZ Zs := by
    rw [hZp]; exact himgle ω Zs (fun z hz => (hZ z hz).1.1) fun z hz => (hZ z hz).2.1
  have hin : μH[1] (E ∩ X₁) ≤ PZ (Zs ∩ A) := by
    rw [← measure_inter_add_sdiff E hX₁, ← measure_inter_add_sdiff Zs hA] at htot
    exact ENNReal.le_of_add_le_add_right (measure_ne_top _ _) ((add_le_add le_rfl hout).trans htot)
  have hlow := (S.measure_branches_le ω (Zs ∩ A)).trans
    (le_hausdorff_of_density (f := fun x => (G x : ℂ)) (Y := X₁) (α := 1 / 2) (by norm_num) hφ
      (image_subset_iff.2 fun z hz => hz.2)
      (forall_mem_image.2 fun z hz => (hZ z hz.1).1.2.2.2 hz.2))
  have himg : G '' (S.pt ω '' (Zs ∩ A)) = g '' (S.pt ω '' (Zs ∩ A)) :=
    image_congr (forall_mem_image.2 fun z hz => ((hZ z hz.1).2.2).symm)
  rw [hausdorff_image_ofReal, himg, hH, ← hEin] at hlow
  have h1 : PZ (Zs ∩ A) < PZ (Zs ∩ A) := by
    calc PZ (Zs ∩ A) ≤ ENNReal.ofReal φ * PZ (Zs ∩ A) := hlow.trans (mul_le_mul_right hin _)
      _ < 1 * PZ (Zs ∩ A) := by
          rw [ENNReal.mul_lt_mul_iff_left hZ0 (measure_ne_top _ _)]
          rwa [ENNReal.ofReal_lt_one]
      _ = _ := one_mul _
  exact lt_irrefl _ h1

end HausdorffMeasuresPlaneLine
