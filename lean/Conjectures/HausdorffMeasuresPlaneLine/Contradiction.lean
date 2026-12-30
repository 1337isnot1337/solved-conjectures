import Conjectures.HausdorffMeasuresPlaneLine.ThreeDiscs

/-!
# The contradiction

No function that maps `μH[1]` in the plane to `μH[1/2]` on the line agrees with a Borel function in
the construction.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

/-- The vertices of an equilateral triangle of side `d / 2`. -/
noncomputable def vert (d : ℝ) : Fin 3 → ℂ := ![0, ⟨d / 2, 0⟩, ⟨d / 4, √3 * d / 4⟩]

theorem dist_vert {d : ℝ} (hd : 0 < d) : ∀ j k : Fin 3, j ≠ k →
    dist (vert d j) (vert d k) = d / 2 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have key : ∀ z : ℂ, z.re * z.re + z.im * z.im = (d / 2) ^ 2 → ‖z‖ = d / 2 := fun z hz => by
    rw [Complex.norm_def, Complex.normSq_apply, hz, Real.sqrt_sq (by positivity)]
  have h01 : dist (vert d 0) (vert d 1) = d / 2 := by
    rw [dist_eq_norm]; refine key _ ?_
    simp [vert]; ring
  have h02 : dist (vert d 0) (vert d 2) = d / 2 := by
    rw [dist_eq_norm]; refine key _ ?_
    simp [vert]; linear_combination d ^ 2 / 16 * h3
  have h12 : dist (vert d 1) (vert d 2) = d / 2 := by
    rw [dist_eq_norm]; refine key _ ?_
    simp [vert]; linear_combination d ^ 2 / 16 * h3
  intro j k hjk
  fin_cases j <;> fin_cases k <;> first
    | exact absurd rfl hjk
    | exact h01
    | exact h02
    | exact h12
    | exact (dist_comm _ _).trans h01
    | exact (dist_comm _ _).trans h02
    | exact (dist_comm _ _).trans h12

theorem norm_vert_le {d : ℝ} (hd : 0 < d) (j : Fin 3) : ‖vert d j‖ ≤ d / 2 := by
  by_cases h : j = 0
  · subst h
    rw [show vert d 0 = 0 from rfl, norm_zero]
    positivity
  · have h1 := dist_vert hd j 0 h
    rw [dist_eq_norm, show vert d 0 = 0 from rfl, sub_zero] at h1
    exact h1.le

theorem quarter_pi_bound {X Y : ℝ} (hY : 0 ≤ Y) (h : -Y ≤ Real.pi / 4 * X) : -(4 / 3 * Y) ≤ X := by
  by_contra hc
  push Not at hc
  nlinarith [Real.pi_gt_three]

theorem ar_le_add {A S R₁ R₂ : Set ℂ} (h : A ⊆ S ∪ (R₁ ∪ R₂)) (hS : volume S ≠ ∞)
    (h₁ : volume R₁ ≠ ∞) (h₂ : volume R₂ ≠ ∞) : ar A ≤ ar S + (ar R₁ + ar R₂) :=
  (ar_mono h (measure_union_ne_top hS (measure_union_ne_top h₁ h₂))).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))

/-- Three good discs in the position of `vert` cannot exist. -/
theorem no_three_discs {G : ℂ → ℝ} {X₁ Q : Set ℂ} (hQf : volume Q ≠ ∞)
    (hq : ∀ S : Set ℝ, MeasurableSet S → volume S ≠ ∞ →
      ar (Q ∩ G ⁻¹' S ∩ X₁) ≤ Real.pi / 4 * (1 + 1 / 1000) * volume.real S)
    {d : ℝ} (hd : 0 < d) {x : ℂ} (hB : ∀ j, Metric.closedBall (x + vert d j) (d / 2) ⊆ Q)
    (hgood : ∀ j, GoodDisc G (1 / 1000) d (x + vert d j))
    (hX : ∀ j, ar (Metric.closedBall (x + vert d j) (d / 2) \ X₁) ≤ 1 / 1000 * d ^ 2) : False := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hD : 0 < d ^ 2 := by positivity
  choose a b hab hlen hU using hgood
  let B : Fin 3 → Set ℂ := fun j => Metric.closedBall (x + vert d j) (d / 2)
  let U : Fin 3 → Set ℝ := fun j => Icc (a j) (b j)
  let Sg : Fin 3 → Set ℂ := fun j => B j ∩ G ⁻¹' U j ∩ X₁
  have hBf : ∀ j, volume (B j) ≠ ∞ := fun j => measure_closedBall_lt_top.ne
  have hUf : ∀ j, volume (U j) ≠ ∞ := fun j => measure_Icc_lt_top.ne
  have hUm : ∀ j, MeasurableSet (U j) := fun j => measurableSet_Icc
  have hBa : ∀ j, ar (B j) = Real.pi / 4 * d ^ 2 := fun j => ar_disc _ hd.le
  have hRf : ∀ j, volume (B j \ Sg j) ≠ ∞ := fun j =>
    ne_top_of_le_ne_top (hBf j) (measure_mono sdiff_subset)
  have hSf : ∀ j, volume (Sg j) ≠ ∞ := fun j =>
    ne_top_of_le_ne_top (hBf j) (measure_mono (inter_subset_left.trans inter_subset_left))
  have hR : ∀ j, ar (B j \ Sg j) ≤ 1 / 500 * d ^ 2 := fun j => by
    have h1 : ar (B j \ Sg j) ≤ ar ((B j \ G ⁻¹' U j) ∪ (B j \ X₁)) := by
      refine ar_mono (fun y hy => ?_) (measure_union_ne_top
        (ne_top_of_le_ne_top (hBf j) (measure_mono sdiff_subset))
        (ne_top_of_le_ne_top (hBf j) (measure_mono sdiff_subset)))
      by_cases h : y ∈ X₁
      · exact Or.inl ⟨hy.1, fun h' => hy.2 ⟨⟨hy.1, h'⟩, h⟩⟩
      · exact Or.inr ⟨hy.1, h⟩
    have h2 := h1.trans (measureReal_union_le _ _)
    have h3 := hU j
    have h4 := hX j
    simp only [ar] at h2 h3 h4 ⊢
    linarith
  have hQm : ∀ S : Set ℝ, volume (Q ∩ G ⁻¹' S ∩ X₁) ≠ ∞ := fun S =>
    ne_top_of_le_ne_top hQf (measure_mono (inter_subset_left.trans inter_subset_left))
  set lam : ℝ := ar (B 0 ∩ B 1)
  have hdist : ∀ j k, j ≠ k → dist (x + vert d j) (x + vert d k) = d / 2 := fun j k h => by
    rw [dist_add_left]; exact dist_vert hd j k h
  have hlam : ∀ j k, j ≠ k → ar (B j ∩ B k) = lam := fun j k h =>
    ar_overlap ((hdist j k h).trans (hdist 0 1 (by decide)).symm)
      (dist_pos.1 (by rw [hdist j k h]; positivity)) _
  obtain ⟨hl1, hl2⟩ := overlap_bounds hd (hdist 0 1 (by decide))
  change Real.pi / 16 * d ^ 2 ≤ lam at hl1
  change lam ≤ _ at hl2
  set κ : ℝ := 1 - 4 * lam / (Real.pi * d ^ 2)
  have hκ : lam = Real.pi / 4 * (1 - κ) * d ^ 2 := by simp only [κ]; field_simp; ring
  have hκ1 : 4 / 25 ≤ κ := by
    rw [hκ] at hl2
    have h1 : Real.pi / 4 * d ^ 2 * (4 / 25) ≤ Real.pi / 4 * d ^ 2 * κ := by linarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hκ2 : κ ≤ 3 / 4 := by
    rw [hκ] at hl1
    have h1 : Real.pi / 4 * d ^ 2 * κ ≤ Real.pi / 4 * d ^ 2 * (3 / 4) := by linarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hUr : ∀ j, volume.real (U j) = b j - a j := fun j => Real.volume_real_Icc_of_le (hab j)
  have hS : ∀ j, Sg j ⊆ Q ∩ G ⁻¹' U j ∩ X₁ := fun j y hy => ⟨⟨hB j hy.1.1, hy.1.2⟩, hy.2⟩
  have hl : ∀ j, (1 - 1 / 50) * d ^ 2 ≤ b j - a j := by
    intro j
    have h1 : ar (B j) ≤ ar (Sg j) + ar (B j \ Sg j) := by
      have := ar_le_add (A := B j) (S := Sg j) (R₁ := B j \ Sg j) (R₂ := ∅) (fun y hy => by
        by_cases h : y ∈ Sg j
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨hy, h⟩)) (hSf j) (hRf j) (by simp)
      rwa [show ar ∅ = 0 by simp [ar], add_zero] at this
    have h2 := (ar_mono (hS j) (hQm _)).trans (hq _ (hUm j) (hUf j))
    rw [hUr] at h2
    rw [hBa] at h1
    have h3 := hR j
    have h4 := quarter_pi_bound (X := (1 + 1 / 1000) * (b j - a j) - d ^ 2) (Y := 1 / 500 * d ^ 2)
      (by positivity) (by linarith)
    linarith
  refine intervals_impossible (κ := κ) (e := 1 / 50) hD (by linarith) (by norm_num) hl
    fun j k hjk => ?_
  set J : ℝ := volume.real (U j ∩ U k)
  have hJ : J = max (min (b j) (b k) - max (a j) (a k)) 0 := by
    simp only [J, U]
    rw [Icc_inter_Icc, Real.volume_real_Icc]
  have hJu : volume.real (U j ∪ U k) + J = (b j - a j) + (b k - a k) := by
    rw [← hUr, ← hUr]
    exact measureReal_union_add_inter (hUm k) (hUf j) (hUf k)
  have hRj := hR j
  have hRk := hR k
  have hlow : (1 - κ - 1 / 50) * d ^ 2 ≤ J := by
    have h1 := ar_le_add (A := B j ∩ B k) (S := Sg j ∩ Sg k) (R₁ := B j \ Sg j) (R₂ := B k \ Sg k)
      (fun y hy => by
        by_cases h : y ∈ Sg j
        · by_cases h' : y ∈ Sg k
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr (Or.inr ⟨hy.2, h'⟩)
        · exact Or.inr (Or.inl ⟨hy.1, h⟩))
      (ne_top_of_le_ne_top (hSf j) (measure_mono inter_subset_left)) (hRf j) (hRf k)
    have h2 := (ar_mono (B := Q ∩ G ⁻¹' (U j ∩ U k) ∩ X₁)
      (fun y (hy : y ∈ Sg j ∩ Sg k) => ⟨⟨hB j hy.1.1.1, hy.1.1.2, hy.2.1.2⟩, hy.1.2⟩)
      (hQm _)).trans (hq _ ((hUm j).inter (hUm k))
        (ne_top_of_le_ne_top (hUf j) (measure_mono inter_subset_left)))
    rw [hlam j k hjk, hκ] at h1
    change _ ≤ _ * J at h2
    have h4 := quarter_pi_bound (X := (1 + 1 / 1000) * J - (1 - κ) * d ^ 2)
      (Y := 1 / 250 * d ^ 2) (by positivity) (by linarith)
    nlinarith
  have hhigh : J ≤ (1 - κ + 1 / 50) * d ^ 2 := by
    have h0 : ar (B j ∪ B k) + ar (B j ∩ B k) = ar (B j) + ar (B k) :=
      measureReal_union_add_inter Metric.isClosed_closedBall.measurableSet (hBf j) (hBf k)
    have h1 := ar_le_add (A := B j ∪ B k) (S := Sg j ∪ Sg k) (R₁ := B j \ Sg j) (R₂ := B k \ Sg k)
      (fun y hy => by
        by_cases h : y ∈ Sg j ∪ Sg k
        · exact Or.inl h
        · refine Or.inr ?_
          rcases hy with hy | hy
          · exact Or.inl ⟨hy, fun h' => h (Or.inl h')⟩
          · exact Or.inr ⟨hy, fun h' => h (Or.inr h')⟩)
      (measure_union_ne_top (hSf j) (hSf k)) (hRf j) (hRf k)
    have h2 := (ar_mono (A := Sg j ∪ Sg k) (B := Q ∩ G ⁻¹' (U j ∪ U k) ∩ X₁)
      (union_subset (fun y hy => ⟨⟨hB j hy.1.1, Or.inl hy.1.2⟩, hy.2⟩)
        fun y hy => ⟨⟨hB k hy.1.1, Or.inr hy.1.2⟩, hy.2⟩)
      (hQm _)).trans (hq _ ((hUm j).union (hUm k)) (measure_union_ne_top (hUf j) (hUf k)))
    rw [hlam j k hjk, hBa, hBa, hκ] at h0
    have h4 := quarter_pi_bound (X := (1 + 1 / 1000) * volume.real (U j ∪ U k) -
      (1 + κ) * d ^ 2) (Y := 1 / 250 * d ^ 2) (by positivity) (by linarith)
    have h5 := hlen j
    have h6 := hlen k
    nlinarith
  have hJ0 : 0 < J := lt_of_lt_of_le (mul_pos (by linarith) hD) hlow
  have hJe : J = min (b j) (b k) - max (a j) (a k) := by
    rw [hJ] at hJ0 ⊢
    rcases max_choice (min (b j) (b k) - max (a j) (a k)) 0 with h | h
    · exact h
    · rw [h] at hJ0; exact absurd hJ0 (lt_irrefl _)
  rw [← hJe]
  exact ⟨hhigh, hlow⟩

/-- The main contradiction. -/
theorem not_agrees {g G : ℂ → ℝ} (hG : Measurable G)
    (hH : ∀ A : Set ℂ, μH[1 / 2] (g '' A) = μH[1] A) : ¬ Agrees g G := by
  intro hgG
  obtain ⟨n, L, X₁, hX₁, hX₁u, hX₁a, -, hcellE⟩ := exists_part hG hH hgG
    (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 10000)
  have ht : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 10) := ENNReal.ofReal_pos.2 (by norm_num)
  obtain ⟨d, ⟨hC, hM⟩, hd⟩ := (((eventually_good hG hH hgG (by norm_num : (0 : ℝ) < 1 / 1000)
    (by norm_num) (by norm_num : (0 : ℝ) < 1 / 10)).frequently.and_eventually (eventually_margin n ht)
      ).and_eventually eventually_mem_nhdsWithin).exists
  have hd : 0 < d := hd
  set N : Set ℂ := unitSq \ X₁
  have hN : MeasurableSet N := measurableSet_unitSq.diff hX₁
  have hNv : volume N ≤ ENNReal.ofReal (1 / 10000) := by
    rw [← ofReal_ar (ne_top_of_le_ne_top volume_unitSq_ne_top (measure_mono sdiff_subset))]
    exact ENNReal.ofReal_le_ofReal hX₁a.le
  set M : Set ℂ := {x ∈ unitSq | ¬ ∃ c ∈ cells n, Metric.closedBall x d ⊆ cell n c}
  set C : Set ℂ := {x | Metric.closedBall x (d / 2) ⊆ unitSq ∧ ¬ GoodDisc G (1 / 1000) d x}
  set E : Set ℂ := {x | ENNReal.ofReal (1 / 1000 * d ^ 2) ≤
    volume (Metric.closedBall x (d / 2) ∩ N)}
  have hE : volume E ≤ ENNReal.ofReal (1 / 10) := by
    refine (volume_bad_centres hN hd (by norm_num)).trans ((mul_le_mul_right hNv _).trans ?_)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  obtain ⟨x, hx, hxb⟩ : ∃ x ∈ unitSq, x ∉ M ∪ ⋃ j : Fin 3, (fun x => x + vert d j) ⁻¹' (C ∪ E) := by
    by_contra hc
    push Not at hc
    have h1 : ∀ j : Fin 3, volume ((fun x => x + vert d j) ⁻¹' (C ∪ E)) ≤
        ENNReal.ofReal (1 / 5) := fun j => by
      rw [measure_preimage_add_right]
      refine (measure_union_le _ _).trans ((add_le_add hC.le hE).trans ?_)
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    have h2 : volume unitSq ≤ ENNReal.ofReal (7 / 10) := by
      refine (measure_mono hc).trans ((measure_union_le _ _).trans ((add_le_add hM.le
        ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ => h1 j))).trans ?_))
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    rw [← ofReal_ar volume_unitSq_ne_top, ar_unitSq,
      ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h2
    norm_num at h2
  have hxM : ∃ c ∈ cells n, Metric.closedBall x d ⊆ cell n c := by
    by_contra h
    exact hxb (Or.inl ⟨hx, h⟩)
  obtain ⟨c, hc, hxc⟩ := hxM
  have hB : ∀ j, Metric.closedBall (x + vert d j) (d / 2) ⊆ cell n c := fun j => by
    refine (Metric.closedBall_subset_closedBall' ?_).trans hxc
    rw [dist_eq_norm, add_sub_cancel_left]
    linarith [norm_vert_le hd j]
  have hxj : ∀ j, x + vert d j ∉ C ∪ E := fun j h => hxb (Or.inr (mem_iUnion.2 ⟨j, h⟩))
  refine no_three_discs (G := G) (X₁ := X₁) (volume_cell_ne_top n c) (fun S hS hSf => ?_) hd hB
    (fun j => ?_) fun j => ?_
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((hcellE c hc S hS).trans_eq ?_)
    rw [← ofReal_measureReal hSf, ← ENNReal.ofReal_mul (by positivity)]
  · by_contra h
    exact hxj j (Or.inl ⟨(hB j).trans (cell_subset_unitSq hc), h⟩)
  · have h1 : volume (Metric.closedBall (x + vert d j) (d / 2) ∩ N) <
        ENNReal.ofReal (1 / 1000 * d ^ 2) := not_le.1 fun h => hxj j (Or.inr h)
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono fun y hy => ?_).trans h1.le)
    exact ⟨hy.1, cell_subset_unitSq hc (hB j hy.1), hy.2⟩

end HausdorffMeasuresPlaneLine
