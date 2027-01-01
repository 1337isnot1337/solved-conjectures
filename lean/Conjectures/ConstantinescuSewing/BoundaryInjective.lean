import Conjectures.ConstantinescuSewing.BoundaryExtension

/-!
# The boundary extension is a homeomorphism

The boundary extension of the inverse conformal map is injective on the closed disc, and its values
on the circle are exactly the boundary points, including `∞`.
-/

open Set Filter Topology Metric Complex

namespace ConstantinescuSewing

private lemma double_value_aux {m : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn m (Icc a b))
    (he : m a = m b) {z : ℝ} (hz : z ∈ Ioo a b) (hz2 : m a < m z) {P : Set ℝ} (hP : P.Countable) :
    ∃ v ∉ P, ∃ x ∈ Ioo a b, ∃ y ∈ Ioo a b, x ≠ y ∧ m x = v ∧ m y = v := by
  obtain ⟨v, hv, hvP⟩ : ∃ v ∈ Ioo (m a) (m z), v ∉ P := by
    by_contra hcon
    push Not at hcon
    exact absurd (hP.mono hcon) (by
      rw [← Cardinal.le_aleph0_iff_set_countable, not_le, Cardinal.mk_Ioo_real hz2]
      exact Cardinal.aleph0_lt_continuum)
  obtain ⟨x, hx, hx2⟩ := intermediate_value_Ioo hz.1.le (hc.mono (Icc_subset_Icc_right hz.2.le)) hv
  obtain ⟨y, hy, hy2⟩ := intermediate_value_Ioo' hz.2.le
    (hc.mono (Icc_subset_Icc_left hz.1.le)) (show v ∈ Ioo (m b) (m z) from he ▸ hv)
  exact ⟨v, hvP, x, ⟨hx.1, hx.2.trans hz.2⟩, y, ⟨hz.1.trans hy.1, hy.2⟩,
    (hx.2.trans hy.1).ne, hx2, hy2⟩

/-- A nonconstant continuous function with equal end values takes some value outside a given
countable set twice. -/
private lemma double_value {m : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn m (Icc a b))
    (he : m a = m b) (hne : ∃ z ∈ Ioo a b, m z ≠ m a) {P : Set ℝ} (hP : P.Countable) :
    ∃ v ∉ P, ∃ x ∈ Ioo a b, ∃ y ∈ Ioo a b, x ≠ y ∧ m x = v ∧ m y = v := by
  obtain ⟨z, hz, hz2⟩ := hne
  rcases lt_or_gt_of_ne hz2 with h | h
  · obtain ⟨v, hv, x, hx, y, hy, hxy, h1, h2⟩ := double_value_aux (m := fun x => -m x) hc.neg
      (by simp [he]) hz (by simpa using h) (hP.image Neg.neg)
    refine ⟨-v, fun h => hv ⟨-v, h, neg_neg v⟩, x, hx, y, hy, hxy, ?_, ?_⟩ <;> linarith
  · exact double_value_aux hc he hz h hP

/-- A real coordinate on the extended real line without the point `τ`. -/
private noncomputable def coord (τ : ℝ) (t : OnePoint ℝ) : ℝ :=
  OnePoint.elim t 0 (fun s => (s - τ)⁻¹)

private lemma coord_inj {τ : ℝ} {s t : OnePoint ℝ} (hs : s ≠ τ) (ht : t ≠ τ)
    (h : coord τ s = coord τ t) : s = t := by
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => rfl
    | coe t =>
      simp only [coord, OnePoint.elim_infty, OnePoint.elim_some] at h
      exact absurd (by rw [sub_eq_zero.1 (inv_eq_zero.1 h.symm)]) ht
  | coe s =>
    induction t using OnePoint.rec with
    | infty =>
      simp only [coord, OnePoint.elim_infty, OnePoint.elim_some] at h
      exact absurd (by rw [sub_eq_zero.1 (inv_eq_zero.1 h)]) hs
    | coe t =>
      simp only [coord, OnePoint.elim_some] at h
      have := inv_injective h
      rw [show s = t by linarith]

private lemma coord_cont {τ : ℝ} {t : OnePoint ℝ} (ht : t ≠ τ) : ContinuousAt (coord τ) t := by
  induction t using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact]
    have h1 : Tendsto (fun s : ℝ => s - τ) (cocompact ℝ) (cocompact ℝ) :=
      (Homeomorph.subRight τ).isClosedEmbedding.tendsto_cocompact
    rw [← Metric.cobounded_eq_cocompact] at h1 ⊢
    exact tendsto_inv₀_cobounded.comp h1
  | coe s =>
    rw [OnePoint.continuousAt_coe]
    have : s - τ ≠ 0 := fun h => ht (by rw [sub_eq_zero.1 h])
    exact ContinuousAt.inv₀ (by fun_prop) this

private lemma exists_angle {b e : ℂ} (hb : ‖b‖ = 1) (he : ‖e‖ = 1) (hne : e ≠ b) :
    ∃ θ ∈ Ioo 0 (2 * Real.pi), e = b * exp (θ * I) := by
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hb]; exact one_ne_zero)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, exp (θ * I) = e / b :=
    (norm_eq_one_iff _).1 (by rw [norm_div, he, hb, div_one])
  obtain ⟨n, hn1, hn2⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos θ 0).exists
  have h1 : e = b * exp ((θ - n • (2 * Real.pi) : ℝ) * I) := by
    have : ((θ - n • (2 * Real.pi) : ℝ) * I : ℂ) = θ * I - n * (2 * Real.pi * I) := by
      simp only [zsmul_eq_mul]; push_cast; ring
    rw [this, Complex.exp_sub, exp_int_mul_two_pi_mul_I, div_one, hθ]
    field_simp
  refine ⟨_, ⟨lt_of_le_of_ne hn1 fun h => hne ?_, by simpa using hn2⟩, h1⟩
  rw [h1, ← h]; simp

private lemma angle_inj {b : ℂ} (hb : ‖b‖ = 1) {x y : ℝ} (hx : x ∈ Ioo 0 (2 * Real.pi))
    (hy : y ∈ Ioo 0 (2 * Real.pi)) (h : b * exp (x * I) = b * exp (y * I)) : x = y := by
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hb]; exact one_ne_zero)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hb0 h)
  have h2 : x = y + n * (2 * Real.pi) := by
    have := congrArg im hn
    simpa using this
  have hp := Real.two_pi_pos
  have h3 : (n : ℝ) < 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith [hx.2, hy.1]
  have h4 : (-1 : ℝ) < n := by
    by_contra hcon
    push Not at hcon
    nlinarith [hx.1, hy.2]
  have h5 : n = 0 := by
    have h3' : n < 1 := by exact_mod_cast h3
    have h4' : -1 < n := by exact_mod_cast h4
    omega
  rw [h2, h5]; simp

variable {D : Set ℂ} {σ : ℝ → ℂ} {Q : Set ℝ} {f g : ℂ → ℂ}

/-- **Carathéodory's theorem** for the domains in `CutDomain`, in bounded coordinates. -/
theorem CutDomain.exists_extension (h : CutDomain D σ Q) (m : DiscMap D f g) :
    ∃ H : ℂ → ℂ, ContinuousOn H (closedBall 0 1) ∧ InjOn H (closedBall 0 1) ∧
      (∀ y ∈ ball (0 : ℂ) 1, H y = J (g y)) ∧
      (∀ e : ℂ, ‖e‖ = 1 → ∃ t, H e = shat σ t) ∧
      (∀ t, ∃ e : ℂ, ‖e‖ = 1 ∧ H e = shat σ t) := by
  set H := extendFrom (ball (0 : ℂ) 1) (fun y => J (g y)) with hHdef
  have hJg : ContinuousOn (fun y => J (g y)) (ball 0 1) := fun y hy =>
    (J_cont (h.re_pos _ (m.mg hy)).le).comp_continuousWithinAt (m.dg.continuousOn y hy)
  have hJgd : DifferentiableOn ℂ (fun y => J (g y)) (ball 0 1) :=
    DifferentiableOn.fun_inv (m.dg.add_const 1) fun y hy => J_ne (h.re_pos _ (m.mg hy)).le
  have hb : ∀ y ∈ ball (0 : ℂ) 1, H y = J (g y) := extendFrom_extends hJg
  have hlim : ∀ e ∈ closedBall (0 : ℂ) 1, ∃ c, Tendsto (fun y => J (g y)) (𝓝[ball 0 1] e) (𝓝 c) := by
    intro e he
    rcases (show ‖e‖ ≤ 1 by simpa using he).lt_or_eq with h1 | h1
    · exact ⟨_, hJg e (by simpa using h1)⟩
    · exact h.exists_limit m h1
  have hcl : closedBall (0 : ℂ) 1 ⊆ closure (ball 0 1) := by rw [closure_ball _ one_ne_zero]
  have hc : ContinuousOn H (closedBall 0 1) := continuousOn_extendFrom hcl hlim
  have hs : ∀ e : ℂ, ‖e‖ = 1 → ∃ t, H e = shat σ t ∧ ∀ τ : ℝ, t = τ → ∀ δ χ G,
      LocalData D σ f g τ δ χ G → e = exp (I * G τ) := by
    intro e he
    have := neBot_ball he.le
    have h1 := (tendsto_extendFrom (h.exists_limit m he)).mapClusterPt
    rcases h.cluster m he h1 with h2 | ⟨τ, h2, h3⟩
    · exact ⟨OnePoint.infty, h2, fun τ hτ => absurd hτ (OnePoint.infty_ne_coe τ)⟩
    · refine ⟨τ, h2, fun τ' hτ' => ?_⟩
      obtain rfl := OnePoint.coe_injective hτ'
      exact h3
  have hnorm : ∀ {τ δ χ G}, LocalData D σ f g τ δ χ G → ‖exp (I * G τ)‖ = 1 := by
    intro τ δ χ G hl
    rw [norm_exp]; simp [hl.real τ (mem_ball_self hl.pos)]
  have hreg : ∀ {τ δ χ G}, LocalData D σ f g τ δ χ G → H (exp (I * G τ)) = J (σ τ) := by
    intro τ δ χ G hl
    refine extendFrom_eq (hcl (by simpa using (hnorm hl).le)) ?_
    exact (J_cont (h.re_nonneg τ)).tendsto.comp hl.tendsto_g
  have hemb : IsClosedEmbedding (shat σ) := h.shat_cont.isClosedEmbedding h.shat_inj
  have hsurj : ∀ t, ∃ e : ℂ, ‖e‖ = 1 ∧ H e = shat σ t := by
    have hK : IsClosed (H '' sphere 0 1) :=
      ((isCompact_sphere _ _).image_of_continuousOn (hc.mono sphere_subset_closedBall)).isClosed
    have hK2 : IsClosed (shat σ ⁻¹' (H '' sphere 0 1)) := hK.preimage h.shat_cont
    have hd : DenseRange (fun τ : (Qᶜ : Set ℝ) => ((τ : ℝ) : OnePoint ℝ)) :=
      OnePoint.denseRange_coe.comp (h.countable.dense_compl ℝ).denseRange_val OnePoint.continuous_coe
    have h1 : range (fun τ : (Qᶜ : Set ℝ) => ((τ : ℝ) : OnePoint ℝ)) ⊆
        shat σ ⁻¹' (H '' sphere 0 1) := by
      rintro _ ⟨⟨τ, hτ⟩, rfl⟩
      obtain ⟨δ, χ, G, hl⟩ := (h.regular τ hτ).localData h.notMem m
      exact ⟨_, by simpa using hnorm hl, hreg hl⟩
    intro t
    obtain ⟨e, he, he2⟩ := (hK2.closure_subset_iff.2 h1) (hd t)
    exact ⟨e, by simpa using he, he2⟩
  have hH0 : ∀ t, H 0 ≠ shat σ t := by
    intro t ht
    rw [hb 0 (mem_ball_self one_pos)] at ht
    have hg0 := m.mg (mem_ball_self one_pos : (0 : ℂ) ∈ ball 0 1)
    induction t using OnePoint.rec with
    | infty => exact J_ne_zero (h.re_pos _ hg0).le ht
    | coe τ => exact h.notMem τ (J_inj ht ▸ hg0)
  -- injectivity on the circle
  have hinjS : ∀ e₁ e₂ : ℂ, ‖e₁‖ = 1 → ‖e₂‖ = 1 → H e₁ = H e₂ → e₁ = e₂ := by
    intro e₁ e₂ he₁ he₂ h12
    by_contra hne
    obtain ⟨t₁, ht₁, -⟩ := hs e₁ he₁
    obtain ⟨τ, hτQ, hτt⟩ : ∃ τ : ℝ, τ ∉ Q ∧ t₁ ≠ τ := by
      have h1 : (Q ∪ {s : ℝ | t₁ = s}).Countable := by
        refine h.countable.union (Set.Subsingleton.countable fun a ha b hb => ?_)
        exact OnePoint.coe_injective ((show t₁ = a from ha).symm.trans hb)
      obtain ⟨τ, hτ⟩ := (h1.dense_compl ℝ).nonempty
      exact ⟨τ, fun h => hτ (Or.inl h), fun h => hτ (Or.inr h)⟩
    obtain ⟨δ, χ, G, hl⟩ := (h.regular τ hτQ).localData h.notMem m
    set b := exp (I * G τ) with hbdef
    have hb1 : ‖b‖ = 1 := hnorm hl
    have hHb : H b = shat σ τ := hreg hl
    have hneb : ∀ e, H e = shat σ t₁ → e ≠ b := by
      rintro e he rfl
      exact hτt (h.shat_inj (he.symm.trans hHb))
    obtain ⟨θ₁, hθ₁, hθ₁'⟩ := exists_angle hb1 he₁ (hneb _ ht₁)
    obtain ⟨θ₂, hθ₂, hθ₂'⟩ := exists_angle hb1 he₂ (hneb _ (h12 ▸ ht₁))
    wlog hlt : θ₁ < θ₂ generalizing e₁ e₂ θ₁ θ₂
    · have h3 : θ₂ < θ₁ := lt_of_le_of_ne (not_lt.1 hlt) fun h3 =>
        hne (by rw [hθ₁', hθ₂', h3])
      exact this e₂ e₁ he₂ he₁ h12.symm (Ne.symm hne) (h12 ▸ ht₁) θ₂ hθ₂ hθ₂' θ₁ hθ₁ hθ₁' h3
    set γ : ℝ → ℂ := fun θ => b * exp (θ * I) with hγ
    have hγn : ∀ θ, ‖γ θ‖ = 1 := fun θ => by
      simp only [γ]; rw [norm_mul, hb1, norm_exp_ofReal_mul_I, one_mul]
    choose! t ht ht2 using hs
    have hsub : Icc θ₁ θ₂ ⊆ Ioo 0 (2 * Real.pi) := fun θ hθ =>
      ⟨hθ₁.1.trans_le hθ.1, hθ.2.trans_lt hθ₂.2⟩
    have htne : ∀ θ ∈ Icc θ₁ θ₂, t (γ θ) ≠ τ := by
      intro θ hθ h3
      have h4 := ht2 _ (hγn θ) τ h3 δ χ G hl
      have h5 : γ θ ≠ b := by
        intro h6
        have h7 : exp (θ * I) = 1 := by
          have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hb1]; exact one_ne_zero)
          exact mul_left_cancel₀ hb0 (by rw [mul_one]; exact h6)
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h7
        have h8 : θ = n * (2 * Real.pi) := by
          have := congrArg im hn
          simpa using this
        have h9 := hsub hθ
        have hp := Real.two_pi_pos
        rw [h8] at h9
        have h10 : (0 : ℝ) < n := by
          by_contra hcon; push Not at hcon; nlinarith [h9.1]
        have h11 : (n : ℝ) < 1 := by
          by_contra hcon; push Not at hcon; nlinarith [h9.2]
        have h10' : 0 < n := by exact_mod_cast h10
        have h11' : n < 1 := by exact_mod_cast h11
        omega
      exact h5 h4
    have htc : ContinuousOn (fun θ => t (γ θ)) (Icc θ₁ θ₂) := by
      rw [hemb.isEmbedding.continuousOn_iff]
      have h3 : ContinuousOn (fun θ => H (γ θ)) (Icc θ₁ θ₂) :=
        hc.comp (by fun_prop) (fun θ _ => by simpa using (hγn θ).le)
      exact h3.congr fun θ _ => (ht _ (hγn θ)).symm
    have hmc : ContinuousOn (fun θ => coord τ (t (γ θ))) (Icc θ₁ θ₂) := fun θ hθ =>
      (coord_cont (htne θ hθ)).comp_continuousWithinAt (f := fun θ => t (γ θ)) (htc θ hθ)
    have ht1 : t (γ θ₁) = t₁ := h.shat_inj (by rw [← ht _ (hγn _), ← ht₁, hθ₁'])
    have ht2' : t (γ θ₂) = t₁ := h.shat_inj (by rw [← ht _ (hγn _), ← ht₁, h12, hθ₂'])
    obtain ⟨v, hv, x, hx, y, hy, hxy, hvx, hvy⟩ := double_value hmc
      (by simp only [ht1, ht2']) (by
        by_contra hcon
        push Not at hcon
        refine hH0 t₁ (eq_center_of_arc hc (hJgd.congr hb) hb1 hlt fun θ hθ => ?_)
        have h3 := hcon θ hθ
        have h4 := coord_inj (htne θ (Ioo_subset_Icc_self hθ))
          (htne θ₁ (left_mem_Icc.2 hlt.le)) h3
        rw [← ht1, ← h4]
        exact ht _ (hγn θ)) (P := insert 0 ((fun s => (s - τ)⁻¹) '' Q))
      ((h.countable.image _).insert 0)
    have hreg2 : ∀ θ ∈ Ioo θ₁ θ₂, coord τ (t (γ θ)) = v → ∃ s : ℝ, s ∉ Q ∧ t (γ θ) = s := by
      intro θ _ hθ2
      generalize t (γ θ) = w at hθ2
      induction w using OnePoint.rec with
      | infty => exact absurd (mem_insert_iff.2 (Or.inl hθ2.symm)) hv
      | coe s =>
        exact ⟨s, fun hs => hv (mem_insert_of_mem _ ⟨s, hs, hθ2⟩), rfl⟩
    obtain ⟨s, hsQ, hs1⟩ := hreg2 x hx hvx
    have hs2 : t (γ y) = s := by
      rw [← hs1]
      exact coord_inj (htne y (Ioo_subset_Icc_self hy)) (htne x (Ioo_subset_Icc_self hx))
        (hvy.trans hvx.symm)
    obtain ⟨δ', χ', G', hl'⟩ := (h.regular s hsQ).localData h.notMem m
    have h5 := ht2 _ (hγn x) s hs1 δ' χ' G' hl'
    have h6 := ht2 _ (hγn y) s hs2 δ' χ' G' hl'
    exact hxy (angle_inj hb1 (hsub (Ioo_subset_Icc_self hx)) (hsub (Ioo_subset_Icc_self hy))
      (h5.trans h6.symm))
  have hBS : ∀ y ∈ ball (0 : ℂ) 1, ∀ t, H y ≠ shat σ t := by
    intro y hy t ht
    rw [hb y hy] at ht
    have hg0 := m.mg hy
    induction t using OnePoint.rec with
    | infty => exact J_ne_zero (h.re_pos _ hg0).le ht
    | coe τ => exact h.notMem τ (J_inj ht ▸ hg0)
  refine ⟨H, hc, ?_, hb, fun e he => ⟨_, (hs e he).choose_spec.1⟩, hsurj⟩
  intro x hx y hy hxy
  rcases (show ‖x‖ ≤ 1 by simpa using hx).lt_or_eq with h1 | h1 <;>
    rcases (show ‖y‖ ≤ 1 by simpa using hy).lt_or_eq with h2 | h2
  · have h1' : x ∈ ball (0 : ℂ) 1 := by simpa using h1
    have h2' : y ∈ ball (0 : ℂ) 1 := by simpa using h2
    rw [hb x h1', hb y h2'] at hxy
    rw [← m.fg x h1', J_inj hxy, m.fg y h2']
  · obtain ⟨t, ht, -⟩ := hs y h2
    exact absurd (hxy.trans ht) (hBS x (by simpa using h1) t)
  · obtain ⟨t, ht, -⟩ := hs x h1
    exact absurd (hxy.symm.trans ht) (hBS y (by simpa using h2) t)
  · exact hinjS x y h1 h2 hxy

end ConstantinescuSewing
