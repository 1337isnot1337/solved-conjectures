import Conjectures.VolterraValues.Entire
import Conjectures.VolterraValues.Step

/-!
# One parameter: closed polar sets

For an open set `D` of the plane and a polar set `P` that is closed in `D`, there is a holomorphic
`F` on `D × ℂ` with `F (z, 0) = 1` such that `F (z, ·)` has no zeros for `z ∈ P` and infinitely many
for `z ∈ D \ P`. No theorem of several complex variables is used. Around every
point there are arbitrarily small circles that avoid `P`, so the zeros over `P` can be pushed out
one small disc at a time with `disc_step`.
-/

open Set Metric Filter Topology

namespace VolterraValues

variable {D : Set ℂ}

lemma Fam.min_modulus {c : ℂ → ℕ → ℂ} (hc : Fam D c) {S : Set ℂ} (hS : IsCompact S) (hSD : S ⊆ D)
    {R : ℝ} (hne : ∀ z ∈ S, ∀ u, ‖u‖ ≤ R → ev (c z) u ≠ 0) :
    ∃ μ > 0, ∀ z ∈ S, ∀ u, ‖u‖ ≤ R → μ ≤ ‖ev (c z) u‖ := by
  have hcomp : IsCompact (S ×ˢ closedBall (0 : ℂ) R) := hS.prod (isCompact_closedBall _ _)
  have hcont : ContinuousOn (fun p : ℂ × ℂ => ‖ev (c p.1) p.2‖) (S ×ˢ closedBall (0 : ℂ) R) :=
    (hc.differentiableOn_ev.continuousOn.mono fun p hp => ⟨hSD hp.1, trivial⟩).norm
  rcases (S ×ˢ closedBall (0 : ℂ) R).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun z hz u hu => absurd (show (z, u) ∈ S ×ˢ closedBall (0 : ℂ) R from
      ⟨hz, mem_closedBall_zero_iff.2 hu⟩) (by rw [h]; exact notMem_empty _)⟩
  · obtain ⟨p, hp, hle⟩ := hcomp.exists_isMinOn h hcont
    exact ⟨_, norm_pos_iff.2 (hne p.1 hp.1 p.2 (mem_closedBall_zero_iff.1 hp.2)), fun z hz u hu =>
      hle (show (z, u) ∈ S ×ˢ closedBall (0 : ℂ) R from ⟨hz, mem_closedBall_zero_iff.2 hu⟩)⟩

/-- `disc_step` with the zeros that have already been removed kept away: over a compact set `V`
for `|u| ≤ R₀`, and over a part `A` of `P` for `|u| ≤ R`. -/
lemma disc_step_keep (hD : IsOpen D) {c : ℂ → ℕ → ℂ} (hc : Fam D c) {P K V A : Set ℂ}
    (hP : IsCompact P) (hPD : P ⊆ D) (hcap : DiscriminantsAndCapacity.logCapacity P = 0)
    (hK : IsCompact K) (hKD : K ⊆ D) (hV : IsCompact V) (hVD : V ⊆ D) (hA : IsCompact A)
    (hAP : A ⊆ P) {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hQ : closedBall q ρ ⊆ D) (hdisj : Disjoint (sphere q ρ) P) {R₀ R : ℝ} (hR₀ : 0 < R₀)
    (hR : 0 < R) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h D) (hh0 : ∀ z ∈ closedBall q ρ, h z ≠ 0)
    {C σ : ℝ} (hσ : 0 < σ) (hσR : σ * R₀ < 1)
    (hbd : ∀ k, ∀ ζ ∈ sphere q ρ, ∀ z ∈ K ∪ V,
      ‖h z‖ ^ k * ‖logSeq (c ζ) k‖ ≤ C * (σ * ‖h ζ‖) ^ k)
    (hVne : ∀ z ∈ V, ∀ u, ‖u‖ ≤ R₀ → ev (c z) u ≠ 0)
    (hAne : ∀ z ∈ A, ∀ u, ‖u‖ ≤ R → ev (c z) u ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c' : ℂ → ℕ → ℂ, Fam D c' ∧
      (∀ z ∈ K, ∀ u, ‖u‖ ≤ R₀ → ‖ev (c' z) u - ev (c z) u‖ ≤ ε) ∧
      (∀ z ∈ V, ∀ u, ‖u‖ ≤ R₀ → ev (c' z) u ≠ 0) ∧
      ∀ z ∈ A ∪ P ∩ closedBall q ρ, ∀ u, ‖u‖ ≤ R → ev (c' z) u ≠ 0 := by
  obtain ⟨μ₁, hμ₁, h1⟩ := hc.min_modulus hV hVD hVne
  obtain ⟨μ₂, hμ₂, h2⟩ := hc.min_modulus hA (hAP.trans hPD) hAne
  set ε' := min ε (min (μ₁ / 2) (μ₂ / 2)) with hε'
  have e1 : ε' ≤ ε := min_le_left _ _
  have e2 : ε' ≤ μ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε' ≤ μ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨c', hc', a1, a2, a3⟩ := disc_step hD hc hP hPD hcap (hK.union hV) (union_subset hKD hVD)
    hρ hQ hdisj hR₀ hR hh hh0 hσ hσR hbd (by positivity : 0 < ε')
  refine ⟨c', hc', fun z hz u hu => (a1 z (Or.inl hz) u hu).trans e1, fun z hz u hu h0 => ?_, ?_⟩
  · have h3 := a1 z (Or.inr hz) u hu
    rw [h0, zero_sub, norm_neg] at h3
    linarith [h1 z hz u hu]
  · rintro z (hz | hz) u hu h0
    · by_cases hzQ : z ∈ closedBall q ρ
      · exact a3 z ⟨hAP hz, hzQ⟩ u hu h0
      · have h3 := a2 z ⟨hAP hz, hzQ⟩ u hu
        rw [h0, zero_sub, norm_neg] at h3
        linarith [h2 z hz u hu]
    · exact a3 z hz u hu h0

/-- Every point of `D \ K` is separated from `K` by a function that is holomorphic on `D`. -/
def Separated (K D : Set ℂ) : Prop :=
  ∀ z₀ ∈ D \ K, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h D ∧ (∀ z ∈ K, ‖h z‖ ≤ 1) ∧ 1 < ‖h z₀‖

/-- **One step of the construction in one parameter.** -/
lemma planar_step (hD : IsOpen D) {c : ℂ → ℕ → ℂ} (hc : Fam D c) {P K : Set ℂ}
    (hP : IsCompact P) (hPD : P ⊆ D) (hcap : DiscriminantsAndCapacity.logCapacity P = 0)
    (hK : IsCompact K) (hKD : K ⊆ D) (hsep : Separated K D) {R₀ R : ℝ} (hR₀ : 0 < R₀) (hR : 0 < R)
    (hne : ∀ z ∈ P ∩ K, ∀ u, ‖u‖ ≤ R₀ → ev (c z) u ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c' : ℂ → ℕ → ℂ, Fam D c' ∧
      (∀ z ∈ K, ∀ u, ‖u‖ ≤ R₀ → ‖ev (c' z) u - ev (c z) u‖ ≤ ε) ∧
      ∀ z ∈ P, ∀ u, ‖u‖ ≤ R → ev (c' z) u ≠ 0 := by
  have hsmall : SmallPoly P := fun ε hε => by
    rcases P.eq_empty_or_nonempty with h | h
    · exact ⟨1, le_rfl, fun _ => 0, fun z hz => absurd hz (by simp [h])⟩
    · obtain ⟨N, hN, x, -, hx⟩ := exists_small_zeros hP h hcap hε
      exact ⟨N, hN, x, hx⟩
  -- the zero-free neighbourhood
  have hopen : IsOpen {z | z ∈ D ∧ ∀ u ∈ closedBall (0 : ℂ) R₀, ev (c z) u ≠ 0} := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, hzu⟩
    refine inter_mem (hD.mem_nhds hz) ?_
    refine (isCompact_closedBall (0 : ℂ) R₀).eventually_forall_of_forall_eventually fun u hu => ?_
    exact (hc.differentiableOn_ev.continuousOn.continuousAt
      ((hD.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩)).eventually_ne (hzu u hu)
  -- the discs of the first kind
  have hI : ∀ z₀ ∈ P ∩ K, ∃ ρ > 0, closedBall z₀ ρ ⊆ D ∧ Disjoint (sphere z₀ ρ) P ∧
      ∀ z ∈ closedBall z₀ ρ, ∀ u, ‖u‖ ≤ R₀ → ev (c z) u ≠ 0 := by
    intro z₀ hz₀
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen z₀
      ⟨hKD hz₀.2, fun u hu => hne z₀ hz₀ u (mem_closedBall_zero_iff.1 hu)⟩
    obtain ⟨ρ, hρ, hρr, hdisj⟩ := exists_radius hsmall z₀ hr
    have hsub := (closedBall_subset_ball hρr).trans hball
    exact ⟨ρ, hρ, fun z hz => (hsub hz).1, hdisj, fun z hz u hu =>
      (hsub hz).2 u (mem_closedBall_zero_iff.2 hu)⟩
  -- the discs of the second kind
  have hII : ∀ z₀ ∈ P \ K, ∃ ρ > 0, closedBall z₀ ρ ⊆ D ∧ Disjoint (sphere z₀ ρ) P ∧
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h D ∧ (∀ z ∈ K, ‖h z‖ ≤ 1) ∧
        ∃ a > 1, ∀ z ∈ closedBall z₀ ρ, a ≤ ‖h z‖ := by
    intro z₀ hz₀
    obtain ⟨h, hh, hhK, hhz⟩ := hsep z₀ ⟨hPD hz₀.1, hz₀.2⟩
    obtain ⟨a, ha1, ha2⟩ := exists_between hhz
    have h1 : {z | z ∈ D ∧ a < ‖h z‖} ∈ 𝓝 z₀ := inter_mem (hD.mem_nhds (hPD hz₀.1))
      ((hh.continuousOn.continuousAt (hD.mem_nhds (hPD hz₀.1))).norm.eventually_const_lt ha2)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h1
    obtain ⟨ρ, hρ, hρr, hdisj⟩ := exists_radius hsmall z₀ hr
    have hsub := (closedBall_subset_ball hρr).trans hball
    exact ⟨ρ, hρ, fun z hz => (hsub hz).1, hdisj, h, hh, hhK, a, ha1, fun z hz => (hsub hz).2.le⟩
  choose! ρ₁ hρ₁ hD₁ hS₁ hZ₁ using hI
  choose! ρ₂ hρ₂ hD₂ hS₂ h hh hhK a ha hha using hII
  classical
  obtain ⟨s, hsP, hscov⟩ := hP.elim_nhds_subcover (fun z => if z ∈ K then ball z (ρ₁ z) else
    ball z (ρ₂ z)) fun z hz => by
      split_ifs with hzK
      · exact ball_mem_nhds _ (hρ₁ z ⟨hz, hzK⟩)
      · exact ball_mem_nhds _ (hρ₂ z ⟨hz, hzK⟩)
  set s₁ := s.filter (· ∈ K) with hs₁
  set s₂ := s.filter (· ∉ K) with hs₂
  have hs₁P : ∀ z ∈ s₁, z ∈ P ∩ K := fun z hz =>
    ⟨hsP z (Finset.mem_filter.1 hz).1, (Finset.mem_filter.1 hz).2⟩
  have hs₂P : ∀ z ∈ s₂, z ∈ P \ K := fun z hz =>
    ⟨hsP z (Finset.mem_filter.1 hz).1, (Finset.mem_filter.1 hz).2⟩
  set V : Set ℂ := ⋃ z ∈ s₁, closedBall z (ρ₁ z) with hVdef
  have hV : IsCompact V := s₁.isCompact_biUnion fun z _ => isCompact_closedBall _ _
  have hVD : V ⊆ D := iUnion₂_subset fun z hz => hD₁ z (hs₁P z hz)
  have hVne : ∀ z ∈ V, ∀ u, ‖u‖ ≤ R₀ → ev (c z) u ≠ 0 := fun z hz u hu => by
    obtain ⟨z₀, hz₀, hz'⟩ := mem_iUnion₂.1 hz
    exact hZ₁ z₀ (hs₁P z₀ hz₀) z hz' u hu
  -- the zeros over the discs of the first kind
  have key₁ : ∀ t ⊆ s₁, ∀ ε > 0, ∃ c' : ℂ → ℕ → ℂ, Fam D c' ∧
      (∀ z ∈ K, ∀ u, ‖u‖ ≤ R₀ → ‖ev (c' z) u - ev (c z) u‖ ≤ ε) ∧
      (∀ z ∈ V, ∀ u, ‖u‖ ≤ R₀ → ev (c' z) u ≠ 0) ∧
      ∀ z ∈ P ∩ ⋃ z₀ ∈ t, closedBall z₀ (ρ₁ z₀), ∀ u, ‖u‖ ≤ R → ev (c' z) u ≠ 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      exact fun _ ε hε => ⟨c, hc, fun z _ u _ => by simpa using hε.le, hVne, fun z hz => by
        simp at hz⟩
    | insert z₀ t _ ih =>
      intro ht ε hε
      obtain ⟨c₁, hc₁, b1, b2, b3⟩ := ih ((Finset.subset_insert _ _).trans ht) (ε / 2) (half_pos hε)
      have hz₀ := ht (Finset.mem_insert_self z₀ t)
      have hz₀P := hs₁P z₀ hz₀
      have hSV : sphere z₀ (ρ₁ z₀) ⊆ V := fun w hw =>
        mem_iUnion₂.2 ⟨z₀, hz₀, sphere_subset_closedBall hw⟩
      obtain ⟨C, σ, hC, hσ, hσR, hlog⟩ := hc₁.log_bound hD (isCompact_sphere z₀ (ρ₁ z₀))
        (hSV.trans hVD) hR₀.le fun z hz => b2 z (hSV hz)
      obtain ⟨c₂, hc₂, d1, d2, d3⟩ := disc_step_keep hD hc₁ hP hPD hcap hK hKD hV hVD
        (hP.inter_right (t.isCompact_biUnion fun z _ => isCompact_closedBall z (ρ₁ z)).isClosed)
        inter_subset_left (hρ₁ z₀ hz₀P) (hD₁ z₀ hz₀P) (hS₁ z₀ hz₀P) hR₀ hR
        (h := fun _ => 1) (differentiableOn_const _) (fun _ _ => one_ne_zero) hσ hσR
        (fun k ζ hζ z _ => by simpa using hlog ζ hζ k) b2 b3 (half_pos hε)
      refine ⟨c₂, hc₂, fun z hz u hu => ?_, d2, fun z hz u hu => d3 z ?_ u hu⟩
      · calc _ ≤ ‖ev (c₂ z) u - ev (c₁ z) u‖ + ‖ev (c₁ z) u - ev (c z) u‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ε / 2 + ε / 2 := add_le_add (d1 z hz u hu) (b1 z hz u hu)
          _ = ε := add_halves ε
      · rw [Finset.set_biUnion_insert] at hz
        rcases hz.2 with h | h
        · exact Or.inr ⟨hz.1, h⟩
        · exact Or.inl ⟨hz.1, h⟩
  obtain ⟨c₁, hc₁, a1, -, a3⟩ := key₁ s₁ subset_rfl (ε / 2) (half_pos hε)
  -- the zeros over the discs of the second kind
  have key₂ : ∀ t ⊆ s₂, ∀ ε > 0, ∃ c' : ℂ → ℕ → ℂ, Fam D c' ∧
      (∀ z ∈ K, ∀ u, ‖u‖ ≤ R₀ → ‖ev (c' z) u - ev (c₁ z) u‖ ≤ ε) ∧
      ∀ z ∈ P ∩ (V ∪ ⋃ z₀ ∈ t, closedBall z₀ (ρ₂ z₀)), ∀ u, ‖u‖ ≤ R → ev (c' z) u ≠ 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine fun _ ε hε => ⟨c₁, hc₁, fun z _ u _ => by simpa using hε.le, fun z hz => a3 z ?_⟩
      rcases hz.2 with h | h
      · exact ⟨hz.1, h⟩
      · simp at h
    | insert z₀ t _ ih =>
      intro ht ε hε
      obtain ⟨c₂, hc₂, b1, b3⟩ := ih ((Finset.subset_insert _ _).trans ht) (ε / 2) (half_pos hε)
      have hz₀P := hs₂P z₀ (ht (Finset.mem_insert_self z₀ t))
      have hSD : sphere z₀ (ρ₂ z₀) ⊆ D := sphere_subset_closedBall.trans (hD₂ z₀ hz₀P)
      obtain ⟨C, κ, hC, hκ, -, hlog⟩ := hc₂.log_bound hD (isCompact_sphere z₀ (ρ₂ z₀)) hSD le_rfl
        fun z _ u hu => by rw [norm_le_zero_iff.1 hu, ev_zero, hc₂.zero]; exact one_ne_zero
      -- a power of `h` that separates well enough
      have ha0 : 0 < a z₀ := one_pos.trans (ha z₀ hz₀P)
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (κ * R₀) (ha z₀ hz₀P)
      have hdiv : κ / a z₀ ^ n * R₀ < 1 := by
        rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; exact hn
      obtain ⟨c₃, hc₃, d1, -, d3⟩ := disc_step_keep hD hc₂ hP hPD hcap hK hKD isCompact_empty
        (empty_subset D) (hP.inter_right (hV.union
          (t.isCompact_biUnion fun z _ => isCompact_closedBall z (ρ₂ z))).isClosed)
        inter_subset_left (hρ₂ z₀ hz₀P) (hD₂ z₀ hz₀P) (hS₂ z₀ hz₀P) hR₀ hR
        (h := fun z => h z₀ z ^ n) ((hh z₀ hz₀P).pow n)
        (fun z hz => pow_ne_zero _ (norm_pos_iff.1 (ha0.trans_le (hha z₀ hz₀P z hz))))
        (C := C) (by positivity : 0 < κ / a z₀ ^ n) hdiv
        (fun k ζ hζ z hz => by
          rw [union_empty] at hz
          rw [norm_pow, norm_pow]
          have e1 : (‖h z₀ z‖ ^ n) ^ k ≤ 1 :=
            pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) (hhK z₀ hz₀P z hz))
          have e2 : κ ≤ κ / a z₀ ^ n * ‖h z₀ ζ‖ ^ n := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le
              (hha z₀ hz₀P ζ (sphere_subset_closedBall hζ)) _) hκ.le
          calc _ ≤ 1 * (C * κ ^ k) := mul_le_mul e1 (hlog ζ hζ k) (norm_nonneg _) zero_le_one
            _ = C * κ ^ k := one_mul _
            _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ.le e2 _) hC)
        (fun z hz => absurd hz (notMem_empty z)) b3 (half_pos hε)
      refine ⟨c₃, hc₃, fun z hz u hu => ?_, fun z hz u hu => d3 z ?_ u hu⟩
      · calc _ ≤ ‖ev (c₃ z) u - ev (c₂ z) u‖ + ‖ev (c₂ z) u - ev (c₁ z) u‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ε / 2 + ε / 2 := add_le_add (d1 z hz u hu) (b1 z hz u hu)
          _ = ε := add_halves ε
      · rw [Finset.set_biUnion_insert] at hz
        rcases hz.2 with h | h | h
        · exact Or.inl ⟨hz.1, Or.inl h⟩
        · exact Or.inr ⟨hz.1, h⟩
        · exact Or.inl ⟨hz.1, Or.inr h⟩
  obtain ⟨c₂, hc₂, b1, b3⟩ := key₂ s₂ subset_rfl (ε / 2) (half_pos hε)
  refine ⟨c₂, hc₂, fun z hz u hu => ?_, fun z hz u hu => b3 z ⟨hz, ?_⟩ u hu⟩
  · calc _ ≤ ‖ev (c₂ z) u - ev (c₁ z) u‖ + ‖ev (c₁ z) u - ev (c z) u‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (b1 z hz u hu) (a1 z hz u hu)
      _ = ε := add_halves ε
  · obtain ⟨z₀, hz₀, hz'⟩ := mem_iUnion₂.1 (hscov hz)
    split_ifs at hz' with hK₀
    · exact Or.inl (mem_iUnion₂.2 ⟨z₀, Finset.mem_filter.2 ⟨hz₀, hK₀⟩, ball_subset_closedBall hz'⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨z₀, Finset.mem_filter.2 ⟨hz₀, hK₀⟩, ball_subset_closedBall hz'⟩)

/-! ### The limit -/

lemma separated_singleton (z₁ : ℂ) : Separated {z₁} D := by
  intro z₀ hz₀
  have h0 : 0 < ‖z₀ - z₁‖ := norm_pos_iff.2 (sub_ne_zero.2 hz₀.2)
  refine ⟨fun z => (2 / ‖z₀ - z₁‖ : ℝ) * (z - z₁), by fun_prop, fun z hz => ?_, ?_⟩
  · rw [mem_singleton_iff.1 hz]; simp
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ h0.ne']
    norm_num

lemma separated_exh (n : ℕ) : Separated (exh D n) D := by
  intro z₀ hz₀
  by_cases h1 : ‖z₀‖ ≤ n
  · have h2 : ¬ ball z₀ (1 / ((n : ℝ) + 1)) ⊆ D := fun h => hz₀.2 ⟨h1, h⟩
    obtain ⟨w, hw, hwD⟩ := Set.not_subset.1 h2
    have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine ⟨fun z => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (z - w)⁻¹, ?_, fun z hz => ?_, ?_⟩
    · exact (DifferentiableOn.fun_inv (by fun_prop) fun z hz =>
        sub_ne_zero.2 (by rintro rfl; exact hwD hz)).const_mul _
    · have h3 : 1 / ((n : ℝ) + 1) ≤ ‖z - w‖ := by
        by_contra h
        exact hwD (hz.2 (by rw [mem_ball, dist_comm, dist_eq_norm]; exact not_le.1 h))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_inv, ← div_eq_mul_inv]
      exact (div_le_one (hr.trans_le h3)).2 h3
    · have h3 : ‖z₀ - w‖ < 1 / ((n : ℝ) + 1) := by
        rw [← dist_eq_norm, dist_comm]; exact hw
      have h4 : 0 < ‖z₀ - w‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hwD (h ▸ hz₀.1))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_inv, ← div_eq_mul_inv]
      exact (one_lt_div h4).2 h3
  · push Not at h1
    have h0 : 0 < ‖z₀‖ := (Nat.cast_nonneg n).trans_lt h1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨fun z => (2 / ‖z₀‖ : ℝ) * z, by fun_prop, fun z hz => ?_, ?_⟩
      · have : z = 0 := norm_le_zero_iff.1 (by simpa using hz.1)
        rw [this]; simp
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ h0.ne']
        norm_num
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      refine ⟨fun z => ((n : ℝ)⁻¹ : ℝ) * z, by fun_prop, fun z hz => ?_, ?_⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hn',
          mul_one]
        exact hz.1
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), lt_inv_mul_iff₀ hn',
          mul_one]
        exact h1

/-- The limit of functions whose zeros over `P` move to infinity. The sets `A n` exhaust `D`, the
function `f n` has no zeros over `P ∩ A n` with `|u| ≤ n + 2`, and `f (n + 1)` is close to `f n`
over `A n` for these `u`. The parameter space is arbitrary, since the general case uses this too. -/
theorem exists_limit_zero_free {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D P : Set E}
    (hD : IsOpen D) (hPD : P ⊆ D) {z₁ : E} {A : ℕ → Set E} (hA : Monotone A) (hz₁ : ∀ n, z₁ ∈ A n)
    (hz₁D : z₁ ∈ D) (hcov : ∀ z ∈ D, ∃ n, A n ∈ 𝓝 z) {f : ℕ → E × ℂ → ℂ} (hf : ∀ n, EntFam D (f n))
    (hf0 : ∀ u, f 0 (z₁, u) = 1 - u)
    (hzero : ∀ n, ∀ z ∈ P ∩ A n, ∀ u, ‖u‖ ≤ n + 2 → f n (z, u) ≠ 0)
    (hclose : ∀ n, ∀ z ∈ A n, ∀ u, ‖u‖ ≤ n + 2 →
      ‖f (n + 1) (z, u) - f n (z, u)‖ ≤ 1 / 8 * (1 / 2) ^ n) :
    ∃ F, EntFam D F ∧ (∀ z ∈ P, ∀ u, F (z, u) ≠ 0) ∧ ∃ u, F (z₁, u) = 0 := by
  set B : ℕ → Set (E × ℂ) := fun n => A n ×ˢ closedBall 0 (n + 2) with hB
  have hBmono : Monotone B := fun m n hmn => Set.prod_mono (hA hmn)
    (closedBall_subset_closedBall (by gcongr))
  have hgeo : Summable fun n : ℕ => (1 / 8 * (1 / 2) ^ n : ℝ) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  obtain ⟨F, hF, hFb⟩ := exists_limit (hD.prod isOpen_univ) (fun n => (hf n).1) hBmono
    (by
      rintro ⟨z, u⟩ ⟨hz, -⟩
      obtain ⟨n₁, h1⟩ := hcov z hz
      obtain ⟨n₂, h2⟩ := exists_nat_gt ‖u‖
      refine ⟨n₁ + n₂, prod_mem_nhds (mem_of_superset h1 (hA (Nat.le_add_right _ _))) ?_⟩
      refine mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h2)) ?_
      refine ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)
      push_cast; linarith [(Nat.cast_nonneg n₁ : (0 : ℝ) ≤ n₁)]) hgeo
    (fun n x hx => hclose n x.1 hx.1 x.2 (mem_closedBall_zero_iff.1 hx.2))
  have htail : ∀ n, ∑' k, (1 / 8 * (1 / 2) ^ (k + n) : ℝ) = 1 / 4 * (1 / 2) ^ n := by
    intro n
    simp only [pow_add]
    rw [tsum_mul_left, tsum_mul_right, tsum_geometric_two]; ring
  simp only [htail] at hFb
  have hF0 : ∀ z ∈ D, F (z, 0) = 1 := by
    intro z hz
    obtain ⟨n₀, hn₀⟩ := hcov z hz
    have h1 : Tendsto (fun n : ℕ => (1 / 4 * (1 / 2) ^ n : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (1 / 4)
      rwa [mul_zero] at h
    have h2 : ‖F (z, 0) - 1‖ ≤ 0 := by
      refine ge_of_tendsto h1 ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      have := hFb n (z, 0) ⟨hA hn (mem_of_mem_nhds hn₀), mem_closedBall_zero_iff.2 (by
        rw [norm_zero]; positivity)⟩
      rwa [(hf n).2 z hz] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  refine ⟨F, ⟨hF, hF0⟩, fun z hz u₀ h0 => ?_, ?_⟩
  · -- Hurwitz
    have hzD := hPD hz
    have hd := slice_differentiable hD hF hzD
    obtain ⟨r, hr, hr1, m, hm, hmin⟩ := exists_circle hd
      ⟨0, by rw [hF0 z hzD]; exact one_ne_zero⟩ u₀
    obtain ⟨n₁, h1⟩ := hcov z hzD
    obtain ⟨n₂, h2⟩ := exists_nat_ge ‖u₀‖
    obtain ⟨n₃, h3⟩ := exists_pow_lt_of_lt_one hm (by norm_num : (1 / 2 : ℝ) < 1)
    set n := n₁ + n₂ + n₃ with hn
    have hzn : z ∈ A n := hA (by omega) (mem_of_mem_nhds h1)
    have hball : ∀ u ∈ closedBall u₀ r, ‖u‖ ≤ n + 2 := fun u hu => by
      have h4 : ‖u‖ ≤ ‖u₀‖ + r := by
        have := norm_sub_norm_le u u₀
        rw [← dist_eq_norm] at this
        linarith [mem_closedBall.1 hu]
      have h5 : (n₂ : ℝ) ≤ n := by exact_mod_cast (by omega : n₂ ≤ n)
      linarith
    have hsm : ∀ u ∈ closedBall u₀ r, ‖F (z, u) - f n (z, u)‖ < m / 2 := fun u hu => by
      refine (hFb n (z, u) ⟨hzn, mem_closedBall_zero_iff.2 (hball u hu)⟩).trans_lt ?_
      have h6 : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ n₃ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    obtain ⟨u, hu, hu0⟩ := exists_zero_of_small hr (slice_differentiable hD (hf n).1 hzD)
      (m := m / 2) (fun u hu => by
        have h1 := hsm u (sphere_subset_closedBall hu)
        have h2 := hmin u hu
        have h3 := norm_sub_norm_le (F (z, u)) (f n (z, u))
        linarith) (by
        have h1 := hsm u₀ (mem_closedBall_self hr.le)
        rwa [h0, zero_sub, norm_neg] at h1)
    exact hzero n z ⟨hz, hzn⟩ u (hball u hu) hu0
  · -- Rouché
    have h1 : ∀ u ∈ closedBall (1 : ℂ) 1, ‖F (z₁, u) - (1 - u)‖ ≤ 1 / 4 := fun u hu => by
      have h2 := hFb 0 (z₁, u) ⟨hz₁ 0, mem_closedBall_zero_iff.2 (by
        have := norm_sub_norm_le u 1
        rw [← dist_eq_norm, norm_one] at this
        have h3 : dist u 1 ≤ 1 := hu
        push_cast; linarith)⟩
      rw [hf0] at h2
      simpa using h2
    obtain ⟨u, -, hu⟩ := exists_zero_of_small one_pos (slice_differentiable hD hF hz₁D)
      (m := 1 / 2) (fun u hu => by
        have h2 := h1 u (sphere_subset_closedBall hu)
        have h3 : ‖1 - u‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hu
        have h4 := norm_sub_norm_le (1 - u) (F (z₁, u))
        rw [norm_sub_rev (1 - u)] at h4
        linarith) (by
        have h2 := h1 1 (mem_closedBall_self zero_le_one)
        rw [sub_self, sub_zero] at h2
        linarith)
    exact ⟨u, hu⟩

/-- The statement of Proposition 5 in one parameter, for closed polar sets. -/
theorem planar_prop5 (hD : IsOpen D) {P : Set ℂ} (hP : IsPolar P) (hPD : P ⊆ D)
    (hcl : IsOpen (D \ P)) {z₁ : ℂ} (hz₁ : z₁ ∈ D \ P) :
    ∃ F, EntFam D F ∧ (∀ z ∈ P, ∀ u, F (z, u) ≠ 0) ∧ ∃ u, F (z₁, u) = 0 := by
  obtain ⟨n₀, hn₀⟩ := exists_exh_mem_nhds hD hz₁.1
  set A : ℕ → Set ℂ := fun n => match n with
    | 0 => {z₁}
    | n + 1 => exh D (n + n₀) with hAdef
  have hz₁A : ∀ n, z₁ ∈ A n := fun n => by
    rcases n with _ | n
    · exact mem_singleton _
    · exact exh_mono D (Nat.le_add_left _ _) (mem_of_mem_nhds hn₀)
  have hA : Monotone A := monotone_nat_of_le_succ fun n => by
    rcases n with _ | n
    · exact singleton_subset_iff.2 (hz₁A 1)
    · exact exh_mono D (by omega)
  have hAc : ∀ n, IsCompact (A n) := fun n => by
    rcases n with _ | n
    · exact isCompact_singleton
    · exact isCompact_exh D _
  have hAD : ∀ n, A n ⊆ D := fun n => by
    rcases n with _ | n
    · exact singleton_subset_iff.2 hz₁.1
    · exact exh_subset D _
  have hAsep : ∀ n, Separated (A n) D := fun n => by
    rcases n with _ | n
    · exact separated_singleton z₁
    · exact separated_exh _
  have hAcov : ∀ z ∈ D, ∃ n, A n ∈ 𝓝 z := fun z hz => by
    obtain ⟨n, hn⟩ := exists_exh_mem_nhds hD hz
    exact ⟨n + 1, mem_of_superset hn (exh_mono D (Nat.le_add_right _ _))⟩
  have hPA : ∀ n, IsCompact (P ∩ A n) := fun n => by
    have : P ∩ A n = A n \ (D \ P) := by
      ext z
      constructor
      · exact fun h => ⟨h.2, fun h' => h'.2 h.1⟩
      · exact fun h => ⟨by_contra fun h' => h.2 ⟨hAD n h.1, h'⟩, h.1⟩
    rw [this]
    exact (hAc n).diff hcl
  -- the construction
  let Good : ℕ → (ℂ → ℕ → ℂ) → Prop := fun n c => Fam D c ∧
    ∀ z ∈ P ∩ A n, ∀ u : ℂ, ‖u‖ ≤ n + 2 → ev (c z) u ≠ 0
  have hstep : ∀ n c, Good n c → ∃ c', Good (n + 1) c' ∧ ∀ z ∈ A n, ∀ u : ℂ, ‖u‖ ≤ n + 2 →
      ‖ev (c' z) u - ev (c z) u‖ ≤ 1 / 8 * (1 / 2) ^ n := by
    rintro n c ⟨hc, hne⟩
    obtain ⟨c', hc', h1, h2⟩ := planar_step hD hc (hPA (n + 1)) (inter_subset_left.trans hPD)
      (hP _ inter_subset_left (hPA (n + 1))) (hAc n) (hAD n) (hAsep n)
      (by positivity : (0 : ℝ) < n + 2) (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 2)
      (fun z hz => hne z ⟨hz.1.1, hz.2⟩) (by positivity : (0 : ℝ) < 1 / 8 * (1 / 2) ^ n)
    exact ⟨c', ⟨hc', h2⟩, h1⟩
  let c₀ : ℂ → ℕ → ℂ := fun _ n => if n = 0 then 1 else if n = 1 then -1 else 0
  have hc₀ : Fam D c₀ := ⟨fun _ => rfl, fun n => differentiableOn_const _, 2, fun z n hn => by
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    simp [c₀, h0, h1]⟩
  have hev₀ : ∀ z u, ev (c₀ z) u = 1 - u := fun z u => by
    rw [ev, tsum_eq_sum (s := Finset.range 2) fun n hn => by
      have h : 2 ≤ n := not_lt.1 fun h => hn (Finset.mem_range.2 h)
      have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      simp [c₀, h0, h1]]
    simp [Finset.sum_range_succ, c₀, sub_eq_add_neg]
  have hG₀ : Good 0 c₀ := ⟨hc₀, fun z hz => absurd hz.1 (by
    rw [mem_singleton_iff.1 hz.2]; exact hz₁.2)⟩
  let S : ℕ → Type := fun n => {c // Good n c}
  let seq : ∀ n, S n := fun n => Nat.rec (motive := S) ⟨c₀, hG₀⟩
    (fun n c => ⟨(hstep n c.1 c.2).choose, (hstep n c.1 c.2).choose_spec.1⟩) n
  have hseq : ∀ n, ∀ z ∈ A n, ∀ u : ℂ, ‖u‖ ≤ n + 2 →
      ‖ev ((seq (n + 1)).1 z) u - ev ((seq n).1 z) u‖ ≤ 1 / 8 * (1 / 2) ^ n := fun n =>
    (hstep n (seq n).1 (seq n).2).choose_spec.2
  exact exists_limit_zero_free hD hPD hA hz₁A hz₁.1 hAcov
    (f := fun n p => ev ((seq n).1 p.1) p.2)
    (fun n => ⟨(seq n).2.1.differentiableOn_ev, fun z _ => by
      simp [ev_zero, (seq n).2.1.zero z]⟩)
    (fun u => hev₀ z₁ u) (fun n z hz u hu => (seq n).2.2 z hz u hu) hseq

/-- **(c) ⇒ (a) of Theorem 1 in one parameter**, for a polar set that is closed in the open set
`D`, without any hypothesis. -/
theorem planar_exists (hD : IsOpen D) {P : Set ℂ} (hP : IsPolar P) (hPD : P ⊆ D)
    (hcl : IsOpen (D \ P)) :
    ∃ F, EntFam D F ∧ (∀ z ∈ P, ∀ u, F (z, u) ≠ 0) ∧ ∀ z ∈ D \ P, {u | F (z, u) = 0}.Infinite :=
  exists_product hD hcl (fun _ hz => planar_prop5 hD hP hPD hcl hz) hPD

end VolterraValues
