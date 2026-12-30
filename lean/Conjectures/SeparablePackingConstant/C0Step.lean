import Conjectures.SeparablePackingConstant.Engine
import Conjectures.SeparablePackingConstant.James
import Conjectures.HilbertRenormingPackingConstant.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Spaces that contain `c₀`: one stage

The stage of the construction in Section 5 of `PROOF.md` and Section 4 of `LATTICE.md`. The random
choice of signs is replaced by a lemma on avoiding finitely many forbidden sign patterns. The
bookkeeping of the numbers `K_b` and `M_b` is replaced by one invariant: the sum of the weights
`(1/√2) ^ N(w)` over the short nonzero elements `w` of the group stays below `1/8`.
-/

namespace SeparablePackingConstant

open Set Filter Topology L1SumsPackingConstant

/-- Finitely many forbidden sign patterns of total probability less than `1` can be avoided: some
choice of signs agrees with each prescribed pattern `ρ g` in at least one index of `A g`. -/
theorem exists_signs {γ : Type*} (I : Finset ℕ) : ∀ (G : Finset γ) (A : γ → Finset ℕ)
    (ρ : γ → ℕ → ℝ), (∀ g i, IsSign (ρ g i)) → (∀ g ∈ G, A g ⊆ I) →
    ∑ g ∈ G, ((1 : ℝ) / 2) ^ (A g).card < 1 →
    ∃ s : ℕ → ℝ, (∀ i, IsSign (s i)) ∧ ∀ g ∈ G, ∃ i ∈ A g, s i = ρ g i := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro G A ρ _ hA hsum
    refine ⟨fun _ => 1, fun _ => Or.inl rfl, fun g hg => ?_⟩
    have h1 : ((1 : ℝ) / 2) ^ (A g).card ≤ ∑ g ∈ G, ((1 : ℝ) / 2) ^ (A g).card :=
      Finset.single_le_sum (f := fun g => ((1 : ℝ) / 2) ^ (A g).card)
        (fun _ _ => by positivity) hg
    rw [Finset.subset_empty.1 (hA g hg), Finset.card_empty, pow_zero] at h1
    exact absurd h1 (not_le.2 hsum)
  | insert i I hi ih =>
    intro G A ρ hρ hA hsum
    -- the constraints that remain after the sign `σ` is chosen at the index `i`
    let G' : ℝ → Finset γ := fun σ => G.filter fun g => ¬ (i ∈ A g ∧ ρ g i = σ)
    have hsplit : ∑ g ∈ G' 1, ((1 : ℝ) / 2) ^ ((A g).erase i).card +
        ∑ g ∈ G' (-1), ((1 : ℝ) / 2) ^ ((A g).erase i).card =
        2 * ∑ g ∈ G, ((1 : ℝ) / 2) ^ (A g).card := by
      simp only [G', Finset.sum_filter]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hig : i ∈ A g
      · have hc : (A g).card = ((A g).erase i).card + 1 := (Finset.card_erase_add_one hig).symm
        rw [hc, pow_succ]
        rcases hρ g i with h | h <;> simp only [h, hig, true_and] <;> norm_num <;> ring
      · simp [hig]; ring
    obtain ⟨σ, hσ, hlt⟩ : ∃ σ, IsSign σ ∧
        ∑ g ∈ G' σ, ((1 : ℝ) / 2) ^ ((A g).erase i).card < 1 := by
      by_contra! h
      linarith [h 1 (Or.inl rfl), h (-1) (Or.inr rfl)]
    obtain ⟨s, hs, hsG⟩ := ih (G' σ) (fun g => (A g).erase i) ρ hρ (fun g hg => by
      have := hA g (Finset.mem_filter.1 hg).1
      intro j hj
      exact (Finset.mem_insert.1 (this (Finset.mem_of_mem_erase hj))).resolve_left
        (Finset.ne_of_mem_erase hj)) hlt
    refine ⟨Function.update s i σ, fun j => ?_, fun g hg => ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa using hσ
      · rw [Function.update_of_ne hj]; exact hs j
    · by_cases h : i ∈ A g ∧ ρ g i = σ
      · exact ⟨i, h.1, by simp [h.2]⟩
      · obtain ⟨j, hj, hjs⟩ := hsG g (Finset.mem_filter.2 ⟨hg, h⟩)
        exact ⟨j, Finset.mem_of_mem_erase hj, by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; exact hjs⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem exists_sign_mul (a : ℝ) : ∃ σ, IsSign σ ∧ σ * a = |a| := by
  rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩
  · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩

/-- A number `a` and a positive multiple `s` of its sign add up. -/
theorem abs_add_sign {a σ s : ℝ} (hσ : IsSign σ) (h : σ * a = |a|) (hs : 0 ≤ s) :
    |a + s * σ| = |a| + s := by
  have h1 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h2 : |a + s * σ| = |σ * (a + s * σ)| := by rw [abs_mul, hσ.abs, one_mul]
  rw [h2, mul_add, h, show σ * (s * σ) = s * (σ * σ) by ring, h1, mul_one,
    abs_of_nonneg (by positivity)]

/-- A 2-separated group inside a finite-dimensional subspace has finitely many short elements. -/
theorem finite_short {D : AddSubgroup X} (hD : ∀ w ∈ D, w ≠ 0 → 2 ≤ ‖w‖) {Z : Submodule ℝ X}
    [FiniteDimensional ℝ Z] (hZ : ∀ w ∈ D, w ∈ Z) (r : ℝ) : {w | w ∈ D ∧ ‖w‖ ≤ r}.Finite := by
  have := FiniteDimensional.proper ℝ Z
  have hK : IsCompact ((↑) '' Metric.closedBall (0 : Z) r : Set X) :=
    (isCompact_closedBall _ _).image continuous_subtype_val
  refine (HilbertRenormingPackingConstant.sep_inter_finite (D := (D : Set X))
    (twoSeparated_subgroup hD) hK).subset ?_
  rintro w ⟨hw, hwr⟩
  exact ⟨hw, ⟨w, hZ w hw⟩, by simpa using hwr, rfl⟩

/-- The constants and the system in `X` that the construction uses. -/
structure Sys (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (ε : ℝ) where
  /-- the distortion constant -/
  Λ : ℝ
  /-- the error for the weak* limit -/
  c : ℝ
  /-- the almost isometric basis of `c₀` -/
  u : ℕ → X
  /-- the coordinate functionals -/
  φ : ℕ → StrongDual ℝ X
  /-- the weak* limit of the coordinate functionals -/
  φ₀ : StrongDual ℝ X
  hΛ : 1 < Λ
  hc : 0 < c
  h51 : 2 * (Λ * (2 + ε) - (2 - 2 * ε)) ≤ 2 - 2 * ε - c - Λ * ε
  htc : Λ ≤ 2 - 2 * ε - c
  hu : ∀ (F : Finset ℕ) (s : ℕ → ℝ), (∀ i ∈ F, |s i| ≤ 1) → ‖∑ i ∈ F, s i • u i‖ ≤ 1
  hφu : ∀ i j, φ i (u j) = if j = i then 1 else 0
  hφ : ∀ i, ‖φ i‖ ≤ Λ
  hlim : ∀ x, Tendsto (fun i => φ i x) (hyperfilter ℕ) (𝓝 (φ₀ x))

theorem ContainsC0.nonempty_sys (h : ContainsC0 X) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 2 / 9) :
    Nonempty (Sys X ε) := by
  have h1 : 0 < (2 - 9 * ε) / 10 := by linarith
  obtain ⟨u, φ, φ₀, h2, h3, h4, h5⟩ := h.exists_system
    (show 1 < 1 + (2 - 9 * ε) / 10 by linarith)
  exact ⟨⟨1 + (2 - 9 * ε) / 10, (2 - 9 * ε) / 10, u, φ, φ₀, by linarith, h1, by nlinarith,
    by linarith, h2, h3, h4, h5⟩⟩

namespace Sys

variable {ε : ℝ} (S : Sys X ε)

/-- The threshold `θ = Λ (2 + ε) - t`. -/
noncomputable def θ : ℝ := S.Λ * (2 + ε) - (2 - 2 * ε)

open Classical in
/-- The number `N(w)` of indices in `I` where `w` has a coordinate of absolute value at least
`2 θ`. -/
noncomputable def count (I : Finset ℕ) (w : X) : ℕ := (I.filter fun i => 2 * S.θ ≤ |S.φ i w|).card

/-- The weight base `1 / √2`. -/
noncomputable def base : ℝ := (√2)⁻¹

theorem base_pos : 0 < base := by unfold base; positivity

theorem base_sq : base ^ 2 = 1 / 2 := by
  unfold base; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem base_lt_one : base < 1 := by
  by_contra! h
  have := base_sq
  nlinarith

/-- The invariant of the construction. -/
structure Inv (D : AddSubgroup X) (I : Finset ℕ) : Prop where
  sep : ∀ w ∈ D, w ≠ 0 → 2 ≤ ‖w‖
  fin : ∃ Z : Submodule ℝ X, FiniteDimensional ℝ Z ∧ ∀ w ∈ D, w ∈ Z
  weight : ∃ W : Finset X, (∀ w, w ∈ W ↔ w ∈ D ∧ w ≠ 0 ∧ ‖w‖ < 8) ∧
    ∑ w ∈ W, base ^ S.count I w < 1 / 8

theorem inv_bot : S.Inv ⊥ ∅ where
  sep := fun w hw h => absurd (AddSubgroup.mem_bot.1 hw) h
  fin := ⟨⊥, inferInstance, fun w hw => by simpa using hw⟩
  weight := ⟨∅, fun w => by simp; tauto, by simp⟩

theorem abs_φ_le (i : ℕ) (x : X) : |S.φ i x| ≤ S.Λ * ‖x‖ :=
  ((S.φ i).le_opNorm x).trans (by gcongr; exact S.hφ i)

theorem abs_φ₀_le (x : X) : |S.φ₀ x| ≤ S.Λ * ‖x‖ :=
  le_of_tendsto (S.hlim x).abs (Eventually.of_forall fun i => S.abs_φ_le i x)

/-- The coordinates of a finite combination of the basis. -/
theorem φ_sum (I : Finset ℕ) (s : ℕ → ℝ) {i : ℕ} (hi : i ∈ I) :
    S.φ i (∑ j ∈ I, s j • S.u j) = s i := by
  rw [map_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [map_smul, S.hφu, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro j _ hj
    rw [map_smul, S.hφu, ite_eq_right hj, smul_zero]

/-- Infinitely many coordinate functionals are uniformly close to the weak* limit on a bounded part
of a finite-dimensional subspace. -/
theorem eventually_close (Y : Submodule ℝ X) [FiniteDimensional ℝ Y] (r : ℝ) :
    ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), ∀ p ∈ Y, ‖p‖ ≤ r → |S.φ i p - S.φ₀ p| ≤ S.c := by
  have := FiniteDimensional.proper ℝ Y
  have hΛ0 : 0 < S.Λ := by linarith [S.hΛ]
  have hδ : 0 < S.c / (3 * S.Λ) := by have := S.hc; positivity
  obtain ⟨T, -, hT, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : Y) r) hδ
  have h1 : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), ∀ p ∈ T, |S.φ i p - S.φ₀ p| < S.c / 3 := by
    refine hT.eventually_all.2 fun p _ => ?_
    have := (Metric.tendsto_nhds.1 (S.hlim p)) (S.c / 3) (by have := S.hc; positivity)
    simpa only [Real.dist_eq] using this
  filter_upwards [h1] with i hi p hp hpr
  obtain ⟨z, hz, hpz⟩ := mem_iUnion₂.1 (hcov (show (⟨p, hp⟩ : Y) ∈ _ by simpa using hpr))
  rw [Metric.mem_ball, dist_eq_norm] at hpz
  have hpz' : ‖p - z‖ < S.c / (3 * S.Λ) := hpz
  have h2 : S.Λ * ‖p - z‖ ≤ S.c / 3 := by
    calc S.Λ * ‖p - z‖ ≤ S.Λ * (S.c / (3 * S.Λ)) := by gcongr
      _ = S.c / 3 := by field_simp
  have h3 := (S.abs_φ_le i (p - z)).trans h2
  have h4 := (S.abs_φ₀_le (p - z)).trans h2
  have h5 := (hi z hz).le
  rw [map_sub] at h3 h4
  rw [abs_le] at h3 h4 h5 ⊢
  constructor <;> linarith

/-- Fresh indices: `K` indices outside `I` where the functionals are close to the limit. -/
theorem exists_fresh (Y : Submodule ℝ X) [FiniteDimensional ℝ Y] (r : ℝ) (I : Finset ℕ) (K : ℕ) :
    ∃ J : Finset ℕ, J.card = K ∧ Disjoint J I ∧
      ∀ i ∈ J, ∀ p ∈ Y, ‖p‖ ≤ r → |S.φ i p - S.φ₀ p| ≤ S.c := by
  have h1 : {i | ∀ p ∈ Y, ‖p‖ ≤ r → |S.φ i p - S.φ₀ p| ≤ S.c} ∩ (I : Set ℕ)ᶜ ∈
      (hyperfilter ℕ : Filter ℕ) :=
    inter_mem (S.eventually_close Y r) (Set.Finite.compl_mem_hyperfilter I.finite_toSet)
  have h2 : ({i | ∀ p ∈ Y, ‖p‖ ≤ r → |S.φ i p - S.φ₀ p| ≤ S.c} ∩ (I : Set ℕ)ᶜ).Infinite :=
    fun hf => notMem_hyperfilter_of_finite hf h1
  obtain ⟨J, hJ, hcard⟩ := h2.exists_subset_card_eq K
  exact ⟨J, hcard, Finset.disjoint_left.2 fun i hi hi' => (hJ hi).2 hi', fun i hi => (hJ hi).1⟩

/-- **Choice of the displacement.** Some signs on `I ∪ J₁ ∪ J₂`, constant on `J₁` and opposite on
`J₂`, give a vector `v` such that the new generator `d = y + a v` lies within `2 - ε` of `x` and
satisfies `‖g + d‖ ≥ 2` for all `g ∈ D`. Here `y` is in the span of `D` and `x`, and
`2 - 2 ε ≤ a ≤ 2 - ε`. -/
theorem exists_displacement {D : AddSubgroup X} {I : Finset ℕ} (h : S.Inv D I) (hε : 0 < ε)
    (hε2 : ε < 2 / 9) {x : X} (hx : ∀ g ∈ D, 2 - ε < ‖x + g‖) {J₁ J₂ : Finset ℕ}
    (h1 : Disjoint J₁ I) (h2 : Disjoint J₂ I) (h12 : Disjoint J₁ J₂) :
    ∃ s : ℕ → ℝ, (∀ i, IsSign (s i)) ∧
      (∃ σ, IsSign σ ∧ (∀ i ∈ J₁, s i = σ) ∧ ∀ i ∈ J₂, s i = -σ) ∧
      ∃ (y : X) (a : ℝ), 2 - 2 * ε ≤ a ∧ a ≤ 2 - 2 * ε + ε ∧
        (∃ (m : ℝ) (e : X), e ∈ D ∧ y = x + m • (x + e)) ∧
        ‖y + a • ∑ i ∈ I ∪ J₁ ∪ J₂, s i • S.u i - x‖ ≤ 2 - ε ∧
        ∀ g ∈ D, 2 ≤ ‖g + (y + a • ∑ i ∈ I ∪ J₁ ∪ J₂, s i • S.u i)‖ := by
  classical
  set t := 2 - 2 * ε with ht
  have ht0 : 0 < t := by linarith
  have hΛ0 : 0 < S.Λ := by linarith [S.hΛ]
  set I' := I ∪ J₁ ∪ J₂ with hI'
  have hvn : ∀ s : ℕ → ℝ, (∀ i, IsSign (s i)) → ‖∑ i ∈ I', s i • S.u i‖ ≤ 1 := fun s hs =>
    S.hu I' s fun i _ => (hs i).abs.le
  obtain ⟨Z, hZ, hDZ⟩ := h.fin
  obtain ⟨W, hW, hWsum⟩ := h.weight
  -- points outside `G` never block
  have hout : ∀ g, 4 ≤ ‖x + g‖ → ∀ d, ‖d - x‖ ≤ 2 - ε → 2 ≤ ‖g + d‖ := by
    intro g hg d hd
    have e : x + g = (g + d) - (d - x) := by abel
    rw [e] at hg
    linarith [norm_sub_le (g + d) (d - x)]
  have hGfin : {g | g ∈ D ∧ ‖x + g‖ < 4}.Finite := by
    refine (finite_short h.sep hDZ (4 + ‖x‖)).subset ?_
    rintro g ⟨hg, hgx⟩
    refine ⟨hg, ?_⟩
    have := norm_sub_le (x + g) x
    rw [add_sub_cancel_left] at this
    linarith
  set G := hGfin.toFinset with hG
  have hmemG : ∀ g, g ∈ G ↔ g ∈ D ∧ ‖x + g‖ < 4 := fun g => by simp [hG]
  -- extension of signs on `I` to the fresh indices
  let ext : (ℕ → ℝ) → ℕ → ℝ := fun s i => if i ∈ J₁ then 1 else if i ∈ J₂ then -1 else s i
  have hext : ∀ s, (∀ i, IsSign (s i)) → ∀ i, IsSign (ext s i) := by
    intro s hs i
    simp only [ext]
    split_ifs
    exacts [Or.inl rfl, Or.inr rfl, hs i]
  have hextI : ∀ s, ∀ i ∈ I, ext s i = s i := by
    intro s i hi
    simp only [ext]
    rw [ite_eq_right fun h => Finset.disjoint_left.1 h1 h hi,
      ite_eq_right fun h => Finset.disjoint_left.1 h2 h hi]
  have hext1 : ∀ s, ∀ i ∈ J₁, ext s i = 1 := fun s i hi => by simp only [ext, ite_eq_left hi]
  have hext2 : ∀ s, ∀ i ∈ J₂, ext s i = -1 := fun s i hi => by
    simp only [ext]
    rw [ite_eq_right fun h => Finset.disjoint_left.1 h12 h hi, ite_eq_left hi]
  rcases G.eq_empty_or_nonempty with hGe | hGne
  · refine ⟨ext 1, hext _ fun _ => Or.inl rfl, ⟨1, Or.inl rfl, hext1 _, hext2 _⟩, x, t, le_rfl,
      by linarith, ⟨0, 0, zero_mem _, by simp⟩, ?_, ?_⟩
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
      nlinarith [hvn _ (hext 1 fun _ => Or.inl rfl)]
    · intro g hg
      refine hout g ?_ _ ?_
      · by_contra! hlt
        exact absurd ((hmemG g).2 ⟨hg, hlt⟩) (by simp [hGe])
      · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
        nlinarith [hvn _ (hext 1 fun _ => Or.inl rfl)]
  -- the number of long coordinates of `x + g`
  let A : X → Finset ℕ := fun g => I.filter fun i => S.θ ≤ |S.φ i (x + g)|
  obtain ⟨e, he, hemin⟩ := G.exists_min_image (fun g => (A g).card) hGne
  have heD := (hmemG e).1 he
  have hcount : ∀ g ∈ G, S.count I (g - e) ≤ 2 * (A g).card := by
    intro g hg
    have : (I.filter fun i => 2 * S.θ ≤ |S.φ i (g - e)|) ⊆ A g ∪ A e := by
      intro i hi
      obtain ⟨hiI, hi2⟩ := Finset.mem_filter.1 hi
      rw [Finset.mem_union]
      by_contra! hne
      simp only [A, Finset.mem_filter, hiI, true_and, not_le] at hne
      have e1 : S.φ i (g - e) = S.φ i (x + g) - S.φ i (x + e) := by
        rw [← map_sub]; congr 1; abel
      rw [e1] at hi2
      linarith [abs_sub (S.φ i (x + g)) (S.φ i (x + e))]
    have h3 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    have h4 := hemin g hg
    unfold count
    convert h3.trans (by omega : _ ≤ 2 * (A g).card)
  choose sg hsg hsg2 using exists_sign_mul
  -- both `v` and `-v` avoid all points except `e`
  obtain ⟨s, hs, hsG⟩ := exists_signs I ((G.erase e) ×ˢ (Finset.univ : Finset Bool))
    (fun p => A p.1) (fun p i => (bif p.2 then 1 else -1) * sg (S.φ i (x + p.1)))
    (fun p i => IsSign.mul (by cases p.2; exacts [Or.inr rfl, Or.inl rfl]) (hsg _))
    (fun p _ => Finset.filter_subset _ _) (by
      rw [Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      have h3 : ∑ g ∈ G.erase e, ((1 : ℝ) / 2) ^ (A g).card ≤
          ∑ g ∈ G.erase e, base ^ S.count I (g - e) := by
        refine Finset.sum_le_sum fun g hg => ?_
        rw [← base_sq, ← pow_mul]
        exact pow_le_pow_of_le_one base_pos.le base_lt_one.le
          (hcount g (Finset.mem_of_mem_erase hg))
      have h4 : ∑ g ∈ G.erase e, base ^ S.count I (g - e) ≤ ∑ w ∈ W, base ^ S.count I w := by
        rw [← Finset.sum_image (f := fun w => base ^ S.count I w) (g := fun g => g - e)
          fun a _ b _ hab => sub_left_injective hab]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by
          have := base_pos; positivity
        intro w hw
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hw
        have hgD := (hmemG g).1 (Finset.mem_of_mem_erase hg)
        refine (hW _).2 ⟨sub_mem hgD.1 heD.1, sub_ne_zero.2 (Finset.ne_of_mem_erase hg), ?_⟩
        have e1 : g - e = (x + g) - (x + e) := by abel
        rw [e1]
        linarith [norm_sub_le (x + g) (x + e)]
      push_cast
      linarith)
  -- the sign that is good for the exceptional point
  obtain ⟨σ, hσ, hσe⟩ := exists_sign_norm_le (x + e) (t • ∑ i ∈ I', ext s i • S.u i)
  set s' : ℕ → ℝ := fun i => σ * ext s i with hs'
  have hs'1 : ∀ i, IsSign (s' i) := fun i => hσ.mul (hext s hs i)
  set v := ∑ i ∈ I', s' i • S.u i with hv
  have hve : v = σ • ∑ i ∈ I', ext s i • S.u i := by
    rw [hv, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hs', smul_smul]
  rw [smul_comm, ← hve] at hσe
  have hfree : ∀ g ∈ G, g ≠ e → 2 + ε ≤ ‖x + g + t • v‖ := by
    intro g hg hge
    obtain ⟨i, hi, hsi⟩ := hsG (g, decide (σ = 1))
      (Finset.mem_product.2 ⟨Finset.mem_erase.2 ⟨hge, hg⟩, Finset.mem_univ _⟩)
    obtain ⟨hiI, hiθ⟩ := Finset.mem_filter.1 hi
    have hi' : i ∈ I' := by simp [hI', hiI]
    have hval : s' i = sg (S.φ i (x + g)) := by
      simp only [hs']
      rw [hextI s i hiI, hsi]
      rcases hσ with rfl | rfl <;> simp; norm_num
    have h3 := S.abs_φ_le i (x + g + t • v)
    rw [map_add, map_smul, smul_eq_mul, hv, S.φ_sum I' s' hi', hval,
      abs_add_sign (hsg _) (hsg2 _) ht0.le, ← hv] at h3
    have h4 : S.Λ * (2 + ε) ≤ S.Λ * ‖x + g + t • v‖ := by
      refine le_trans ?_ h3
      have : S.θ = S.Λ * (2 + ε) - t := rfl
      change S.θ ≤ |S.φ i (x + g)| at hiθ
      linarith
    exact le_of_mul_le_mul_left h4 hΛ0
  set z := x + e + t • v with hz
  have hzR : 2 - ε < ‖z‖ := (hx e heD.1).trans_le hσe
  have hz0 : 0 < ‖z‖ := by linarith
  have ha := norm_smul_div hε.le hz0
  have hv1 : ‖v‖ ≤ 1 := hvn s' hs'1
  have hd : x + (ε / ‖z‖) • (x + e) + (t * (1 + ε / ‖z‖)) • v = x + t • v + (ε / ‖z‖) • z := by
    rw [hz]; module
  have hdx : ‖x + t • v + (ε / ‖z‖) • z - x‖ ≤ 2 - ε := by
    have e1 : x + t • v + (ε / ‖z‖) • z - x = t • v + (ε / ‖z‖) • z := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [ha, norm_smul, Real.norm_of_nonneg ht0.le]
    nlinarith
  refine ⟨s', hs'1, ⟨σ, hσ, fun i hi => ?_, fun i hi => ?_⟩, x + (ε / ‖z‖) • (x + e),
    t * (1 + ε / ‖z‖), ?_, ?_, ⟨_, e, heD.1, rfl⟩, ?_, ?_⟩
  · simp only [hs']; rw [hext1 s i hi, mul_one]
  · simp only [hs']; rw [hext2 s i hi, mul_neg, mul_one]
  · have : 0 < ε / ‖z‖ := by positivity
    nlinarith
  · have : t * (ε / ‖z‖) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hz0]; nlinarith
    linarith
  · rw [hd]; exact hdx
  · intro g hg
    rw [hd]
    by_cases hgG : g ∈ G
    · by_cases hge : g = e
      · subst hge
        have e1 : g + (x + t • v + (ε / ‖z‖) • z) = z + (ε / ‖z‖) • z := by rw [hz]; abel
        rw [e1, norm_add_smul_div hε.le hz0]; linarith
      · have e1 : x + g + t • v = g + (x + t • v + (ε / ‖z‖) • z) - (ε / ‖z‖) • z := by abel
        have h3 := norm_sub_le (g + (x + t • v + (ε / ‖z‖) • z)) ((ε / ‖z‖) • z)
        rw [← e1, ha] at h3
        linarith [hfree g hgG hge]
    · refine hout g ?_ _ hdx
      by_contra! hlt
      exact hgG ((hmemG g).2 ⟨hg, hlt⟩)

end Sys

end SeparablePackingConstant
