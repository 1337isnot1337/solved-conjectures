import Conjectures.KleeTricotFlats.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Countable tilings of order one

In a completely metrizable real topological vector space every tile of a countable tiling of order
at most one contains a flat of codimension at most one. This is the case `s = 1` of the
Klee-Tricot conjecture, which Klee and Tricot deduced from their theorem on plump tilings. The
argument here is direct. A point is called good if near it every tile that touches a hyperplane from
one side contains that hyperplane locally. By the Baire category theorem a nonempty set of bad
points would, near one of its points, lie in a single tile, and smoothness excludes this.
-/

namespace KleeTricotFlats

open Set Topology Filter TopologicalSpace

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- The nonzero continuous functional `g` attains its minimum on `C` at `q`. -/
def Supp (C : Set X) (q : X) (g : X →L[ℝ] ℝ) : Prop :=
  g ≠ 0 ∧ ∀ x ∈ C, g q ≤ g x

/-- From each point `q` of `C`, every direction that points strictly to the inner side of a
supporting hyperplane enters the interior of `C`. -/
def Smooth (C : Set X) : Prop :=
  ∀ q ∈ C, ∀ g : X →L[ℝ] ℝ, Supp C q g → ∀ v, 0 < g v →
    ∃ δ > (0 : ℝ), ∀ t : ℝ, 0 < t → t ≤ δ → q + t • v ∈ interior C

/-- Inside `V`, the set `C` contains each of its supporting hyperplanes at points of `V`. -/
def FlatOn (V C : Set X) : Prop :=
  ∀ q ∈ V, q ∈ C → ∀ g : X →L[ℝ] ℝ, Supp C q g → ∀ c ∈ V, g c = g q → c ∈ C

theorem Supp.move {C : Set X} {q p : X} {g : X →L[ℝ] ℝ} (h : Supp C q g) (hp : g p = g q) :
    Supp C p g := ⟨h.1, fun x hx => hp ▸ h.2 x hx⟩

theorem FlatOn.mono {V W C : Set X} (h : FlatOn V C) (hW : W ⊆ V) : FlatOn W C :=
  fun q hq hqC g hg c hc => h q (hW hq) hqC g hg c (hW hc)

variable [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]

theorem eventually_line {x d : X} {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → x + t • d ∈ N := by
  have hc : Continuous fun t : ℝ => x + t • d := by fun_prop
  have h : (fun t : ℝ => x + t • d) ⁻¹' N ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hN)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h
  refine ⟨ε / 2, by positivity, fun t ht => hb ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  linarith

theorem Supp.lt_of_interior {C : Set X} {q x : X} {g : X →L[ℝ] ℝ} (h : Supp C q g)
    (hx : x ∈ interior C) : g q < g x := by
  obtain ⟨k, hk⟩ : ∃ k, g k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h.1 (ContinuousLinearMap.ext hcon)
  obtain ⟨δ, hδ, hl⟩ := eventually_line (d := -(g k) • k) (mem_interior_iff_mem_nhds.1 hx)
  have h1 := h.2 _ (hl δ (abs_of_pos hδ).le)
  simp only [map_add, map_smul, smul_eq_mul] at h1
  have : 0 < δ * (g k * g k) := mul_pos hδ (mul_self_pos.2 hk)
  nlinarith

theorem exists_supp {C : Set X} (hC : IsBody C) {q : X} (hq : q ∉ interior C) :
    ∃ g : X →L[ℝ] ℝ, Supp C q g := by
  obtain ⟨g, hg, h⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hC.convex hq hC.interior_nonempty
  exact ⟨-g, neg_ne_zero.2 hg, fun x hx => by simpa using h x hx⟩

/-- The last point of a closed set on a segment that starts in it and ends outside. -/
theorem last_exit {C : Set X} (hC : IsClosed C) {q c : X} (hq : q ∈ C) (hc : c ∉ C) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ q + s • (c - q) ∈ C ∧ q + s • (c - q) ∉ interior C ∧
      ∀ t, s < t → t ≤ 1 → q + t • (c - q) ∉ C := by
  have hcont : Continuous fun t : ℝ => q + t • (c - q) := by fun_prop
  have hK : IsCompact (Icc (0 : ℝ) 1 ∩ (fun t : ℝ => q + t • (c - q)) ⁻¹' C) :=
    isCompact_Icc.inter_right (hC.preimage hcont)
  obtain ⟨s, ⟨hs, hsC⟩, hmax⟩ := hK.exists_isGreatest ⟨0, by simp, by simpa using hq⟩
  have hs1 : s < 1 := by
    rcases hs.2.lt_or_eq with h | h
    · exact h
    · subst h
      exact absurd (by simpa using hsC) hc
  have hafter : ∀ t, s < t → t ≤ 1 → q + t • (c - q) ∉ C := fun t h1 h2 h3 =>
    absurd (hmax ⟨⟨hs.1.trans h1.le, h2⟩, h3⟩) (not_le.2 h1)
  refine ⟨s, hs.1, hs1, hsC, fun hint => ?_, hafter⟩
  obtain ⟨δ, hδ, hl⟩ := eventually_line (d := c - q) (mem_interior_iff_mem_nhds.1 hint)
  have hm : 0 < min δ (1 - s) := lt_min hδ (by linarith)
  refine hafter (s + min δ (1 - s)) (by linarith) (by linarith [min_le_right δ (1 - s)]) ?_
  have := hl (min δ (1 - s)) (by rw [abs_of_pos hm]; exact min_le_left _ _)
  convert this using 1
  module

/-- A neighbourhood all of whose segments stay in a given neighbourhood, star-shaped at the
centre. -/
theorem exists_segment_nhds {z : X} {U : Set X} (hU : U ∈ 𝓝 z) :
    ∃ V ∈ 𝓝 z, (∀ a ∈ V, ∀ b ∈ V, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → a + t • (b - a) ∈ U) ∧
      ∀ a ∈ V, ∀ t : ℝ, |t| ≤ 1 → z + t • (a - z) ∈ V := by
  have hc : Continuous fun p : X × X => z + (p.1 + p.2) := by fun_prop
  have h : (fun p : X × X => z + (p.1 + p.2)) ⁻¹' U ∈ 𝓝 ((0 : X), (0 : X)) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hU)
  rw [nhds_prod_eq] at h
  obtain ⟨W, hW, hWU⟩ := mem_prod_self_iff.1 h
  obtain ⟨B, ⟨hB, hbal⟩, hBW⟩ := (nhds_basis_balanced ℝ X).mem_iff.1 hW
  have hsm : ∀ {t : ℝ} {x : X}, |t| ≤ 1 → x ∈ B → t • x ∈ B := fun ht hx =>
    hbal _ (by simpa using ht) (smul_mem_smul_set hx)
  have hcz : Continuous fun x : X => x - z := by fun_prop
  refine ⟨(fun x => x - z) ⁻¹' B, hcz.continuousAt.preimage_mem_nhds (by simpa using hB), ?_, ?_⟩
  · intro a ha b hb t h0 h1
    have h2 : ((1 - t) • (a - z), t • (b - z)) ∈ W ×ˢ W :=
      ⟨hBW (hsm (abs_le.2 ⟨by linarith, by linarith⟩) ha),
        hBW (hsm (abs_le.2 ⟨by linarith, by linarith⟩) hb)⟩
    have h3 := hWU h2
    simp only [mem_preimage] at h3
    convert h3 using 1
    module
  · intro a ha t ht
    simpa using hsm ht ha

theorem flat_extend {C N : Set X} {x d : X} {h : X →L[ℝ] ℝ} (hN : N ∈ 𝓝 x) (hf : FlatOn N C)
    (hx : x ∈ C) (hs : Supp C x h) (hd : h d = 0) {η : ℝ} (hη : 0 < η) :
    ∃ t, 0 < t ∧ t ≤ η ∧ x + t • d ∈ C := by
  obtain ⟨δ, hδ, hl⟩ := eventually_line (d := d) hN
  have hm : 0 < min δ η := lt_min hδ hη
  exact ⟨min δ η, hm, min_le_right _ _, hf x (mem_of_mem_nhds hN) hx h hs _
    (hl _ (by rw [abs_of_pos hm]; exact min_le_left _ _)) (by simp [hd])⟩

/-- If every point outside the convex set `A` is locally flat for `C`, and `A` misses the interior
of `C`, then `C` is flat also across `A`. -/
theorem flatOn_of_flat_off {C A U V : Set X} (hC : IsBody C) (hsm : Smooth C) (hA : Convex ℝ A)
    (hAC : ∀ x ∈ A, x ∉ interior C) (hU : IsOpen U)
    (hflat : ∀ x ∈ U, x ∉ A → ∃ N ∈ 𝓝 x, FlatOn N C)
    (hV : ∀ a ∈ V, ∀ b ∈ V, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → a + t • (b - a) ∈ U) : FlatOn V C := by
  intro q hqV hqC g hg c hcV hgc
  by_contra hcC
  obtain ⟨s, hs0, hs1, hsC, -, hafter⟩ := last_exit hC.isClosed hqC hcC
  have hU' : q + s • (c - q) ∈ U := hV q hqV c hcV s hs0 hs1.le
  set u := c - q with hu
  have hgu : g u = 0 := by simp [hu, hgc]
  set q' := q + s • u with hq'
  have hgq' : g q' = g q := by simp [hq', hgu]
  have hsup' : Supp C q' g := hg.move hgq'
  have hexit : ∀ t, 0 < t → t ≤ 1 - s → q' + t • u ∉ C := by
    intro t h0 h1 h2
    refine hafter (s + t) (by linarith) (by linarith) ?_
    convert h2 using 1
    rw [hq']; module
  by_cases hq'A : q' ∈ A
  swap
  · obtain ⟨N, hN, hNf⟩ := hflat q' hU' hq'A
    obtain ⟨t, h0, h1, h2⟩ := flat_extend hN hNf hsC hsup' hgu (sub_pos.2 hs1)
    exact hexit t h0 h1 h2
  have hAle : ∀ a ∈ A, g a ≤ g q' := by
    intro a ha
    by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hl⟩ := hsm q' hsC g hsup' (a - q') (by simpa using hlt)
    have hm : (0 : ℝ) < min δ 1 := lt_min hδ one_pos
    exact hAC _ (hA.add_smul_sub_mem hq'A ha ⟨hm.le, min_le_right _ _⟩) (hl _ hm (min_le_left _ _))
  obtain ⟨i, hi⟩ := hC.interior_nonempty
  set v := i - q' with hv
  have hgv : 0 < g v := by
    have := hsup'.lt_of_interior hi
    simpa [hv] using this
  -- a small box around `q'`
  obtain ⟨ε, hε, hbox⟩ : ∃ ε > 0, ∀ a b : ℝ, 0 ≤ a → a ≤ ε → 0 ≤ b → b ≤ ε →
      q' + (a • u + b • v) ∈ U := by
    have hc : Continuous fun p : ℝ × ℝ => q' + (p.1 • u + p.2 • v) := by fun_prop
    have h : (fun p : ℝ × ℝ => q' + (p.1 • u + p.2 • v)) ⁻¹' U ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
      hc.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hU')
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h
    refine ⟨ε / 2, by positivity, fun a b h1 h2 h3 h4 => ?_⟩
    have : ((a, b) : ℝ × ℝ) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      simp only [dist_zero_right, Real.norm_eq_abs]
      rw [abs_of_nonneg h1, abs_of_nonneg h3]
      exact ⟨by linarith, by linarith⟩
    exact hb this
  obtain ⟨ε, hε, hε1, hεs, hbox⟩ : ∃ ε > 0, ε ≤ 1 ∧ ε ≤ 1 - s ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ ε → 0 ≤ b → b ≤ ε → q' + (a • u + b • v) ∈ U := by
    refine ⟨min ε (min 1 (1 - s)), lt_min hε (lt_min one_pos (by linarith)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun a b h1 h2 h3 h4 => hbox a b h1 (h2.trans (min_le_left _ _)) h3
        (h4.trans (min_le_left _ _))⟩
  have he : q' + ε • v ∈ interior C := hC.convex.add_smul_sub_mem_interior hsC hi ⟨hε, hε1⟩
  have hc' : q' + ε • u ∉ C := hexit ε hε hεs
  obtain ⟨σ, hσ0, hσ1, hrC, hrint, -⟩ := last_exit hC.isClosed (interior_subset he) hc'
  set r := (q' + ε • v) + σ • ((q' + ε • u) - (q' + ε • v)) with hr
  have hrform : r = q' + ((σ * ε) • u + ((1 - σ) * ε) • v) := by rw [hr]; module
  obtain ⟨h, hh⟩ := exists_supp hC hrint
  have h1 : h r < h (q' + ε • v) := hh.lt_of_interior he
  have h2 : h r ≤ h q' := hh.2 _ hsC
  have hgr : g q' < g r := by
    rw [hrform]
    simp only [map_add, map_smul, smul_eq_mul, hgu]
    have : 0 < (1 - σ) * ε * g v := mul_pos (mul_pos (by linarith) hε) hgv
    linarith
  rcases h2.eq_or_lt with heq | hlt
  · obtain ⟨δ, hδ, hl⟩ := hsm q' hsC g hsup' (r - q') (by simpa using hgr)
    have := (hh.move heq.symm).lt_of_interior (hl δ hδ le_rfl)
    simp [heq] at this
  · have hhr : h r = h q' + (σ * ε * h u + (1 - σ) * ε * h v) := by
      rw [hrform]; simp [mul_assoc]
    have h1' : h r < h q' + ε * h v := by simpa using h1
    have hcu : h q' + ε * h u < h r := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_nonneg hσ0 (sub_nonneg.2 hcon),
        mul_pos (sub_pos.2 hσ1) (sub_pos.2 h1')]
    have hD : 0 < -(ε * h u) := by linarith
    set l := (h q' - h r) / (-(ε * h u)) with hl
    have hl0 : 0 < l := div_pos (by linarith) hD
    have hl1 : l < 1 := by rw [hl, div_lt_one hD]; linarith
    have hleq : l * -(ε * h u) = h q' - h r := div_mul_cancel₀ _ hD.ne'
    set w := q' + (l * ε) • u with hw
    have hwC : w ∉ C := hexit _ (by positivity) ((mul_le_of_le_one_left hε.le hl1.le).trans hεs)
    have hhw : h w = h r := by
      simp only [hw, map_add, map_smul, smul_eq_mul]; linarith
    obtain ⟨τ, hτ0, hτ1, hτC, -, hτa⟩ := last_exit hC.isClosed hrC hwC
    set r' := r + τ • (w - r) with hr'
    have hr'form : r' = q' + (((1 - τ) * (σ * ε) + τ * (l * ε)) • u +
        ((1 - τ) * ((1 - σ) * ε)) • v) := by rw [hr', hw, hrform]; module
    have hr'U : r' ∈ U := by
      rw [hr'form]
      have a1 : 0 ≤ 1 - τ := by linarith
      have a2 : 0 ≤ 1 - σ := by linarith
      have b1 : σ * ε ≤ ε := mul_le_of_le_one_left hε.le hσ1.le
      have b2 : l * ε ≤ ε := mul_le_of_le_one_left hε.le hl1.le
      have b3 : (1 - σ) * ε ≤ ε := mul_le_of_le_one_left hε.le (by linarith)
      have b0 : 0 ≤ (1 - σ) * ε := by positivity
      refine hbox _ _ (by positivity) ?_ (by positivity) ?_
      · linarith [mul_le_mul_of_nonneg_left b1 a1, mul_le_mul_of_nonneg_left b2 hτ0]
      · exact (mul_le_of_le_one_left b0 (by linarith)).trans b3
    have hr'A : r' ∉ A := by
      intro hcon
      have h5 := hAle _ hcon
      have h6 : g r' = g q' + (1 - τ) * ((1 - σ) * ε) * g v := by
        rw [hr'form]; simp [hgu]
      have : 0 < (1 - τ) * ((1 - σ) * ε) * g v :=
        mul_pos (mul_pos (by linarith) (mul_pos (by linarith) hε)) hgv
      linarith
    obtain ⟨N, hN, hNf⟩ := hflat r' hr'U hr'A
    have hhr' : h r' = h r := by simp [hr', hhw]
    obtain ⟨t, ht0, ht1, ht⟩ := flat_extend (d := w - r) hN hNf hτC (hh.move hhr')
      (by simp [hhw]) (sub_pos.2 hτ1)
    refine hτa (τ + t) (by linarith) (by linarith) ?_
    convert ht using 1
    rw [hr']; module

omit [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] in
/-- Two different tiles cannot have crossing supporting hyperplanes near a common point. -/
theorem no_crossing {T₁ T₂ V W : Set X} {g₁ g₂ : X →L[ℝ] ℝ} {r₁ r₂ m p : X}
    (hsm₁ : Smooth T₁) (hsm₂ : Smooth T₂) (hd : Disjoint (interior T₁) (interior T₂))
    (hf₁ : FlatOn V T₁) (hf₂ : FlatOn V T₂) (hWV : W ⊆ V)
    (hseg : ∀ a ∈ W, ∀ b ∈ W, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → a + t • (b - a) ∈ V)
    (hr₁W : r₁ ∈ W) (hr₂W : r₂ ∈ W) (hpW : p ∈ W) (hr₁ : r₁ ∈ T₁) (hr₂ : r₂ ∈ T₂)
    (hs₁ : Supp T₁ r₁ g₁) (hs₂ : Supp T₂ r₂ g₂) (hm₁ : g₁ r₁ < g₁ m) (hm₂ : g₂ r₂ < g₂ m)
    (hp₂ : g₂ p = g₂ r₂) (hp₁ : g₁ r₁ ≤ g₁ p) (h₁₂ : g₁ r₂ < g₁ r₁) : False := by
  have hD : 0 < g₁ p - g₁ r₂ := by linarith
  set t := (g₁ r₁ - g₁ r₂) / (g₁ p - g₁ r₂) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hD.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hD]; linarith
  have hteq : t * (g₁ p - g₁ r₂) = g₁ r₁ - g₁ r₂ := div_mul_cancel₀ _ hD.ne'
  set x := r₂ + t • (p - r₂) with hx
  have hxV : x ∈ V := hseg _ hr₂W _ hpW t ht0 ht1
  have hx₁ : g₁ x = g₁ r₁ := by
    simp only [hx, map_add, map_smul, map_sub, smul_eq_mul]; linarith
  have hx₂ : g₂ x = g₂ r₂ := by simp [hx, hp₂]
  have hxT₁ := hf₁ r₁ (hWV hr₁W) hr₁ g₁ hs₁ x hxV hx₁
  have hxT₂ := hf₂ r₂ (hWV hr₂W) hr₂ g₂ hs₂ x hxV hx₂
  obtain ⟨δ₁, hδ₁, hl₁⟩ := hsm₁ x hxT₁ g₁ (hs₁.move hx₁) (m - x) (by simp [hx₁, hm₁])
  obtain ⟨δ₂, hδ₂, hl₂⟩ := hsm₂ x hxT₂ g₂ (hs₂.move hx₂) (m - x) (by simp [hx₂, hm₂])
  have hm : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  exact Set.disjoint_left.1 hd (hl₁ _ hm (min_le_left _ _)) (hl₂ _ hm (min_le_right _ _))

/-- If all other tiles are flat near a point `z` of the tile `A`, then `A` contains its supporting
hyperplane at `z` locally. -/
theorem flat_at_of_others {𝒯 : Set (Set X)} (h𝒯 : IsTiling 𝒯) (hsm : ∀ T ∈ 𝒯, Smooth T)
    {A V : Set X} (hA : A ∈ 𝒯) {z : X} (hV : V ∈ 𝓝 z)
    (hflat : ∀ T ∈ 𝒯, T ≠ A → FlatOn V T) (hz : z ∈ A) {f : X →L[ℝ] ℝ} (hf : Supp A z f) :
    ∃ N ∈ 𝓝 z, ∀ c ∈ N, f c = f z → c ∈ A := by
  by_contra hbad
  push Not at hbad
  have hAb := h𝒯.isBody A hA
  obtain ⟨W, hW, hseg, hstar⟩ := exists_segment_nhds hV
  have hzW := mem_of_mem_nhds hW
  have hWV : W ⊆ V := fun a ha => by simpa using hseg a ha a ha 0 le_rfl zero_le_one
  obtain ⟨i, hi⟩ := hAb.interior_nonempty
  -- tiles that come close to `z` strictly below its supporting hyperplane
  have key : ∀ N ∈ 𝓝 z, ∃ T ∈ 𝒯, T ≠ A ∧ ∃ r ∈ N, r ∈ W ∧ ∃ g : X →L[ℝ] ℝ,
      r ∈ T ∧ Supp T r g ∧ f z < f r ∧ g z < g r := by
    intro N hN
    obtain ⟨N', hN', hsegN, hstarN⟩ := exists_segment_nhds (inter_mem hN hW)
    have hN'N : N' ⊆ N ∩ W := fun a ha => by simpa using hsegN a ha a ha 0 le_rfl zero_le_one
    obtain ⟨c, hc, hfc, hcA⟩ := hbad _ (interior_mem_nhds.2 hN')
    obtain ⟨δ, hδ, hl⟩ := eventually_line (d := i - z)
      ((isOpen_interior.inter hAb.isClosed.isOpen_compl).mem_nhds ⟨hc, hcA⟩)
    have hy := hl δ (abs_of_pos hδ).le
    set y := c + δ • (i - z)
    have hfi := hf.lt_of_interior hi
    have hfy : f z < f y := by
      have : 0 < δ * (f i - f z) := mul_pos hδ (by linarith)
      simp only [y, map_add, map_smul, map_sub, smul_eq_mul, hfc]; linarith
    obtain ⟨T, hT, hyT⟩ := h𝒯.exists_mem y
    have hTA : T ≠ A := fun h => hy.2 (h ▸ hyT)
    have hTb := h𝒯.isBody T hT
    have hzT : z ∉ T := by
      intro hzT
      obtain ⟨η, hη, hη'⟩ := hsm A hA z hz f hf (y - z) (by simpa using hfy)
      have hm : (0 : ℝ) < min η 1 := lt_min hη one_pos
      exact h𝒯.notMem_interior hT hA hTA
        (hTb.convex.add_smul_sub_mem hzT hyT ⟨hm.le, min_le_right _ _⟩)
        (hη' _ hm (min_le_left _ _))
    obtain ⟨s, hs0, hs1, hrT, hrint, hafter⟩ := last_exit hTb.isClosed hyT hzT
    set r := y + s • (z - y) with hr
    have hrN' : r ∈ N' := by
      have := hstarN y (interior_subset hy.1) (1 - s) (abs_le.2 ⟨by linarith, by linarith⟩)
      convert this using 1
      rw [hr]; module
    have hrNW := hN'N hrN'
    obtain ⟨g, hg⟩ := exists_supp hTb hrint
    refine ⟨T, hT, hTA, r, hrNW.1, hrNW.2, g, hrT, hg, ?_, ?_⟩
    · have : 0 < (1 - s) * (f y - f z) := mul_pos (by linarith) (by linarith)
      simp only [hr, map_add, map_smul, map_sub, smul_eq_mul]; linarith
    · by_contra hcon
      push Not at hcon
      rcases hcon.eq_or_lt with h | h
      · exact hzT (hflat T hT hTA r (hWV hrNW.2) hrT g hg z (hWV hzW) h.symm)
      · obtain ⟨η, hη, hη'⟩ := hsm T hT r hrT g hg (z - y) (by
          have h1 : g r = g y + s * (g z - g y) := by simp [hr]
          have h2 : (1 - s) * (g z - g y) = g z - g r := by rw [h1]; ring
          have h3 : 0 < (1 - s) * (g z - g y) := by linarith
          simpa using (mul_pos_iff_of_pos_left (by linarith)).1 h3)
        have hm : 0 < min η (1 - s) := lt_min hη (by linarith)
        refine hafter (s + min η (1 - s)) (by linarith) (by linarith [min_le_right η (1 - s)]) ?_
        convert interior_subset (hη' _ hm (min_le_left _ _)) using 1
        rw [hr]; module
  -- interior points of `A` near `z` lie on the same side as `z`
  have side : ∀ T ∈ 𝒯, T ≠ A → ∀ r ∈ W, ∀ g : X →L[ℝ] ℝ, r ∈ T → Supp T r g → g z < g r →
      ∀ x ∈ W, x ∈ interior A → g x < g r := by
    intro T hT hTA r hrW g hrT hg hzr x hxW hxA
    by_contra hcon
    push Not at hcon
    have hD : 0 < g x - g z := by linarith
    set t := (g r - g z) / (g x - g z) with ht
    have ht0 : 0 < t := div_pos (by linarith) hD
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hD]; linarith
    have hteq : t * (g x - g z) = g r - g z := div_mul_cancel₀ _ hD.ne'
    have hp := hAb.convex.add_smul_sub_mem_interior hz hxA ⟨ht0, ht1⟩
    refine h𝒯.notMem_interior hT hA hTA ?_ hp
    refine hflat T hT hTA r (hWV hrW) hrT g hg _ (hseg z hzW x hxW t ht0.le ht1) ?_
    simp only [map_add, map_smul, map_sub, smul_eq_mul]; linarith
  -- a direction `v` into `A`
  have hWi : interior W ∈ 𝓝 z := interior_mem_nhds.2 hW
  have hAWo : IsOpen (interior A ∩ interior W) := isOpen_interior.inter isOpen_interior
  obtain ⟨v, hvA, hvW'⟩ : ∃ v : X, z + v ∈ interior A ∩ interior W ∧ z - v ∈ W := by
    obtain ⟨δ, hδ, hl⟩ := eventually_line (d := i - z) hWi
    have hm : (0 : ℝ) < min δ 1 := lt_min hδ one_pos
    refine ⟨min δ 1 • (i - z),
      ⟨hAb.convex.add_smul_sub_mem_interior hz hi ⟨hm, min_le_right _ _⟩,
        hl _ (by rw [abs_of_pos hm]; exact min_le_left _ _)⟩, ?_⟩
    have := interior_subset (hl (-min δ 1) (by rw [abs_neg, abs_of_pos hm]; exact min_le_left _ _))
    convert this using 1
    module
  have near : ∀ x ∈ interior A ∩ interior W, ∀ k : ℝ,
      {r : X | x + k • (r - z) ∈ interior A ∩ interior W} ∈ 𝓝 z := by
    intro x hx k
    have hc : Continuous fun r : X => x + k • (r - z) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (hAWo.mem_nhds (by simpa using hx))
  have far : ∀ T ∈ 𝒯, T ≠ A → ∀ r ∈ W, ∀ g : X →L[ℝ] ℝ, r ∈ T → Supp T r g → g z < g r →
      z + v + (2 : ℝ) • (r - z) ∈ interior A ∩ interior W → g r < g (z - v) := by
    intro T hT hTA r hrW g hrT hg hzr hx
    have := side T hT hTA r hrW g hrT hg hzr _ (interior_subset hx.2) hx.1
    simp only [map_add, map_smul, map_sub, smul_eq_mul] at this ⊢
    linarith
  -- the first tile
  obtain ⟨T₁, hT₁, hTA₁, r₁, hrN₁, hrW₁, g₁, hrT₁, hg₁, hfr₁, hzr₁⟩ := key _ (near _ hvA 2)
  have hfar₁ := far T₁ hT₁ hTA₁ r₁ hrW₁ g₁ hrT₁ hg₁ hzr₁ hrN₁
  obtain ⟨t, ht0, htp⟩ : ∃ t : ℝ, 0 < t ∧ z + t • (r₁ - z) ∈ interior A ∩ interior W := by
    obtain ⟨δ, hδ, hl⟩ := hsm A hA z hz f hf (r₁ - z) (by simpa using hfr₁)
    obtain ⟨η, hη, hl'⟩ := eventually_line (d := r₁ - z) hWi
    have hm : 0 < min δ η := lt_min hδ hη
    exact ⟨min δ η, hm, hl _ hm (min_le_left _ _),
      hl' _ (by rw [abs_of_pos hm]; exact min_le_right _ _)⟩
  -- the second tile, much closer to `z`
  obtain ⟨T₂, hT₂, hTA₂, r₂, ⟨⟨hrN₂, hrp₂⟩, h₁₂⟩, hrW₂, g₂, hrT₂, hg₂, -, hzr₂⟩ :=
    key _ (inter_mem (inter_mem (near _ hvA 2) (near _ htp 1))
      ((isOpen_lt g₁.continuous continuous_const).mem_nhds hzr₁))
  have hfar₂ := far T₂ hT₂ hTA₂ r₂ hrW₂ g₂ hrT₂ hg₂ hzr₂ hrN₂
  have h₂₁ : g₂ r₁ < g₂ r₂ := by
    have h := side T₂ hT₂ hTA₂ r₂ hrW₂ g₂ hrT₂ hg₂ hzr₂ _ (interior_subset hrp₂.2) hrp₂.1
    simp only [map_add, map_smul, map_sub, smul_eq_mul] at h
    have h' : t * (g₂ r₁ - g₂ z) < 0 := by linarith
    have := neg_of_mul_neg_right h' ht0.le
    linarith
  have hne : T₁ ≠ T₂ := by
    rintro rfl
    exact absurd (hg₁.2 r₂ hrT₂) (not_le.2 h₁₂)
  have hd := h𝒯.disjoint T₁ hT₁ T₂ hT₂ hne
  have cut : ∀ g : X →L[ℝ] ℝ, ∀ r : X, g z < g r → g r < g (z - v) →
      ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ g (z + s • ((z - v) - z)) = g r := by
    intro g r h1 h2
    have hD : 0 < g (z - v) - g z := by linarith
    refine ⟨(g r - g z) / (g (z - v) - g z), div_pos (by linarith) hD,
      by rw [div_le_one hD]; linarith, ?_⟩
    rw [map_add, map_smul, map_sub g (z - v) z, smul_eq_mul, div_mul_cancel₀ _ hD.ne']
    ring
  have mono : ∀ g : X →L[ℝ] ℝ, ∀ s s' : ℝ, g z < g (z - v) → s ≤ s' →
      g (z + s • ((z - v) - z)) ≤ g (z + s' • ((z - v) - z)) := by
    intro g s s' h1 h2
    rw [map_add, map_add, map_smul, map_smul, map_sub, smul_eq_mul, smul_eq_mul]
    nlinarith
  obtain ⟨s₁, h1, h1', hs₁⟩ := cut g₁ r₁ hzr₁ hfar₁
  obtain ⟨s₂, h2, h2', hs₂⟩ := cut g₂ r₂ hzr₂ hfar₂
  have hpW₁ := hstar _ hvW' s₁ (by rwa [abs_of_pos h1])
  have hpW₂ := hstar _ hvW' s₂ (by rwa [abs_of_pos h2])
  rcases le_total s₁ s₂ with h | h
  · exact no_crossing (hsm _ hT₁) (hsm _ hT₂) hd (hflat _ hT₁ hTA₁) (hflat _ hT₂ hTA₂) hWV hseg
      hrW₁ hrW₂ hpW₂ hrT₁ hrT₂ hg₁ hg₂ hfar₁ hfar₂ hs₂
      (hs₁ ▸ mono g₁ _ _ (hzr₁.trans hfar₁) h) h₁₂
  · exact no_crossing (hsm _ hT₂) (hsm _ hT₁) hd.symm (hflat _ hT₂ hTA₂) (hflat _ hT₁ hTA₁) hWV
      hseg hrW₂ hrW₁ hpW₁ hrT₂ hrT₁ hg₂ hg₁ hfar₂ hfar₁ hs₁
      (hs₂ ▸ mono g₂ _ _ (hzr₂.trans hfar₂) h) h₂₁

/-- In a countable tiling of a completely metrizable space by smooth bodies, near every point all
tiles are flat. -/
theorem all_points_good [IsCompletelyMetrizableSpace X] {𝒯 : Set (Set X)} (hcount : 𝒯.Countable)
    (h𝒯 : IsTiling 𝒯) (hsm : ∀ T ∈ 𝒯, Smooth T) (p : X) :
    ∃ N ∈ 𝓝 p, ∀ T ∈ 𝒯, FlatOn N T := by
  set G : Set X := {p | ∃ N ∈ 𝓝 p, ∀ T ∈ 𝒯, FlatOn N T} with hG
  have hGo : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨N, hN, h⟩
    filter_upwards [eventually_mem_nhds_iff.2 hN] with y hy using ⟨N, hy, h⟩
  by_contra hp
  have hcl : IsClosed Gᶜ := hGo.isClosed_compl
  have : IsCompletelyMetrizableSpace ↥(Gᶜ) := hcl.isCompletelyMetrizableSpace
  have : Nonempty ↥(Gᶜ) := ⟨⟨p, hp⟩⟩
  have : Countable 𝒯 := hcount
  obtain ⟨⟨A, hA⟩, ⟨⟨z, hzG⟩, hz⟩⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun T : 𝒯 => (Subtype.val : ↥(Gᶜ) → X) ⁻¹' (T : Set X))
    (fun T => (h𝒯.isBody T T.2).isClosed.preimage continuous_subtype_val) (by
      ext x
      obtain ⟨T, hT, hx⟩ := h𝒯.exists_mem (x : X)
      simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
      exact ⟨⟨T, hT⟩, hx⟩)
  obtain ⟨U₀, hU₀, hUA⟩ := mem_nhds_subtype _ _ _ |>.1 (mem_interior_iff_mem_nhds.1 hz)
  obtain ⟨U, hUU, hUo, hzU⟩ := mem_nhds_iff.1 hU₀
  have hAb := h𝒯.isBody A hA
  have hoff : ∀ x ∈ U, x ∉ A → ∃ N ∈ 𝓝 x, ∀ T ∈ 𝒯, FlatOn N T := by
    intro x hx hxA
    by_contra hcon
    exact hxA (hUA (a := ⟨x, hcon⟩) (hUU hx))
  have others : ∀ V : Set X, (∀ a ∈ V, ∀ b ∈ V, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → a + t • (b - a) ∈ U) →
      ∀ T ∈ 𝒯, T ≠ A → FlatOn V T := by
    intro V hV T hT hTA
    refine flatOn_of_flat_off (h𝒯.isBody T hT) (hsm T hT) hAb.convex
      (fun x hx => h𝒯.notMem_interior hA hT hTA.symm hx) hUo (fun x hx hxA => ?_) hV
    obtain ⟨N, hN, h⟩ := hoff x hx hxA
    exact ⟨N, hN, h T hT⟩
  obtain ⟨V, hV, hseg, -⟩ := exists_segment_nhds (hUo.mem_nhds hzU)
  refine hzG ⟨V, hV, fun T hT => ?_⟩
  by_cases hTA : T = A
  swap
  · exact others V hseg T hT hTA
  subst hTA
  intro q hq hqT g hg c hc hgc
  by_contra hcT
  obtain ⟨s, hs0, hs1, hsT, -, hafter⟩ := last_exit hAb.isClosed hqT hcT
  have hgu : g (c - q) = 0 := by simp [hgc]
  obtain ⟨V', hV', hseg', -⟩ :=
    exists_segment_nhds (hUo.mem_nhds (hseg q hq c hc s hs0 hs1.le))
  obtain ⟨N, hN, hflat⟩ := flat_at_of_others h𝒯 hsm hT hV' (others V' hseg') hsT
    (hg.move (p := q + s • (c - q)) (by simp [hgu]))
  obtain ⟨δ, hδ, hl⟩ := eventually_line (d := c - q) hN
  have hm : 0 < min δ (1 - s) := lt_min hδ (by linarith)
  refine hafter (s + min δ (1 - s)) (by linarith) (by linarith [min_le_right δ (1 - s)]) ?_
  have := hflat _ (hl _ (by rw [abs_of_pos hm]; exact min_le_left _ _)) (by simp [hgu])
  convert this using 1
  module

/-- Supporting cones of dimension at most one make a body smooth. -/
theorem smooth_of_suppDim_le_one {C : Set X} (hC : IsBody C) (h : ∀ p ∈ C, suppDim C p ≤ 1) :
    Smooth C := by
  intro q hq g hg v hv
  -- it is enough to enter the interior once
  suffices hex : ∃ δ : ℝ, 0 < δ ∧ q + δ • v ∈ interior C by
    obtain ⟨δ, hδ, hi⟩ := hex
    refine ⟨δ, hδ, fun t h0 h1 => ?_⟩
    have := hC.convex.add_smul_sub_mem_interior hq hi
      (t := t / δ) ⟨by positivity, (div_le_one hδ).2 h1⟩
    convert this using 2
    rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hδ.ne']
  by_contra hno
  push Not at hno
  have hray : Convex ℝ ((fun t : ℝ => q + t • v) '' Ioi 0) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ x y hx hy hxy
    refine ⟨x * a + y * b, ?_, ?_⟩
    · exact (convex_Ioi (0 : ℝ)) ha hb hx hy hxy
    · have : y = 1 - x := by linarith
      subst this; module
  obtain ⟨k, u, hk1, hk2⟩ := geometric_hahn_banach_open hC.convex.interior isOpen_interior hray
    (Set.disjoint_left.2 (by
      rintro _ hx ⟨t, ht, rfl⟩
      exact hno t ht hx))
  have hkC : ∀ x ∈ C, k x ≤ u := by
    intro x hx
    have hcl : x ∈ closure (interior C) := by
      rw [hC.convex.closure_interior_eq_closure_of_nonempty_interior hC.interior_nonempty]
      exact subset_closure hx
    exact closure_minimal (fun y hy => (hk1 y hy).le)
      (isClosed_le k.continuous continuous_const) hcl
  have hray' : ∀ t : ℝ, 0 < t → u ≤ k q + t * k v := fun t ht => by
    simpa using hk2 _ ⟨t, ht, rfl⟩
  have huq : u ≤ k q := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : 0 < ε / (|k v| + 1) := by positivity
    have h2 := hray' _ h1
    have h3 : ε / (|k v| + 1) * k v ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [le_abs_self (k v)]
    linarith
  have hkq : k q = u := le_antisymm (hkC q hq) huq
  have hkv : 0 ≤ k v := by
    have := hray' 1 one_pos
    linarith
  have := Module.Free.of_divisionRing ℝ ↥(Submodule.span ℝ (suppCone C q))
  obtain ⟨w, hw⟩ := (rank_submodule_le_one_iff' _).1 (h q hq)
  have h1 : (k : X →ₗ[ℝ] ℝ) ∈ suppCone C q := fun x hx => by
    simpa [hkq] using hkC x hx
  have h2 : (-g : X →L[ℝ] ℝ).toLinearMap ∈ suppCone C q := fun x hx => by
    simpa using hg.2 x hx
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hw (Submodule.subset_span h1))
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hw (Submodule.subset_span h2))
  have ha' : ∀ x, a * w x = k x := fun x => by simpa using LinearMap.congr_fun ha x
  have hb' : ∀ x, b * w x = -g x := fun x => by simpa using LinearMap.congr_fun hb x
  obtain ⟨i, hi⟩ := hC.interior_nonempty
  have e1 := hg.lt_of_interior hi
  have e2 := hk1 i hi
  -- `k` is a negative multiple of `g`, which contradicts the signs at `v`
  have c1 : a * (w q - w i) > 0 := by rw [mul_sub, ha', ha']; linarith
  have c2 : b * (w q - w i) > 0 := by rw [mul_sub, hb', hb']; linarith
  have c3 : a * w v ≥ 0 := by rw [ha']; exact hkv
  have c4 : b * w v < 0 := by rw [hb']; linarith
  have c5 : a * w v * (b * (w q - w i)) = b * w v * (a * (w q - w i)) := by ring
  have c6 := mul_nonneg c3 c2.le
  have c7 := mul_neg_of_neg_of_pos c4 c1
  linarith

omit [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] in
/-- The kernel of a linear functional has codimension at most one. -/
theorem codim_ker_le_one (g : X →ₗ[ℝ] ℝ) : codim (LinearMap.ker g) ≤ 1 := by
  have h := (LinearMap.quotKerEquivRange g).lift_rank_eq
  have h2 : Module.rank ℝ (LinearMap.range g) ≤ 1 := by
    simpa using Submodule.rank_le (LinearMap.range g)
  have h3 := Cardinal.lift_le.2 h2
  rw [← h] at h3
  simpa [codim] using h3

/-- **The Klee-Tricot conjecture for order one.** In a completely metrizable real topological
vector space every tile of a countable tiling of order at most one contains a flat of codimension
at most one. -/
theorem atMostConjecture_one [IsCompletelyMetrizableSpace X] : AtMostConjecture X 1 := by
  intro 𝒯 hcount h𝒯 hord C hC
  have hsm : ∀ T ∈ 𝒯, Smooth T := fun T hT =>
    smooth_of_suppDim_le_one (h𝒯.isBody T hT) (by simpa using hord T hT)
  have hb := h𝒯.isBody C hC
  obtain ⟨i, hi⟩ := hb.interior_nonempty
  by_cases huniv : ∀ y, y ∈ C
  · refine ⟨⊤, ?_, 0, fun v _ => huniv _⟩
    simp [codim]
  push Not at huniv
  obtain ⟨y, hy⟩ := huniv
  obtain ⟨s, -, -, hqC, hqi, -⟩ := last_exit hb.isClosed (interior_subset hi) hy
  set q := i + s • (y - i)
  obtain ⟨g, hg⟩ := exists_supp hb hqi
  refine ⟨LinearMap.ker (g : X →ₗ[ℝ] ℝ), ?_, q, fun v hv => ?_⟩
  · simpa using codim_ker_le_one (g : X →ₗ[ℝ] ℝ)
  have hgv : g v = 0 := hv
  by_contra hcon
  obtain ⟨a, -, ha1, haC, -, hafter⟩ := last_exit hb.isClosed hqC hcon
  rw [add_sub_cancel_left] at haC hafter
  obtain ⟨N, hN, hflat⟩ := all_points_good hcount h𝒯 hsm (q + a • v)
  obtain ⟨t, h0, h1, ht⟩ := flat_extend hN (hflat C hC) haC (hg.move (by simp [hgv])) hgv
    (sub_pos.2 ha1)
  refine hafter (a + t) (by linarith) (by linarith) ?_
  convert ht using 1
  module

end KleeTricotFlats
