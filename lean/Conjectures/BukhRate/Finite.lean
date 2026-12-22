import Conjectures.BukhRate.Main

/-!
# Which sets of distances admit a finite colouring

A set of positive distances has a finite proper colouring exactly when it is bounded and bounded
away from zero.
-/

noncomputable section

open Filter Topology MeasureTheory BukhIndependentDistances

namespace BukhRate

variable {d : ℕ}

/-- Finite bounds are invariant under scaling. -/
theorem Bound.smul {D : Set ℝ} {c : ℝ} (h : Bound d D c) {t : ℝ} (ht : 0 < t) :
    Bound d ((fun r => t * r) '' D) c := by
  obtain ⟨n, q, hn, hq⟩ := h
  refine ⟨n, fun i => t • q i, hn, fun S hS => hq ((fun x => t • x) ⁻¹' S) fun x hx y hy hxy => ?_⟩
  refine hS _ hx _ hy ⟨_, hxy, ?_⟩
  rw [dist_smul₀, Real.norm_of_nonneg ht.le]

theorem bound_singleton (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) : Bound d {r} (3 / 4) := by
  have h : avoidDensity d {r} < 3 / 4 :=
    (avoidDensity_le_half hd (Set.mem_singleton r) hr).trans_lt (by norm_num)
  exact bound_of_lt hd (by simpa using hr) h

/-- One more distance, large or small compared with the previous ones, improves the bound. -/
theorem exists_insert_bound (hd : 2 ≤ d) {D : Set ℝ} (hD : ∀ r ∈ D, 0 < r)
    (h : ∀ a b : ℝ, 0 < a → ∃ r ∈ D, r < a ∨ b < r) {E : Set ℝ} (hE : E ⊆ D) {c ε : ℝ}
    (hb : Bound d E c) (hε : 0 < ε) :
    ∃ E' ⊆ D, Bound d E' (c * (3 / 4) + ε) := by
  have h1 : Bound d {1} (3 / 4) := bound_singleton hd one_pos
  have hE0 : ∀ r ∈ E, 0 < r := fun r hr => hD r (hE hr)
  obtain ⟨T, hT0, hT⟩ := decouple hd hE0 (by simp) hb h1 hε
  obtain ⟨U, hU0, hU⟩ := decouple hd (by simp) hE0 h1 hb hε
  obtain ⟨r, hr, hr'⟩ := h U⁻¹ T (inv_pos.mpr hU0)
  have hr0 := hD r hr
  rcases hr' with hr' | hr'
  · refine ⟨{r} ∪ E, Set.union_subset (Set.singleton_subset_iff.mpr hr) hE, ?_⟩
    have h2 := (hU r⁻¹ ((le_inv_comm₀ hU0 hr0).mpr hr'.le)).smul hr0
    rw [mul_comm c]
    refine h2.mono ?_ le_rfl
    rintro _ ⟨s, hs | ⟨s, hs, rfl⟩, rfl⟩
    · left
      rw [Set.mem_singleton_iff] at hs ⊢
      change r * s = r
      rw [hs, mul_one]
    · right
      change r * (r⁻¹ * s) ∈ E
      rwa [mul_inv_cancel_left₀ hr0.ne']
  · refine ⟨E ∪ {r}, Set.union_subset hE (Set.singleton_subset_iff.mpr hr), ?_⟩
    have h2 := hT r hr'.le
    rwa [Set.image_singleton, mul_one] at h2

/-- **Finitely colourable sets of distances.** In dimension at least two, an arbitrary set of
positive distances has a proper colouring with finitely many colours exactly when it lies in some
`[a, b]` with `0 < a`. -/
theorem exists_colorable_iff (hd : 2 ≤ d) {D : Set ℝ} (hD : ∀ r ∈ D, 0 < r) :
    (∃ q : ℕ, (distGraph d D).Colorable q) ↔ ∃ a b : ℝ, 0 < a ∧ D ⊆ Set.Icc a b := by
  constructor
  · rintro ⟨q, hq⟩
    by_contra hcon
    push Not at hcon
    have h (a b : ℝ) (ha : 0 < a) : ∃ r ∈ D, r < a ∨ b < r := by
      obtain ⟨r, hr, hr'⟩ := Set.not_subset.mp (hcon a b ha)
      refine ⟨r, hr, ?_⟩
      by_contra h2
      push Not at h2
      exact hr' h2
    have key (k : ℕ) : ∃ E ⊆ D, Bound d E ((7 / 8) ^ k) := by
      induction k with
      | zero => exact ⟨∅, Set.empty_subset _, by rw [pow_zero]; exact bound_one _⟩
      | succ k ih =>
        obtain ⟨E, hE, hb⟩ := ih
        obtain ⟨E', hE', hb'⟩ := exists_insert_bound hd hD h hE hb
          (by positivity : (0 : ℝ) < (7 / 8) ^ k / 8)
        exact ⟨E', hE', hb'.mono subset_rfl (le_of_eq (by ring))⟩
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (q + 1))
      (by norm_num : (7 / 8 : ℝ) < 1)
    obtain ⟨E, hE, hb⟩ := key k
    obtain ⟨P, hP⟩ := hb.exists_finset fun r hr => hD r (hE hr)
    have hle : distGraph d E ≤ distGraph d D := fun x y hxy => ⟨hxy.1, hE hxy.2⟩
    have h1 := hP q (SimpleGraph.Colorable.of_hom
      (SimpleGraph.Embedding.induce (G := distGraph d E) (P : Set (Eu d))).toHom (hq.mono_left hle))
    rw [lt_div_iff₀ (by positivity)] at hk
    have h2 : (0 : ℝ) < (7 / 8) ^ k := by positivity
    linarith
  · rintro ⟨a, b, ha, hab⟩
    have hc : IsCompact (Set.Icc a b) := isCompact_Icc
    have h0 : ∀ r ∈ Set.Icc a b, 0 < r := fun r hr => ha.trans_le hr.1
    obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp (maxChromatic_lt_top (d := d) hc h0 1).ne
    have h1 : (distGraph d (dilates (Set.Icc a b) fun _ : Fin 1 => 1)).chromaticNumber ≤ N := by
      rw [hN]
      exact le_iSup₂_of_le (fun _ => 1) (fun _ => one_pos) le_rfl
    have hle : distGraph d D ≤ distGraph d (dilates (Set.Icc a b) fun _ : Fin 1 => 1) :=
      fun x y hxy => ⟨hxy.1, mem_dilates.mpr ⟨0, _, hab hxy.2, one_mul _⟩⟩
    exact ⟨N, (SimpleGraph.chromaticNumber_le_iff_colorable.mp h1).mono_left hle⟩

end BukhRate
