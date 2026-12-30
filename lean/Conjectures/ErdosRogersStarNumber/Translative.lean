import Conjectures.ErdosRogersStarNumber.Survival
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# From multiplicity to contacts

If the doubled tiles of a tiling by translates of a symmetric convex body in dimension `d` cover
almost every point exactly `2 ^ d` times, then every tile meets at least `2 ^ (d + 1) - 1` tiles,
itself included.
-/

open Set Metric Topology MeasureTheory Filter Pointwise

namespace ErdosRogersStarNumber

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The translate of `K` by `x`. -/
def tileAt (K : Set E) (x : E) : Set E := (· + x) '' K

omit [NormedSpace ℝ E] in
theorem mem_tileAt {K : Set E} {x z : E} : z ∈ tileAt K x ↔ z - x ∈ K := by
  constructor
  · rintro ⟨u, hu, rfl⟩; simpa using hu
  · exact fun h => ⟨_, h, sub_add_cancel z x⟩

/-- The translates of the convex body `K` by the vectors in `X` cover the space, with pairwise
disjoint interiors. -/
structure IsTranslativeTiling (K X : Set E) : Prop where
  isCompact : IsCompact K
  convex : Convex ℝ K
  nonempty_interior : (interior K).Nonempty
  cover : ∀ z, ∃ x ∈ X, z ∈ tileAt K x
  disjoint : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (interior (tileAt K x)) (interior (tileAt K y))

/-- The translation vectors of the tiles that meet the tile at `x`. -/
def starVectors (K X : Set E) (x : E) : Set E := {y ∈ X | (tileAt K x ∩ tileAt K y).Nonempty}

/-- The dimension of the contact of two tiles. -/
noncomputable def contactDim (K : Set E) (x y : E) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (tileAt K x ∩ tileAt K y))

/-- The other tiles whose contact with the tile at `x` has codimension one. -/
def hyperneighbors (K X : Set E) (x : E) : Set E :=
  {y ∈ starVectors K X x | y ≠ x ∧ contactDim K x y + 1 = Module.finrank ℝ E}

/-- Almost every point belongs to exactly `m ^ d` of the bodies `m K + x`. -/
def HasMultiplicity [MeasureSpace E] (K X : Set E) (m : ℕ) : Prop :=
  ∀ᵐ z : E, {x ∈ X | z ∈ tileAt ((m : ℝ) • K) x}.encard = ((m ^ Module.finrank ℝ E : ℕ) : ℕ∞)

omit [NormedSpace ℝ E] in
theorem interior_tileAt (K : Set E) (x : E) : interior (tileAt K x) = tileAt (interior K) x :=
  ((Homeomorph.addRight x).image_interior K).symm

end Defs

namespace IsTranslativeTiling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K X : Set E}

theorem exists_separation (h : IsTranslativeTiling K X) :
    ∃ r > 0, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r ≤ dist x y := by
  obtain ⟨c, hc⟩ := h.nonempty_interior
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  refine ⟨r, hr, fun x hx y hy hxy => ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : c + x ∈ interior (tileAt K x) := by
    rw [interior_tileAt, mem_tileAt]; simpa using hc
  have h2 : c + x ∈ interior (tileAt K y) := by
    rw [interior_tileAt, mem_tileAt]
    refine hball ?_
    rw [mem_ball, dist_eq_norm]
    rw [dist_eq_norm] at hlt
    rwa [show c + x - y - c = x - y by abel]
  exact Set.disjoint_left.1 (h.disjoint x hx y hy hxy) h1 h2

theorem finite_near [FiniteDimensional ℝ E] (h : IsTranslativeTiling K X) (x : E) (R : ℝ) :
    (X ∩ closedBall x R).Finite := by
  obtain ⟨r, hr, hsep⟩ := h.exists_separation
  refine Set.Finite.of_finite_image (f := id) ?_ (injOn_id _)
  rw [image_id]
  by_contra hinf
  obtain ⟨a, -, ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf (isCompact_closedBall x R)
    inter_subset_right
  rw [accPt_iff_nhds] at ha
  obtain ⟨y, ⟨hy1, hy2⟩, hya⟩ := ha _ (ball_mem_nhds a (half_pos hr))
  obtain ⟨z, ⟨hz1, hz2⟩, hza⟩ := ha _ (ball_mem_nhds a (dist_pos.2 hya))
  have h1 : z ≠ y := fun h' => by
    rw [h', mem_ball] at hz1
    exact lt_irrefl _ hz1
  have h2 := hsep z hz2.1 y hy2.1 h1
  have h3 := dist_triangle_right z y a
  rw [mem_ball] at hy1 hz1
  linarith

end IsTranslativeTiling

section Symmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K X : Set E}

theorem convex_two (hK : Convex ℝ K) : Convex ℝ ((2 : ℝ) • K) := hK.smul 2

theorem mem_two {v : E} : v ∈ (2 : ℝ) • K ↔ (1 / 2 : ℝ) • v ∈ K := by
  rw [mem_smul_set_iff_inv_smul_mem₀ two_ne_zero, one_div]

theorem zero_mem_interior (h : IsTranslativeTiling K X) (hsym : ∀ x ∈ K, -x ∈ K) :
    (0 : E) ∈ interior K := by
  obtain ⟨c, hc⟩ := h.nonempty_interior
  have h1 : -c ∈ K := hsym c (interior_subset hc)
  have := h.convex.combo_interior_self_mem_interior hc h1 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rwa [smul_neg, add_neg_cancel] at this

theorem mem_interior_two {v : E} : v ∈ interior ((2 : ℝ) • K) ↔ (1 / 2 : ℝ) • v ∈ interior K := by
  rw [interior_smul₀ two_ne_zero, mem_smul_set_iff_inv_smul_mem₀ two_ne_zero, one_div]

/-- Two tiles meet exactly when their difference vector lies in the doubled body. -/
theorem meet_iff (hK : Convex ℝ K) (hsym : ∀ x ∈ K, -x ∈ K) {x y : E} :
    (tileAt K x ∩ tileAt K y).Nonempty ↔ y - x ∈ (2 : ℝ) • K := by
  rw [mem_two]
  constructor
  · rintro ⟨p, h1, h2⟩
    rw [mem_tileAt] at h1 h2
    have := hK h1 (hsym _ h2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert this using 1
    module
  · intro h
    refine ⟨x + (1 / 2 : ℝ) • (y - x), mem_tileAt.2 (by simpa using h), mem_tileAt.2 ?_⟩
    convert hsym _ h using 1
    module

theorem not_interior (h : IsTranslativeTiling K X) (hsym : ∀ x ∈ K, -x ∈ K) {x y : E} (hx : x ∈ X)
    (hy : y ∈ X) (hxy : x ≠ y) : y - x ∉ interior ((2 : ℝ) • K) := by
  rw [mem_interior_two]
  intro h1
  have hsym' : ∀ u ∈ interior K, -u ∈ interior K := by
    intro u hu
    rw [mem_interior_iff_mem_nhds] at hu ⊢
    have := (continuous_neg.tendsto (-u)) (by rwa [neg_neg])
    filter_upwards [this] with w hw
    simpa using hsym _ hw
  have h2 : x + (1 / 2 : ℝ) • (y - x) ∈ interior (tileAt K x) := by
    rw [interior_tileAt, mem_tileAt]; simpa using h1
  have h3 : x + (1 / 2 : ℝ) • (y - x) ∈ interior (tileAt K y) := by
    rw [interior_tileAt, mem_tileAt]
    convert hsym' _ h1 using 1
    module
  exact Set.disjoint_left.1 (h.disjoint x hx y hy hxy) h2 h3

/-- A point of a contact, relative to its center. -/
theorem mem_contact (hsym : ∀ x ∈ K, -x ∈ K) {x y m : E} :
    x + (1 / 2 : ℝ) • (y - x) + m ∈ tileAt K x ∩ tileAt K y ↔
      y - x + (2 : ℝ) • m ∈ (2 : ℝ) • K ∧ y - x - (2 : ℝ) • m ∈ (2 : ℝ) • K := by
  rw [mem_inter_iff, mem_tileAt, mem_tileAt, mem_two, mem_two]
  have h1 : x + (1 / 2 : ℝ) • (y - x) + m - x = (1 / 2 : ℝ) • (y - x + (2 : ℝ) • m) := by module
  have h2 : x + (1 / 2 : ℝ) • (y - x) + m - y = -((1 / 2 : ℝ) • (y - x - (2 : ℝ) • m)) := by module
  rw [h1, h2]
  exact and_congr_right fun _ => ⟨fun h => by simpa using hsym _ h, hsym _⟩

variable [FiniteDimensional ℝ E]

theorem finrank_ker {f : StrongDual ℝ E} (hf : f ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] ℝ)) + 1 = Module.finrank ℝ E := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f : E →ₗ[ℝ] ℝ)
  have h2 : LinearMap.range (f : E →ₗ[ℝ] ℝ) = ⊤ := by
    refine LinearMap.range_eq_top.2 (LinearMap.surjective ?_)
    exact fun h => hf (by ext x; exact LinearMap.congr_fun h x)
  rw [h2, finrank_top, Module.finrank_self] at h1
  omega

/-- The doubled body is flat at the difference of two tiles exactly when the contact of the tiles
has codimension one. -/
theorem flat_iff (h : IsTranslativeTiling K X) (hsym : ∀ x ∈ K, -x ∈ K) {x y : E} (hx : x ∈ X)
    (hy : y ∈ X) (hxy : x ≠ y) (hmeet : y - x ∈ (2 : ℝ) • K) :
    Survival.Flat ((2 : ℝ) • K) (y - x) ↔ contactDim K x y + 1 = Module.finrank ℝ E := by
  set c := x + (1 / 2 : ℝ) • (y - x) with hc
  set M := tileAt K x ∩ tileAt K y with hM
  have hcM : c ∈ M := by
    have := (mem_contact (x := x) (y := y) (m := 0) hsym).2 (by simpa using hmeet)
    rwa [add_zero] at this
  have hconv : Convex ℝ M := by
    have : ∀ z, Convex ℝ (tileAt K z) := fun z => by
      have := h.convex.vadd z
      convert this using 1
      ext p; rw [mem_tileAt, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
    exact (this x).inter (this y)
  have hv := not_interior h hsym hx hy hxy
  have h0 : (0 : E) ∈ interior ((2 : ℝ) • K) := mem_interior_two.2 (by
    rw [smul_zero]; exact zero_mem_interior h hsym)
  constructor
  · rintro ⟨f, hf, ρ, hρ, hball⟩
    have h1 : LinearMap.ker (f : E →ₗ[ℝ] ℝ) ≤ vectorSpan ℝ M := by
      intro w hw
      have hw0 : f w = 0 := hw
      set t : ℝ := ρ / (2 * (‖w‖ + 1)) with ht
      have ht0 : 0 < t := by positivity
      have hsmall : ‖t • w‖ < ρ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ht, div_mul_eq_mul_div,
          div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg w]
      have h2 : c + (t / 2) • w ∈ M := by
        refine (mem_contact hsym).2 ⟨?_, ?_⟩
        · have := hball (t • w) hsmall (by simp [hw0])
          convert this using 2; module
        · have := hball (-(t • w)) (by rwa [norm_neg]) (by simp [hw0])
          rw [← sub_eq_add_neg] at this
          convert this using 2; module
      have h3 := vsub_mem_vectorSpan ℝ h2 hcM
      rw [vsub_eq_sub, add_sub_cancel_left] at h3
      have h4 := Submodule.smul_mem _ (t / 2)⁻¹ h3
      rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h4
    have h2 := Submodule.finrank_mono h1
    have h3 := finrank_ker hf
    have h4 : vectorSpan ℝ M ≠ ⊤ := by
      intro htop
      have h5 : (interior M).Nonempty := by
        rw [hconv.interior_nonempty_iff_affineSpan_eq_top]
        exact (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E
          ⟨c, hcM⟩).2 htop
      obtain ⟨p, hp⟩ := h5
      rw [hM, interior_inter] at hp
      exact Set.disjoint_left.1 (h.disjoint x hx y hy hxy) hp.1 hp.2
    have h5 := Submodule.finrank_lt h4
    change Module.finrank ℝ (vectorSpan ℝ M) + 1 = _
    omega
  · intro hdim
    change Module.finrank ℝ (vectorSpan ℝ M) + 1 = _ at hdim
    obtain ⟨f, hf0, hf⟩ := Survival.exists_support (convex_two h.convex) h0 hv
    have hfne := Survival.ne_zero_of_pos hf0
    have h1 : ∀ p ∈ M, f (p - c) = 0 := by
      intro p hp
      have h2 := (mem_contact (x := x) (y := y) (m := p - c) hsym).1 (by
        rw [← hc, add_sub_cancel]; exact hp)
      have h3 := hf _ h2.1
      have h4 := hf _ h2.2
      rw [map_add, map_smul, smul_eq_mul] at h3
      rw [map_sub (f := f) (y - x), map_smul, smul_eq_mul] at h4
      linarith
    have h2 : vectorSpan ℝ M ≤ LinearMap.ker (f : E →ₗ[ℝ] ℝ) := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ hcM, Submodule.span_le]
      rintro _ ⟨p, hp, rfl⟩
      exact h1 p hp
    have h3 : vectorSpan ℝ M = LinearMap.ker (f : E →ₗ[ℝ] ℝ) :=
      Submodule.eq_of_le_of_finrank_eq h2 (by have := finrank_ker hfne; omega)
    obtain ⟨q, hq⟩ := (Set.Nonempty.intrinsicInterior hconv ⟨c, hcM⟩)
    obtain ⟨q', hq', rfl⟩ := mem_intrinsicInterior.1 hq
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq'
    obtain ⟨ρ, hρ, hball⟩ := hq'
    have hqM : (q' : E) ∈ M := intrinsicInterior_subset hq
    refine ⟨f, hfne, ρ, hρ, fun w hw hfw => ?_⟩
    have h4 : (q' : E) + w ∈ M := by
      have h5 : w ∈ (affineSpan ℝ M).direction := by
        rw [direction_affineSpan, h3]; exact hfw
      have h6 : (q' : E) + w ∈ affineSpan ℝ M := by
        have := AffineSubspace.vadd_mem_of_mem_direction h5 q'.2
        rwa [vadd_eq_add, add_comm] at this
      exact hball (a := ⟨_, h6⟩) (by
        rw [mem_ball, Subtype.dist_eq, dist_eq_norm, add_sub_cancel_left]; exact hw)
    have h5 : (2 : ℝ) • c - q' ∈ M := by
      have h6 := (mem_contact (x := x) (y := y) (m := (q' : E) - c) hsym).1 (by
        rw [← hc, add_sub_cancel]; exact hqM)
      have h7 := (mem_contact (x := x) (y := y) (m := c - q') hsym).2 ⟨by
        convert h6.2 using 1; module, by convert h6.1 using 1; module⟩
      rw [← hc] at h7
      convert h7 using 1; module
    have h6 := hconv h4 h5 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have h7 := (mem_contact (x := x) (y := y) (m := (1 / 2 : ℝ) • w) hsym).1 (by
      rw [← hc]; convert h6 using 1; module)
    convert h7.1 using 2
    module

variable [MeasurableSpace E] [BorelSpace E]

/-- The survival volumes of the contacting centers add up to the multiplicity of the doubled
body. -/
theorem sum_shifts (h : IsTranslativeTiling K X) (hsym : ∀ x ∈ K, -x ∈ K)
    (h2 : HasMultiplicity K X 2) (x : E) :
    ∃ Y : Finset E, (Y : Set E) = starVectors K X x ∧ ∃ ρ₁ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₁ →
      ∑ y ∈ Y, volume.real (Survival.shifts ((2 : ℝ) • K) (y - x) ρ) =
        2 ^ Module.finrank ℝ E * volume.real (ball (0 : E) ρ) := by
  classical
  set D := (2 : ℝ) • K with hD
  have hDc : IsCompact D := h.isCompact.smul 2
  have hstar : starVectors K X x = {y ∈ X | y - x ∈ D} := by
    ext y; exact and_congr_right fun _ => meet_iff h.convex hsym
  obtain ⟨R, hR⟩ := hDc.isBounded.subset_closedBall 0
  set N := X ∩ closedBall x (R + 1) with hN
  have hNf : N.Finite := h.finite_near x _
  have hsub : starVectors K X x ⊆ N := by
    rw [hstar]
    rintro y ⟨hy, hyD⟩
    refine ⟨hy, ?_⟩
    have := hR hyD
    rw [mem_closedBall, dist_zero_right] at this
    rw [mem_closedBall, dist_eq_norm]; linarith
  refine ⟨(hNf.subset hsub).toFinset, by simp, ?_⟩
  set Y := (hNf.subset hsub).toFinset with hY
  have hYmem : ∀ y, y ∈ Y ↔ y ∈ X ∧ y - x ∈ D := fun y => by
    rw [hY, Finite.mem_toFinset, hstar]; rfl
  -- small shifts add no centers
  have h3 : ∀ᶠ s in 𝓝 (0 : E), ‖s‖ < 1 ∧ ∀ y ∈ N, y - x - s ∈ D → y - x ∈ D := by
    refine (continuous_norm.tendsto' (0 : E) 0 norm_zero |>.eventually
      (gt_mem_nhds one_pos)).and ((hNf.eventually_all).2 fun y _ => ?_)
    by_cases hy : y - x ∈ D
    · exact Eventually.of_forall fun _ _ => hy
    · have hc : Tendsto (fun s : E => y - x - s) (𝓝 0) (𝓝 (y - x)) := by
        have : Continuous fun s : E => y - x - s := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [hc.eventually (hDc.isClosed.isOpen_compl.mem_nhds hy)] with s hs hs'
      exact absurd hs' hs
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 h3
  refine ⟨ρ₁, hρ₁, fun ρ hρ hρ1 => ?_⟩
  have h4 : ∀ᵐ s : E, s ∈ ball (0 : E) ρ →
      ∑ y ∈ Y, (Survival.shifts D (y - x) ρ).indicator (fun _ => (1 : ℝ)) s =
        2 ^ Module.finrank ℝ E := by
    have h5 : ∀ᵐ s : E, {y ∈ X | x + s ∈ tileAt (((2 : ℕ) : ℝ) • K) y}.encard =
        ((2 ^ Module.finrank ℝ E : ℕ) : ℕ∞) :=
      (measurePreserving_add_left volume x).quasiMeasurePreserving.ae h2
    filter_upwards [h5] with s hs hsb
    obtain ⟨h6, h7⟩ := hball s (ball_subset_ball hρ1 hsb)
    have hDsym : ∀ u, u ∈ D ↔ -u ∈ D := fun u => by
      rw [hD, mem_two, mem_two, smul_neg]
      exact ⟨hsym _, fun hu => by simpa using hsym _ hu⟩
    have h8 : {y ∈ X | x + s ∈ tileAt (((2 : ℕ) : ℝ) • K) y} =
        ((Y.filter fun y => y - x - s ∈ D : Finset E) : Set E) := by
      ext y
      have h9 : x + s ∈ tileAt (((2 : ℕ) : ℝ) • K) y ↔ y - x - s ∈ D := by
        rw [mem_tileAt]
        push_cast
        rw [show y - x - s = -(x + s - y) by abel, ← hDsym]
      rw [Finset.coe_filter]
      simp only [Set.mem_ofPred_eq, h9, hYmem]
      refine ⟨fun hy => ⟨⟨hy.1, h7 y ⟨hy.1, ?_⟩ hy.2⟩, hy.2⟩, fun hy => ⟨hy.1.1, hy.2⟩⟩
      have h10 := hR hy.2
      rw [mem_closedBall, dist_zero_right] at h10
      rw [mem_closedBall, dist_eq_norm]
      have := norm_add_le (y - x - s) s
      rw [sub_add_cancel] at this
      linarith
    rw [h8, encard_coe_eq_coe_finsetCard, Nat.cast_inj] at hs
    have h9 : ∀ y ∈ Y, (Survival.shifts D (y - x) ρ).indicator (fun _ => (1 : ℝ)) s =
        if y - x - s ∈ D then 1 else 0 := by
      intro y _
      by_cases hy : y - x - s ∈ D
      · rw [indicator_of_mem (show s ∈ Survival.shifts D (y - x) ρ from ⟨hsb, hy⟩), ite_eq_left hy]
      · rw [indicator_of_notMem (show s ∉ Survival.shifts D (y - x) ρ from fun h => hy h.2),
          ite_eq_right hy]
    rw [Finset.sum_congr rfl h9, Finset.sum_boole, hs]
    push_cast; rfl
  have hfin : volume (ball (0 : E) ρ) ≠ ⊤ := measure_ball_lt_top.ne
  have hmeas : ∀ y, MeasurableSet (Survival.shifts D (y - x) ρ) := fun y =>
    Survival.measurableSet_shifts hDc.isClosed
  have hvol : ∀ y, volume (Survival.shifts D (y - x) ρ) ≠ ⊤ := fun y =>
    measure_ne_top_of_subset (sep_subset _ _) hfin
  have h5 : ∫ s in ball (0 : E) ρ,
      ∑ y ∈ Y, (Survival.shifts D (y - x) ρ).indicator (fun _ => (1 : ℝ)) s =
        ∫ s in ball (0 : E) ρ, (2 : ℝ) ^ Module.finrank ℝ E :=
    setIntegral_congr_ae measurableSet_ball h4
  rw [setIntegral_const, smul_eq_mul, mul_comm, integral_finsetSum _ fun y _ =>
    ((integrable_indicator_iff (hmeas y)).2 (integrableOn_const (hvol y))).integrableOn] at h5
  rw [← h5]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsb : Survival.shifts D (y - x) ρ ⊆ ball 0 ρ := sep_subset _ _
  rw [setIntegral_indicator (hmeas y), setIntegral_const, smul_eq_mul, mul_one,
    inter_eq_self_of_subset_right hsb]

/-- **Multiplicity gives contacts.** Suppose the doubled bodies have multiplicity `2 ^ d`. The
number of other tiles meeting a given tile is at least `2 (2 ^ d - 1)`, and at most as many of them
meet it in codimension one. Either bound is attained exactly when all contacts have codimension
one. -/
theorem contacts_of_multiplicity (h : IsTranslativeTiling K X) (hsym : ∀ x ∈ K, -x ∈ K)
    (h2 : HasMultiplicity K X 2) {x : E} (hx : x ∈ X) :
    ∃ s H : ℕ, (starVectors K X x).encard = s ∧ (hyperneighbors K X x).encard = H ∧
      H ≤ 2 * (2 ^ Module.finrank ℝ E - 1) ∧ 2 ^ (Module.finrank ℝ E + 1) - 1 ≤ s ∧
      (s = 2 ^ (Module.finrank ℝ E + 1) - 1 ↔
        ∀ y ∈ starVectors K X x, y ≠ x → contactDim K x y + 1 = Module.finrank ℝ E) ∧
      (H = 2 * (2 ^ Module.finrank ℝ E - 1) ↔
        ∀ y ∈ starVectors K X x, y ≠ x → contactDim K x y + 1 = Module.finrank ℝ E) := by
  classical
  set d := Module.finrank ℝ E
  set D := (2 : ℝ) • K with hD
  obtain ⟨Y, hY, ρ₁, hρ₁, hsum⟩ := sum_shifts h hsym h2 x
  have hDc : Convex ℝ D := convex_two h.convex
  have hD0 : (0 : E) ∈ interior D := mem_interior_two.2 (by
    rw [smul_zero]; exact zero_mem_interior h hsym)
  have hmem : ∀ y, y ∈ Y ↔ y ∈ X ∧ y - x ∈ D := fun y => by
    rw [← Finset.mem_coe, hY]; exact and_congr_right fun _ => meet_iff h.convex hsym
  have hxY : x ∈ Y := (hmem x).2 ⟨hx, by rw [sub_self]; exact interior_subset hD0⟩
  -- a common radius for the flat contacts
  have hrad : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ y ∈ Y.erase x, Survival.Flat D (y - x) →
      volume.real (Survival.shifts D (y - x) ρ) = volume.real (ball (0 : E) ρ) / 2 := by
    refine (Finset.eventually_all _).2 fun y hy => ?_
    rw [Finset.mem_erase, hmem] at hy
    by_cases hfl : Survival.Flat D (y - x)
    · obtain ⟨ρ₀, h3, h4⟩ := Survival.exists_eq_of_flat hDc hD0
        (not_interior h hsym hx hy.2.1 (Ne.symm hy.1)) hfl
      filter_upwards [Ioo_mem_nhdsGT h3] with ρ hρ _ using h4 ρ hρ.2.le
    · exact Eventually.of_forall fun _ h' => absurd h' hfl
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 isOpen_interior 0 hD0
  obtain ⟨ρ, ⟨hflat, hρr⟩, hρ0, hρ1⟩ :=
    ((hrad.and (Ioo_mem_nhdsGT hr)).and (Ioo_mem_nhdsGT hρ₁)).exists
  have hsum' := hsum ρ hρ0 hρ1.le
  set V := volume.real (ball (0 : E) ρ)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ hρ0).ne' measure_ball_lt_top.ne
  set p : E → ℝ := fun y => volume.real (Survival.shifts D (y - x) ρ)
  have hpx : p x = V := by
    have : Survival.shifts D (x - x) ρ = ball 0 ρ := by
      refine Subset.antisymm (sep_subset _ _) fun s hs => ⟨hs, ?_⟩
      rw [sub_self, zero_sub]
      refine interior_subset (hrD (ball_subset_ball hρr.2.le ?_))
      simpa using hs
    change volume.real (Survival.shifts D (x - x) ρ) = V
    rw [this]
  set A := (Y.erase x).filter fun y => contactDim K x y + 1 = d with hA
  set L := (Y.erase x).filter fun y => ¬ contactDim K x y + 1 = d with hL
  have hbase : ∀ y ∈ Y.erase x, y ≠ x ∧ y ∈ X ∧ y - x ∈ D := fun y hy => by
    rwa [Finset.mem_erase, hmem] at hy
  have hpA : ∀ y ∈ A, p y = V / 2 := by
    intro y hy
    rw [hA, Finset.mem_filter] at hy
    obtain ⟨h3, h4, h5⟩ := hbase y hy.1
    exact hflat y hy.1 ((flat_iff h hsym hx h4 (Ne.symm h3) h5).2 hy.2)
  have hpL : ∀ y ∈ L, 0 < p y ∧ p y < V / 2 := by
    intro y hy
    rw [hL, Finset.mem_filter] at hy
    obtain ⟨h3, h4, h5⟩ := hbase y hy.1
    have h6 := not_interior h hsym hx h4 (Ne.symm h3)
    refine ⟨Survival.shifts_pos hDc hD0 h5 hρ0,
      lt_of_le_of_ne (Survival.shifts_le hDc hD0 h6) fun h7 => hy.2 ?_⟩
    exact (flat_iff h hsym hx h4 (Ne.symm h3) h5).1
      (Survival.flat_of_eq (h.isCompact.smul (2 : ℝ)).isClosed hDc hD0 h6 hρ0 h7)
  have hcard : A.card + L.card = (Y.erase x).card := Finset.card_filter_add_card_filter_not _
  have hYcard : (Y.erase x).card + 1 = Y.card := Finset.card_erase_add_one hxY
  have htot : (A.card : ℝ) * (V / 2) + ∑ y ∈ L, p y = (2 ^ d - 1) * V := by
    have h3 : ∑ y ∈ A, p y = A.card * (V / 2) := by
      rw [Finset.sum_congr rfl hpA, Finset.sum_const, nsmul_eq_mul]
    rw [← h3, hA, hL, Finset.sum_filter_add_sum_filter_not]
    have h4 := Finset.add_sum_erase Y p hxY
    change ∑ y ∈ Y, p y = _ at hsum'
    rw [hpx, hsum'] at h4
    linarith
  have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hall : (∀ y ∈ starVectors K X x, y ≠ x → contactDim K x y + 1 = d) ↔ L = ∅ := by
    rw [hL, Finset.filter_eq_empty_iff]
    refine ⟨fun h3 y hy => ?_, fun h3 y hy hyx => ?_⟩
    · rw [Finset.mem_erase] at hy
      exact not_not.2 (h3 y (hY ▸ hy.2) hy.1)
    · exact not_not.1 (h3 (Finset.mem_erase.2 ⟨hyx, by rw [← Finset.mem_coe, hY]; exact hy⟩))
  have hHA : hyperneighbors K X x = (A : Set E) := by
    ext y
    rw [hA, Finset.coe_filter]
    simp only [hyperneighbors, Set.mem_ofPred_eq, Finset.mem_erase, ← hY, Finset.mem_coe]
    tauto
  refine ⟨Y.card, A.card, by rw [← hY, encard_coe_eq_coe_finsetCard],
    by rw [hHA, encard_coe_eq_coe_finsetCard], ?_⟩
  rw [hall]
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
  have hcast : ((2 * (2 ^ d - 1) : ℕ) : ℝ) = 2 * (2 ^ d - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub h2d]; push_cast; ring
  rcases L.eq_empty_or_nonempty with h3 | h3
  · rw [h3, Finset.sum_empty, add_zero] at htot
    have h4 : (A.card : ℝ) = (2 * (2 ^ d - 1) : ℕ) := by
      rw [hcast]
      have : (A.card : ℝ) * V = 2 * (2 ^ d - 1) * V := by linarith
      exact mul_right_cancel₀ hV.ne' this
    have h5 : A.card = 2 * (2 ^ d - 1) := by exact_mod_cast h4
    have h6 : L.card = 0 := by rw [h3, Finset.card_empty]
    simp only [h3, iff_true]
    omega
  · have h4 : 0 < ∑ y ∈ L, p y := Finset.sum_pos (fun y hy => (hpL y hy).1) h3
    have h5 : ∑ y ∈ L, p y < L.card * (V / 2) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_lt_sum_of_nonempty h3 fun y hy => (hpL y hy).2
    have h6 : (A.card : ℝ) < (2 * (2 ^ d - 1) : ℕ) := by
      rw [hcast]
      have : (A.card : ℝ) * V < 2 * (2 ^ d - 1) * V := by linarith
      exact lt_of_mul_lt_mul_right this hV.le
    have h7 : ((2 * (2 ^ d - 1) : ℕ) : ℝ) < (A.card + L.card : ℕ) := by
      rw [hcast]
      push_cast
      have : 2 * (2 ^ d - 1) * V < ((A.card : ℝ) + L.card) * V := by linarith
      exact lt_of_mul_lt_mul_right this hV.le
    have h8 : A.card < 2 * (2 ^ d - 1) := by exact_mod_cast h6
    have h9 : 2 * (2 ^ d - 1) < A.card + L.card := by exact_mod_cast h7
    have h10 : L ≠ ∅ := h3.ne_empty
    simp only [h10, iff_false]
    omega

end Symmetric

end ErdosRogersStarNumber
