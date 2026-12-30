import Conjectures.ErdosRogersStarNumber.Neighbor

/-!
# Aligning unequal opposite edges

Let `R` be a three-dimensional exposed face of a Voronoi tile with zero multiplicity for a single
difference `ν` of the tiling, and let `L` be a facet of `R` paired by `b`. Two parallel opposite
edges of `L` of different lengths, with nonzero multiplicity for the difference `T` of `ν` by `b`,
have a pair of corresponding ends that differ by a period of `T`.
-/

open Set Metric Topology MeasureTheory Filter Pointwise

namespace ErdosRogersStarNumber

/-- The vectors that can be tight at the corner of a planar lattice with basis vectors of positive
inner product, in coordinates. -/
theorem corner_coords {A C g j k : ℝ} (hA : 0 < A) (hC : 0 < C) (hg : 0 < g)
    (hAC : 0 < A + C - 2 * g) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (h0 : j * (j - 1) * A + k * (k - 1) * C + 2 * j * k * g = 0)
    (h1 : ∀ m n : ℤ, 0 ≤ (j - m) * (j - m - 1) * A + (k - n) * (k - n - 1) * C +
      2 * (j - m) * (k - n) * g)
    (h2 : ∀ m n : ℤ, 0 ≤ (m - j) * (m - j - 1) * A + (n - k) * (n - k - 1) * C +
      2 * (m - j) * (n - k) * g) :
    (j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 0) ∨ (j = 0 ∧ k = 1) := by
  have key : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β ≤ 1 →
      0 ≤ α * (α - 1) * A + β * (β - 1) * C + 2 * α * β * g → α * β = 0 ∧
        α * (1 - α - β) = 0 ∧ β * (1 - α - β) = 0 := by
    intro α β hα hβ hαβ h
    have e : α * (α - 1) * A + β * (β - 1) * C + 2 * α * β * g =
        -(α * β * (A + C - 2 * g) + α * (1 - α - β) * A + β * (1 - α - β) * C) := by ring
    rw [e] at h
    have h3 : 0 ≤ α * β := mul_nonneg hα hβ
    have h4 : 0 ≤ α * (1 - α - β) := mul_nonneg hα (by linarith)
    have h5 : 0 ≤ β * (1 - α - β) := mul_nonneg hβ (by linarith)
    have h6 := mul_nonneg h3 hAC.le
    have h7 := mul_nonneg h4 hA.le
    have h8 := mul_nonneg h5 hC.le
    refine ⟨?_, ?_, ?_⟩
    · exact (mul_eq_zero.1 (by linarith : α * β * (A + C - 2 * g) = 0)).resolve_right hAC.ne'
    · exact (mul_eq_zero.1 (by linarith : α * (1 - α - β) * A = 0)).resolve_right hA.ne'
    · exact (mul_eq_zero.1 (by linarith : β * (1 - α - β) * C = 0)).resolve_right hC.ne'
  have hα0 := Int.fract_nonneg j
  have hα1 := Int.fract_lt_one j
  have hβ0 := Int.fract_nonneg k
  have hβ1 := Int.fract_lt_one k
  have h3 := h1 ⌊j⌋ ⌊k⌋
  have h4 := h2 (⌊j⌋ + 1) (⌊k⌋ + 1)
  have ej : j - ⌊j⌋ = Int.fract j := rfl
  have ek : k - ⌊k⌋ = Int.fract k := rfl
  push_cast at h4
  rw [ej, ek] at h3
  rw [show (⌊j⌋ : ℝ) + 1 - j = 1 - Int.fract j by rw [← ej]; ring,
    show (⌊k⌋ : ℝ) + 1 - k = 1 - Int.fract k by rw [← ek]; ring] at h4
  have hzero : Int.fract j = 0 ∧ Int.fract k = 0 := by
    rcases le_total (Int.fract j + Int.fract k) 1 with h | h
    · obtain ⟨h5, h6, h7⟩ := key _ _ hα0 hβ0 h h3
      rcases mul_eq_zero.1 h5 with h8 | h8
      · rw [h8, sub_zero] at h7
        exact ⟨h8, (mul_eq_zero.1 h7).resolve_right (by linarith)⟩
      · rw [h8, sub_zero] at h6
        exact ⟨(mul_eq_zero.1 h6).resolve_right (by linarith), h8⟩
    · obtain ⟨h5, -, -⟩ := key (1 - Int.fract j) (1 - Int.fract k) (by linarith) (by linarith)
        (by linarith) h4
      rcases mul_eq_zero.1 h5 with h8 | h8 <;> linarith
  obtain ⟨m, hm⟩ : ∃ m : ℤ, j = m := ⟨⌊j⌋, by linarith [hzero.1]⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, k = n := ⟨⌊k⌋, by linarith [hzero.2]⟩
  have hint : ∀ m : ℤ, 0 ≤ (m : ℝ) * (m - 1) := by
    intro m
    have : 0 ≤ m * (m - 1) := by
      rcases le_or_gt m 0 with h | h <;> nlinarith
    exact_mod_cast this
  have h5 := mul_nonneg (hint m) hA.le
  have h6 := mul_nonneg (hint n) hC.le
  rw [← hm] at h5
  rw [← hn] at h6
  have h7 := mul_nonneg (mul_nonneg hj hk) hg.le
  have h8 := (mul_eq_zero.1 (by linarith : j * (j - 1) * A = 0)).resolve_right hA.ne'
  have h9 := (mul_eq_zero.1 (by linarith : k * (k - 1) * C = 0)).resolve_right hC.ne'
  have h10 := (mul_eq_zero.1 (by linarith : j * k * g = 0)).resolve_right hg.ne'
  rcases mul_eq_zero.1 h8 with h | h
  · rcases mul_eq_zero.1 h9 with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr (Or.inr ⟨h, by linarith⟩)
  · rcases mul_eq_zero.1 h10 with h' | h'
    · linarith
    · exact Or.inr (Or.inl ⟨by linarith, h'⟩)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem face_shift {G H : Set E} {t : E} (h : ∀ u, u ∈ H ↔ u + t ∈ G) (n u : E) :
    u ∈ face H n ↔ u + t ∈ face G n := by
  simp only [face, Set.mem_ofPred_eq, h u]
  refine and_congr_right fun _ => ⟨fun h1 q hq => ?_, fun h1 q hq => ?_⟩
  · have := h1 (q - t) ((h _).2 (by rwa [sub_add_cancel]))
    rw [inner_sub_right] at this
    rw [inner_add_right]; linarith
  · have := h1 _ ((h q).1 hq)
    rw [inner_add_right, inner_add_right] at this
    linarith

/-- Moving by a tight vector in the direction space preserves an exposed face. -/
theorem Tight.sub_mem_face {Λ : Submodule ℤ E} {φ ρ t z : E} {V : Submodule ℝ E}
    (hρ : InnerPt V (face (voronoiCell Λ) φ) ρ) (ht : t ∈ V)
    (hz : z ∈ face (voronoiCell Λ) φ) (h : Tight Λ z t) : z - t ∈ face (voronoiCell Λ) φ := by
  refine mem_face_of_eq hz (h.sub_mem hz.1) ?_
  rw [inner_sub_right, hρ.inner_eq_zero (fun g hg => hρ.mem.2 g hg.1) ht, sub_zero]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Λ : Submodule ℤ E}
  [DiscreteTopology Λ] {X : Set E}

/-- From a suitable end `x` of the shorter edge, a period of `T` leads to the corresponding end of
the longer edge. -/
theorem align_end (hK : TileBody (voronoiCell Λ)) (hX : IsTranslativeTiling (voronoiCell Λ) X)
    {φ a ρ b e f r x y₀ χ : E} {κ : ℝ} {V : Submodule ℝ E}
    (hV : InFlat (face (voronoiCell Λ) φ) V) (hdim : Module.finrank ℝ V = 3)
    (hρ : InnerPt V (face (voronoiCell Λ) φ) ρ) (F : Frame V b e f)
    (hL : ∀ z ∈ face (voronoiCell Λ) φ,
      (z ∈ face (face (voronoiCell Λ) φ) b ↔ Tight Λ z b))
    (hx : face (face (face (face (voronoiCell Λ) φ) b) f) χ = {x}) (hκ : κ ≠ 0)
    (hx' : x + κ • e ∈ face (face (face (voronoiCell Λ) φ) b) f)
    (hy₀ : y₀ ∈ face (face (face (voronoiCell Λ) φ) b) (-f))
    (h0 : ZeroAlong V (mult (face (voronoiCell Λ) φ) (diff a (ind X))))
    (hbp : ¬ Period (diff a (ind X)) b) (hre : inner ℝ r e = 0)
    (htight : ∀ v ∈ V, v ≠ 0 → Tight Λ x v → v = b ∨ v = r) :
    ∃ y ∈ face (face (face (voronoiCell Λ) φ) b) (-f),
      (∀ θ : ℝ, y + θ • e ∈ face (face (face (voronoiCell Λ) φ) b) (-f) → 0 ≤ κ * θ) ∧
      Period (diff b (diff a (ind X))) (x - y) := by
  set R := face (voronoiCell Λ) φ with hR
  set L := face R b with hLdef
  have hRp : IsPolytope R := hK.isPolytope.face φ
  have hxA : x ∈ face L f := (hx ▸ mem_singleton x : x ∈ face (face L f) χ).1
  have hxL := hxA.1
  have hxb := (hL x hxL.1).1 hxL
  have hx'L := hx'.1
  have hx'b := (hL _ hx'L.1).1 hx'L
  have hx'x : x + κ • e ≠ x := fun h => by
    rw [add_eq_left] at h
    exact (smul_ne_zero hκ F.e0) h
  have hν : ∃ u, diff a (ind X) u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hbp fun u => by rw [hcon, hcon]
  have hdir : ∀ γ y : E, inner ℝ γ (x + κ • e) < inner ℝ γ x → ∀ θ : ℝ,
      inner ℝ γ (y + θ • e) ≤ inner ℝ γ y → 0 ≤ κ * θ := by
    intro γ y h1 θ h2
    rw [inner_add_right, real_inner_smul_right] at h1 h2
    by_contra h3
    push Not at h3
    have h4 : κ * inner ℝ γ e < 0 := by linarith
    have h5 : θ * inner ℝ γ e ≤ 0 := by linarith
    have h6 := mul_nonneg_of_nonpos_of_nonpos h4.le h5
    have h8 : inner ℝ γ e ≠ 0 := fun h => by rw [h, mul_zero] at h4; exact lt_irrefl _ h4
    have h7 : (κ * θ) * (inner ℝ γ e) ^ 2 < 0 := mul_neg_of_neg_of_pos h3 (by positivity)
    nlinarith
  -- the point `y` in the plane of `L`
  obtain ⟨y, hyR, hyx, hxye, hyb, hyθ, ⟨v, hv, hve, hv0, hvb, hyv⟩, hper⟩ :
      ∃ y ∈ R, y ≠ x ∧ inner ℝ e (x - y) = 0 ∧ Tight Λ y b ∧
        (∀ θ : ℝ, y + θ • e ∈ L → 0 ≤ κ * θ) ∧
        (∃ v ∈ V, inner ℝ v e = 0 ∧ v ≠ 0 ∧ v ≠ b ∧ Tight Λ y v) ∧
        Period (diff b (diff a (ind X))) (x - y) := by
    by_cases hrp : Period (diff a (ind X)) r
    · -- use the translate of the end by `-b`
      have hrb : ¬ Period (diff a (ind X)) (r - b) := fun h => hbp (by
        have := hrp.sub h
        rwa [sub_sub_cancel] at this)
      have hshift : ∀ u, u ∈ face R (-b) ↔ u + b ∈ L := by
        have h1 : ∀ z ∈ L, z - b ∈ face R (-b) := by
          intro z hz
          have hzb := (hL z hz.1).1 hz
          have hzR := hzb.sub_mem_face hρ F.hb hz.1
          refine ⟨hzR, fun q hq => ?_⟩
          have h2 := (voronoi_neg hq.1) b hzb.1
          have h3 := hzb.2
          rw [inner_neg_right] at h2
          rw [inner_neg_left, inner_neg_left, inner_sub_right]
          linarith
        intro u
        constructor
        · intro hu
          have h2 := inner_eq_of_mem_face hu (h1 x hxL)
          have h3 : Tight Λ u (-b) := by
            refine ⟨Λ.neg_mem hxb.1, ?_⟩
            have := hxb.2
            rw [h2, inner_neg_neg, inner_neg_left, inner_sub_right]
            linarith
          have h4 := h3.sub_mem_face hρ (V.neg_mem F.hb) hu.1
          rw [sub_neg_eq_add] at h4
          refine (hL _ h4).2 ⟨hxb.1, ?_⟩
          have := h3.2
          rw [inner_neg_neg, inner_neg_left] at this
          rw [inner_add_right]; linarith
        · intro hu
          simpa using h1 _ hu
      obtain ⟨ψ₁, hψ₁⟩ := hK.isPolytope.face_face φ (-b)
      obtain ⟨ψ₂, hψ₂⟩ := hK.isPolytope.face_face ψ₁ f
      obtain ⟨ψ₃, hψ₃⟩ := hRp.face_face (-b) f
      obtain ⟨ψ₄, hψ₄⟩ := hRp.face_face ψ₃ χ
      have hx4 : face R ψ₄ = {x - b} := by
        rw [← hψ₄, ← hψ₃]
        ext u
        rw [face_shift (face_shift hshift f) χ, hx, mem_singleton_iff, mem_singleton_iff,
          eq_sub_iff_add_eq]
      obtain ⟨y, hyR, hyx, hxye, hyb, ⟨γ, hγ1, hγ2⟩, ⟨v, hv, hve, hv0, hvb, hyv⟩, hper⟩ :=
        horizontal_edge hK hX (b := -b) (c := r - b) (κ := κ) (x₂ := x + κ • e - b) (e := e)
          hV hdim hρ hx4 (hx'b.sub_mem_face hρ F.hb hx'L.1) (by abel)
          (fun h => hx'x (sub_left_injective h)) hν h0
          (by rw [inner_neg_left, F.be, neg_zero])
          (by rw [inner_sub_left, hre, F.be, sub_zero])
          (fun v hv hv0 hvt => by
            have h1 := hxb.sub_right_iff.1 hvt
            by_cases h2 : v + b = 0
            · exact Or.inl (eq_neg_of_add_eq_zero_left h2)
            · rcases htight _ (V.add_mem hv F.hb) h2 h1 with h3 | h3
              · exact absurd (by simpa using h3) hv0
              · exact Or.inr (eq_sub_of_add_eq h3))
          (fun h => hbp (by simpa using h.neg)) hrb
      have hyb' := hyb.sub_mem_face hρ (V.neg_mem F.hb) hyR
      rw [sub_neg_eq_add] at hyb'
      have hby : Tight Λ (y + b) b := by
        refine ⟨hxb.1, ?_⟩
        have := hyb.2
        rw [inner_neg_neg, inner_neg_left] at this
        rw [inner_add_right]; linarith
      refine ⟨y + b, hyb', fun h => hyx (eq_sub_of_add_eq h), ?_, hby, fun θ hθ => ?_,
        ⟨v + b, V.add_mem hv F.hb, by rw [inner_add_left, hve, F.be, add_zero],
          fun h => hvb (eq_neg_of_add_eq_zero_left h), fun h => hv0 (by simpa using h), ?_⟩, ?_⟩
      · rw [show x - (y + b) = x - b - y by abel]; exact hxye
      · refine hdir γ y ?_ θ (hγ1 _ ?_)
        · rw [inner_sub_right, inner_sub_right] at hγ2
          linarith
        · have h1 := ((hL _ hθ.1).1 hθ).sub_mem_face hρ F.hb hθ.1
          rwa [show y + b + θ • e - b = y + θ • e by abel] at h1
      · refine hby.sub_right_iff.1 ?_
        rwa [add_sub_cancel_right]
      · intro u
        have h1 := hper (u + b)
        simp only [diff] at h1 ⊢
        rw [show x - (y + b) = x - b - y by abel]
        rw [show u + b + (x - b - y) + -b = u + (x - b - y) by abel,
          show u + b + -b = u by abel] at h1
        rw [show u + (x - b - y) + b = u + b + (x - b - y) by abel]
        linarith
    · obtain ⟨ψ₃, hψ₃⟩ := hRp.face_face b f
      obtain ⟨ψ₄, hψ₄⟩ := hRp.face_face ψ₃ χ
      obtain ⟨y, hyR, hyx, hxye, hyb, ⟨γ, hγ1, hγ2⟩, hv, hper⟩ :=
        horizontal_edge hK hX (b := b) (c := r) (κ := κ) (x₂ := x + κ • e) (e := e) (ψ := ψ₄)
          hV hdim hρ (by rw [← hψ₄, ← hψ₃]; exact hx) hx'L.1 rfl hx'x hν h0 F.be hre htight hbp hrp
      exact ⟨y, hyR, hyx, hxye, hyb, fun θ hθ => hdir γ y hγ2 θ (hγ1 _ hθ.1), hv, hper⟩
  have hyL : y ∈ L := (hL y hyR).2 hyb
  have hbxy : inner ℝ b x = inner ℝ b y := inner_eq_of_mem_face hxL hyL
  -- `y` lies on the opposite edge
  have hlt : inner ℝ f y < inner ℝ f x := by
    refine lt_of_le_of_ne (hxA.2 y hyL) fun h => hyx ?_
    obtain ⟨k, hk⟩ := F.span_e (hV x hxL.1 y hyR) (by rw [inner_sub_right, hbxy, sub_self])
      (by rw [inner_sub_right, h, sub_self])
    rw [hk, real_inner_smul_right] at hxye
    rw [(mul_eq_zero.1 hxye).resolve_right F.ee.ne', zero_smul, sub_eq_zero] at hk
    exact hk.symm
  have hle : inner ℝ f y ≤ inner ℝ f y₀ := by
    by_contra h
    push Not at h
    obtain ⟨p, s, hvs⟩ := F.span_of_perp hv hve
    have hvv : ∀ w, inner ℝ v w = p * inner ℝ b w + s * inner ℝ f w := fun w => by
      rw [hvs, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hmax := (hyv.mem_face hyR.1).2
    have h1 := hmax x hxL.1.1
    have h2 := hmax y₀ hy₀.1.1.1
    rw [hvv, hvv, hbxy] at h1
    rw [hvv, hvv, inner_eq_of_mem_face hy₀.1 hyL] at h2
    have hs : s = 0 := by
      refine le_antisymm ?_ ?_ <;> by_contra h3 <;> push Not at h3 <;> nlinarith
    rw [hs, zero_smul, add_zero] at hvs
    have hp0 : p ≠ 0 := fun h => hv0 (by rw [hvs, h, zero_smul])
    have h3 := hyv.2
    have h4 := hyb.2
    rw [hvs, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right] at h3
    have h5 : p * inner ℝ b b * (p - 1) = 0 := by linear_combination -h3 + p * h4
    have h6 := sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left (mul_ne_zero hp0 F.bb.ne'))
    exact hvb (by rw [hvs, h6, one_smul])
  have hyB : y ∈ face L (-f) := by
    refine mem_face_of_eq hy₀ hyL ?_
    have := hy₀.2 y hyL
    rw [inner_neg_left, inner_neg_left] at this ⊢
    linarith
  exact ⟨y, hyB, fun θ hθ => hyθ θ hθ.1, hper⟩

/-- **Alignment.** If the edges `[x₀, x₀ + α e]` and `[y₀, y₀ + β e]` of the paired facet `L` are
opposite and unequal, with the first shorter, and both have nonzero multiplicity for `T`, then a
pair of corresponding ends differs by a period of `T`. -/
theorem align (hK : TileBody (voronoiCell Λ)) (hX : IsTranslativeTiling (voronoiCell Λ) X)
    {φ a ρ b e f x₀ y₀ : E} {α β : ℝ} {V : Submodule ℝ E}
    (hV : InFlat (face (voronoiCell Λ) φ) V) (hdim : Module.finrank ℝ V = 3)
    (hρ : InnerPt V (face (voronoiCell Λ) φ) ρ) (F : Frame V b e f)
    (hL : ∀ z ∈ face (voronoiCell Λ) φ,
      (z ∈ face (face (voronoiCell Λ) φ) b ↔ Tight Λ z b))
    (hA : face (face (face (voronoiCell Λ) φ) b) f = segment ℝ x₀ (x₀ + α • e))
    (hB : face (face (face (voronoiCell Λ) φ) b) (-f) = segment ℝ y₀ (y₀ + β • e))
    (hα : 0 < α) (hαβ : α < β)
    (h0 : ZeroAlong V (mult (face (voronoiCell Λ) φ) (diff a (ind X))))
    (hneA : ¬ ZeroAlong ((V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ)
      (mult (face (face (face (voronoiCell Λ) φ) b) f) (diff b (diff a (ind X)))))
    (hneB : ¬ ZeroAlong ((V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ (-f))ᗮ)
      (mult (face (face (face (voronoiCell Λ) φ) b) (-f)) (diff b (diff a (ind X))))) :
    Period (diff b (diff a (ind X))) (x₀ - y₀) ∨
      Period (diff b (diff a (ind X))) (x₀ + α • e - (y₀ + β • e)) := by
  set R := face (voronoiCell Λ) φ with hR
  set L := face R b with hLdef
  have hβ : 0 < β := hα.trans hαβ
  have hee := F.ee
  have hx₀ : x₀ ∈ face L f := hA ▸ left_mem_segment ℝ _ _
  have hx₁ : x₀ + α • e ∈ face L f := hA ▸ right_mem_segment ℝ _ _
  have hy₀ : y₀ ∈ face L (-f) := hB ▸ left_mem_segment ℝ _ _
  have hy₁ : y₀ + β • e ∈ face L (-f) := hB ▸ right_mem_segment ℝ _ _
  have hcoord : ∀ {θ : ℝ} {u c : E}, u ∈ segment ℝ c (c + θ • e) → 0 ≤ θ →
      0 ≤ inner ℝ e (u - c) ∧ inner ℝ e (u - c) ≤ θ * inner ℝ e e := by
    intro θ u c hu hθ
    rw [segment_eq_image'] at hu
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hu
    have : c + t • (c + θ • e - c) - c = (t * θ) • e := by module
    rw [this, real_inner_smul_right]
    have h1 := mul_nonneg hθ hee.le
    constructor
    · rw [mul_assoc]; exact mul_nonneg ht0 h1
    · rw [mul_assoc]; exact mul_le_of_le_one_left h1 ht1
  have hbR : ∀ z ∈ L, z - b ∈ R := fun z hz =>
    ((hL z hz.1).1 hz).sub_mem_face hρ F.hb hz.1
  have hxt := (hL x₀ hx₀.1.1).1 hx₀.1
  have hyt := (hL y₀ hy₀.1.1).1 hy₀.1
  have hbxy : inner ℝ b y₀ = inner ℝ b x₀ := inner_eq_of_mem_face hy₀.1 hx₀.1
  -- the two edges lie at different heights
  have hlt : inner ℝ f y₀ < inner ℝ f x₀ := by
    refine lt_of_le_of_ne (hx₀.2 y₀ hy₀.1) fun h => ?_
    have h1 : y₀ ∈ face L f := mem_face_of_eq hx₀ hy₀.1 h
    have h2 : y₀ + β • e ∈ face L f := by
      refine mem_face_of_eq hx₀ hy₁.1 ?_
      rw [inner_add_right, real_inner_smul_right, F.fe, mul_zero, add_zero, h]
    rw [hA] at h1 h2
    have h3 := hcoord h1 hα.le
    have h4 := hcoord h2 hα.le
    rw [show y₀ + β • e - x₀ = (y₀ - x₀) + β • e by abel, inner_add_right,
      real_inner_smul_right] at h4
    nlinarith
  obtain ⟨r, hrV, hre, hrf, hrA, z₁, hz₁R, hz₁r, hz₁b⟩ :=
    exists_side hK hX hV hρ F hL hbR hx₀ hα.ne' hx₁ hy₀.1 hlt h0 hneA
  obtain ⟨r', hrV', hre', hrf', hrB, -⟩ :=
    exists_side hK hX hV hρ F.neg hL hbR hy₀ hβ.ne' hy₁ hx₀.1
      (by rw [inner_neg_left, inner_neg_left]; linarith) h0 hneB
  obtain ⟨p, s, hr⟩ := F.span_of_perp hrV hre
  obtain ⟨p', s', hr'⟩ := F.span_of_perp hrV' hre'
  have hrv : ∀ w, inner ℝ r w = p * inner ℝ b w + s * inner ℝ f w := fun w => by
    rw [hr, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hrv' : ∀ w, inner ℝ r' w = p' * inner ℝ b w + s' * inner ℝ f w := fun w => by
    rw [hr', inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hff := F.ff
  have hs : 0 < s := by
    rw [hrv, F.bf, mul_zero, zero_add] at hrf
    exact (mul_pos_iff_of_pos_right hff).1 hrf
  have hs' : s' < 0 := by
    rw [inner_neg_right, hrv', F.bf, mul_zero, zero_add] at hrf'
    by_contra h
    push Not at h
    have := mul_nonneg h hff.le
    linarith
  have hxr := (hrA x₀ hx₀).1
  have hyr := (hrB y₀ hy₀).1
  -- the whole tile lies between the two edges along `b`
  have hstrip : ∀ z ∈ voronoiCell Λ, Tight Λ z b →
      inner ℝ f y₀ ≤ inner ℝ f z ∧ inner ℝ f z ≤ inner ℝ f x₀ := by
    intro z hz hzb
    have h1 : inner ℝ b z = inner ℝ b x₀ := by have := hzb.2; have := hxt.2; linarith
    have h2 := (hxr.mem_face hx₀.1.1.1).2 z hz
    have h3 := (hyr.mem_face hy₀.1.1.1).2 z hz
    rw [hrv, hrv, h1] at h2
    rw [hrv', hrv', h1, hbxy] at h3
    constructor
    · by_contra h; push Not at h; nlinarith
    · by_contra h; push Not at h; nlinarith
  have hrefl : ∀ z ∈ L, b - z ∈ voronoiCell Λ ∧ Tight Λ (b - z) b := by
    intro z hz
    have h1 := (hL z hz.1).1 hz
    have h2 := voronoi_neg (h1.sub_mem hz.1.1)
    rw [neg_sub] at h2
    refine ⟨h2, h1.1, ?_⟩
    have := h1.2
    rw [inner_sub_right]; linarith
  have hsum : inner ℝ f x₀ + inner ℝ f y₀ = 0 := by
    have h1 := hstrip _ (hrefl x₀ hx₀.1).1 (hrefl x₀ hx₀.1).2
    have h2 := hstrip _ (hrefl y₀ hy₀.1).1 (hrefl y₀ hy₀.1).2
    rw [inner_sub_right, F.fb] at h1 h2
    linarith
  -- the two normals make an acute angle
  have hbr : 0 < inner ℝ b r := by
    refine lt_of_le_of_ne (hxt.inner_nonneg hx₀.1.1.1 hxr) fun h => ?_
    have hbr0 := h.symm
    have hrx : ∀ z ∈ face L f, z - r ∈ face L (-f) := by
      intro z hz
      have h1 := hrA z hz
      have h2 : Tight Λ (z - r) b := by
        have h3 := ((hL z hz.1.1).1 hz.1)
        refine ⟨h3.1, ?_⟩
        rw [inner_sub_right, hbr0, sub_zero]; exact h3.2
      have h4 : z - r ∈ L := (hL _ h1.2).2 h2
      have h5 : Tight Λ (z - r) (-r) := by
        rw [h1.1.sub_right_iff, neg_add_cancel]; exact tight_zero z
      have h6 := (h5.mem_face h1.2.1).2 y₀ hy₀.1.1.1
      rw [inner_neg_left, inner_neg_left, neg_le_neg_iff, hrv, hrv,
        inner_eq_of_mem_face h4 hy₀.1] at h6
      refine mem_face_of_eq hy₀ h4 ?_
      have h7 := (hstrip _ h1.2.1 h2).1
      rw [inner_neg_left, inner_neg_left, neg_inj]
      refine le_antisymm ?_ h7
      by_contra h8; push Not at h8; nlinarith
    have hry : ∀ z ∈ face L (-f), z + r ∈ face L f := by
      intro z hz
      have h1 := hrx x₀ hx₀
      have h2 : inner ℝ r z = inner ℝ r (x₀ - r) := by
        rw [hrv, hrv, inner_eq_of_mem_face hz.1 h1.1]
        have := inner_eq_of_mem_face hz h1
        rw [inner_neg_left, inner_neg_left, neg_inj] at this
        rw [this]
      have h3 : Tight Λ z (-r) := by
        refine ⟨Λ.neg_mem hxr.1, ?_⟩
        have := hxr.2
        rw [inner_neg_neg, inner_neg_left, h2, inner_sub_right]
        linarith
      have h4 := h3.sub_mem_face hρ (V.neg_mem hrV) hz.1.1
      rw [sub_neg_eq_add] at h4
      have h5 : z + r ∈ L := by
        refine (hL _ h4).2 ⟨hxt.1, ?_⟩
        have := ((hL z hz.1.1).1 hz.1).2
        rw [inner_add_right, hbr0, add_zero]; exact this
      refine mem_face_of_eq hx₀ h5 ?_
      have h6 := inner_eq_of_mem_face hz h1
      rw [inner_neg_left, inner_neg_left, neg_inj, inner_sub_right] at h6
      rw [inner_add_right, h6]; ring
    have h1 := hry y₀ hy₀
    have h2 := hry _ hy₁
    rw [hA] at h1 h2
    have h3 := hcoord h1 hα.le
    have h4 := hcoord h2 hα.le
    rw [show y₀ + β • e + r - x₀ = (y₀ + r - x₀) + β • e by abel, inner_add_right,
      real_inner_smul_right] at h4
    nlinarith
  -- only `b` and `r` can be tight among the horizontal vectors
  have hrne : b ≠ r := fun h => by
    rw [← h, F.bf] at hrf; exact lt_irrefl _ hrf
  have htight : ∀ x ∈ face L f, ∀ v ∈ V, v ≠ 0 → inner ℝ v e = 0 → Tight Λ x v →
      v = b ∨ v = r := by
    intro x hx v hv hv0 hve hvx
    have hxr := (hrA x hx).1
    have hxt := (hL x hx.1.1).1 hx.1
    have hxK := hx.1.1.1
    obtain ⟨pv, sv, hvs⟩ := F.span_of_perp hv hve
    set k := sv / s with hk
    set j := pv - k * p with hj
    have hvjk : v = j • b + k • r := by
      rw [hvs, hr, hj, smul_add, smul_smul, smul_smul, hk, div_mul_cancel₀ _ hs.ne']
      module
    have hvw : ∀ w, inner ℝ v w = j * inner ℝ b w + k * inner ℝ r w := fun w => by
      rw [hvjk, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hmax := (hvx.mem_face hxK).2
    have hfx : inner ℝ f x = inner ℝ f x₀ := inner_eq_of_mem_face hx hx₀
    have hbx : inner ℝ b x = inner ℝ b x₀ := inner_eq_of_mem_face hx.1 hx₀.1
    have hk0 : 0 ≤ k := by
      have h1 := hmax y₀ hy₀.1.1.1
      rw [hvs, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, hbx, hbxy, hfx] at h1
      have : 0 ≤ sv := by
        by_contra h; push Not at h; nlinarith
      exact div_nonneg this hs.le
    have hj0 : 0 ≤ j := by
      have h1 := hmax z₁ hz₁R.1
      have h2 : inner ℝ r z₁ = inner ℝ r x := by
        have := hz₁r.2; have := hxr.2; linarith
      rw [hvw, hvw, h2, hbx] at h1
      by_contra h; push Not at h; nlinarith
    have hbt := hxt.2
    have hrt := hxr.2
    have hexp : ∀ c d : ℝ, inner ℝ (c • b + d • r) (c • b + d • r) -
        2 * inner ℝ (c • b + d • r) x = c * (c - 1) * inner ℝ b b + d * (d - 1) * inner ℝ r r +
          2 * c * d * inner ℝ b r := by
      intro c d
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm b r]
      linear_combination (-c) * hbt + (-d) * hrt
    have hlat : ∀ c d : ℝ, c • b + d • r ∈ Λ → 0 ≤ c * (c - 1) * inner ℝ b b +
        d * (d - 1) * inner ℝ r r + 2 * c * d * inner ℝ b r := by
      intro c d h
      rw [← hexp]
      have := hxK _ h
      linarith
    have hbr0 : 0 < inner ℝ (b - r) (b - r) := real_inner_self_pos.2 (sub_ne_zero.2 hrne)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm b r] at hbr0
    have hzl : ∀ m n : ℤ, (m : ℝ) • b + (n : ℝ) • r ∈ Λ := fun m n => by
      rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
      exact Λ.add_mem (Λ.smul_mem m hxt.1) (Λ.smul_mem n hxr.1)
    have hr0 : r ≠ 0 := fun h => by rw [h, inner_zero_left] at hrf; exact lt_irrefl _ hrf
    have h3 := corner_coords F.bb (real_inner_self_pos.2 hr0) hbr (by linarith) hj0 hk0
      (by rw [← hexp, ← hvjk]; have := hvx.2; linarith)
      (fun m n => hlat _ _ (by
        have := Λ.sub_mem hvx.1 (hzl m n)
        rwa [hvjk, show j • b + k • r - ((m : ℝ) • b + (n : ℝ) • r) =
          (j - m) • b + (k - n) • r by module] at this))
      (fun m n => hlat _ _ (by
        have := Λ.sub_mem (hzl m n) hvx.1
        rwa [hvjk, show ((m : ℝ) • b + (n : ℝ) • r) - (j • b + k • r) =
          (m - j) • b + (n - k) • r by module] at this))
    rcases h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [h4, h5] at hvjk
    · exact absurd (by simpa using hvjk) hv0
    · exact Or.inl (by simpa using hvjk)
    · exact Or.inr (by simpa using hvjk)
  -- at a point of interior height every tight vector is horizontal
  have hhoriz : ∀ x ∈ face L f, ∀ z₁ ∈ voronoiCell Λ, ∀ z₂ ∈ voronoiCell Λ, Tight Λ z₁ b →
      Tight Λ z₂ b → inner ℝ f z₁ = inner ℝ f x → inner ℝ f z₂ = inner ℝ f x →
      inner ℝ e z₁ < inner ℝ e x → inner ℝ e x < inner ℝ e z₂ →
      ∀ v ∈ V, v ≠ 0 → Tight Λ x v → v = b ∨ v = r := by
    intro x hx z₁ hz₁ z₂ hz₂ hb₁ hb₂ hf₁ hf₂ he₁ he₂ v hv hv0 hvx
    refine htight x hx v hv hv0 ?_ hvx
    obtain ⟨pv, qv, sv, hvs⟩ := F.span v hv
    have hvw : ∀ w, inner ℝ v w = pv * inner ℝ b w + qv * inner ℝ e w + sv * inner ℝ f w :=
      fun w => by
        rw [hvs, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left]
    have hmax := (hvx.mem_face hx.1.1.1).2
    have hxt := (hL x hx.1.1).1 hx.1
    have hb₁' : inner ℝ b z₁ = inner ℝ b x := by have := hb₁.2; have := hxt.2; linarith
    have hb₂' : inner ℝ b z₂ = inner ℝ b x := by have := hb₂.2; have := hxt.2; linarith
    have h1 := hmax z₁ hz₁
    have h2 := hmax z₂ hz₂
    rw [hvw, hvw, hb₁', hf₁] at h1
    rw [hvw, hvw, hb₂', hf₂] at h2
    have hq : qv = 0 := by
      refine le_antisymm ?_ ?_ <;> by_contra h3 <;> push Not at h3 <;> nlinarith
    rw [hvw, F.be, F.fe, hq]; ring
  have hbp : ¬ Period (diff a (ind X)) b := by
    refine fun h => hneA fun z => Eventually.of_forall fun w => ?_
    refine finsum_eq_zero_of_forall_eq_zero fun u => ?_
    rw [diff, h, sub_self, zero_mul]
  have hαe := mul_pos hα hee
  have hβe : α * inner ℝ e e < β * inner ℝ e e := mul_lt_mul_of_pos_right hαβ hee
  have hw₀ := hrefl _ hy₁.1
  have hw₁ := hrefl _ hy₀.1
  have hfw₁ : inner ℝ f (b - y₀) = inner ℝ f x₀ := by
    rw [inner_sub_right, F.fb]; linarith
  have hfw₀ : inner ℝ f (b - (y₀ + β • e)) = inner ℝ f x₀ := by
    rw [inner_sub_right, F.fb, inner_add_right, real_inner_smul_right, F.fe]; linarith
  have hfx₁ : inner ℝ f (x₀ + α • e) = inner ℝ f x₀ := inner_eq_of_mem_face hx₁ hx₀
  have hex₁ : inner ℝ e (x₀ + α • e) = inner ℝ e x₀ + α * inner ℝ e e := by
    rw [inner_add_right, real_inner_smul_right]
  have hew₁ : inner ℝ e (b - y₀) = -inner ℝ e y₀ := by rw [inner_sub_right, F.eb, zero_sub]
  have hew₀ : inner ℝ e (b - (y₀ + β • e)) = -inner ℝ e y₀ - β * inner ℝ e e := by
    rw [inner_sub_right, F.eb, inner_add_right, real_inner_smul_right]; ring
  rcases lt_or_ge (-inner ℝ e y₀ - β * inner ℝ e e) (inner ℝ e x₀) with hcase | hcase
  · left
    obtain ⟨y, hy, hyθ, hper⟩ := align_end hK hX hV hdim hρ F hL (x := x₀) (χ := -e) (κ := α)
      (by rw [hA, segment_symm]
          exact face_segment_right (by rw [inner_neg_left, inner_neg_left, hex₁]; linarith))
      hα.ne' hx₁ hy₀ h0 hbp hre
      (hhoriz x₀ hx₀ _ hw₀.1 _ hx₁.1.1.1 hw₀.2 ((hL _ hx₁.1.1).1 hx₁.1) hfw₀ hfx₁
        (by rw [hew₀]; exact hcase) (by rw [hex₁]; linarith))
    have hyB := hB ▸ hy
    rw [segment_eq_image'] at hyB
    obtain ⟨t, ⟨ht0, ht1⟩, hty⟩ := hyB
    have hty : y = y₀ + (t * β) • e := by rw [← hty]; module
    have h1 := hyθ (-(t * β)) (by rw [hty, neg_smul, add_neg_cancel_right]; exact hy₀)
    have h2 := mul_nonneg ht0 hβ.le
    have h3 : t * β = 0 := by
      refine le_antisymm ?_ h2
      by_contra h; push Not at h; nlinarith
    rw [hty, h3, zero_smul, add_zero] at hper
    exact hper
  · right
    obtain ⟨y, hy, hyθ, hper⟩ := align_end hK hX hV hdim hρ F hL (x := x₀ + α • e) (χ := e)
      (κ := -α) (by rw [hA]; exact face_segment_right (by rw [hex₁]; linarith))
      (neg_ne_zero.2 hα.ne') (by rw [neg_smul, add_neg_cancel_right]; exact hx₀) hy₀ h0 hbp hre
      (hhoriz _ hx₁ _ hx₀.1.1.1 _ hw₁.1 hxt hw₁.2 hfx₁.symm (by rw [hfw₁, hfx₁])
        (by rw [hex₁]; linarith) (by rw [hex₁, hew₁]; linarith))
    have hyB := hB ▸ hy
    rw [segment_eq_image'] at hyB
    obtain ⟨t, ⟨ht0, ht1⟩, hty⟩ := hyB
    have hty : y = y₀ + (t * β) • e := by rw [← hty]; module
    have h1 := hyθ ((1 - t) * β) (by
      rw [hty, show y₀ + (t * β) • e + ((1 - t) * β) • e = y₀ + β • e by module]; exact hy₁)
    have h2 := mul_nonneg (sub_nonneg.2 ht1) hβ.le
    have h3 : (1 - t) * β = 0 := by
      refine le_antisymm ?_ h2
      by_contra h; push Not at h; nlinarith
    rw [hty, show t * β = β by linarith] at hper
    exact hper

end ErdosRogersStarNumber
