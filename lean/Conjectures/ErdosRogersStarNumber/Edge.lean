import Conjectures.ErdosRogersStarNumber.FourDim
import Conjectures.ErdosRogersStarNumber.Voronoi

/-!
# Edges of faces of a Voronoi tile

An edge with zero multiplicity gives a period that is a tight lattice vector at each end. This
locates an edge of a three-dimensional face at a vertex where only two vectors can be tight.
-/

open Set Metric Topology MeasureTheory Filter Pointwise

namespace ErdosRogersStarNumber

/-- The vector is a period of the weight. -/
def Period {E : Type*} [Add E] (η : E → ℝ) (s : E) : Prop := ∀ u, η (u + s) = η u

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem Period.neg {η : E → ℝ} {s : E} (h : Period η s) : Period η (-s) := fun u => by
  rw [← h (u + -s), neg_add_cancel_right]

omit [InnerProductSpace ℝ E] in
theorem Period.sub {η : E → ℝ} {s t : E} (h : Period η s) (h' : Period η t) :
    Period η (s - t) := fun u => by
  rw [← h' (u + (s - t)), show u + (s - t) + t = u + s by abel, h]

theorem finrank_inf_eq [FiniteDimensional ℝ E] {V : Submodule ℝ E} {n : E} (hn : n ∈ V)
    (hn0 : n ≠ 0) :
    Module.finrank ℝ (V ⊓ (ℝ ∙ n)ᗮ : Submodule ℝ E) + 1 = Module.finrank ℝ V := by
  have h := Submodule.finrank_add_inf_finrank_orthogonal
    ((Submodule.span_singleton_le_iff_mem n V).2 hn)
  rw [finrank_span_singleton hn0, inf_comm] at h
  omega

/-- A subspace vector orthogonal to a hyperplane of the subspace is a multiple of its normal. -/
theorem eq_smul_of_perp {V : Submodule ℝ E} {n t : E} (hn : n ∈ V) (hn0 : n ≠ 0) (ht : t ∈ V)
    (h : ∀ w ∈ V ⊓ (ℝ ∙ n)ᗮ, inner ℝ t w = 0) : ∃ l : ℝ, t = l • n := by
  by_contra hcon
  obtain ⟨w, hw, hne⟩ := exists_inner_ne hn hn0 ht fun h1 => by
    obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.1 h1
    exact hcon ⟨l, hl.symm⟩
  exact hne (h w hw)

theorem mem_perp {n v : E} : v ∈ (ℝ ∙ n)ᗮ ↔ inner ℝ n v = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

/-- An exposed point of a segment is one of its ends. -/
theorem exists_other_end {J : Set E} {a b x ψ : E} (hJ : J = segment ℝ a b)
    (hx : face J ψ = {x}) : ∃ y, J = segment ℝ x y := by
  rcases lt_trichotomy (inner ℝ ψ a) (inner ℝ ψ b) with h | h | h
  · rw [hJ, face_segment_right h, singleton_eq_singleton_iff] at hx
    exact ⟨a, by rw [hJ, segment_symm, hx]⟩
  · have h1 : ∀ z ∈ J, z ∈ face J ψ := by
      intro z hz
      refine ⟨hz, fun q hq => le_of_eq ?_⟩
      rw [hJ, segment_eq_image'] at hz hq
      obtain ⟨θ, _, rfl⟩ := hz
      obtain ⟨θ', _, rfl⟩ := hq
      rw [inner_segment, inner_segment, h, sub_self, mul_zero, mul_zero]
    rw [hx] at h1
    have ha : a = x := h1 a (hJ ▸ left_mem_segment ℝ a b)
    exact ⟨b, by rw [hJ, ha]⟩
  · rw [hJ, segment_symm, face_segment_right h, singleton_eq_singleton_iff] at hx
    exact ⟨b, by rw [hJ, hx]⟩

theorem InnerPt.exists_ne {W : Submodule ℝ E} {G : Set E} {r : E} (h : InnerPt W G r) {w : E}
    (hw : w ∈ W) (hw0 : w ≠ 0) (x : E) : ∃ z ∈ G, z ≠ x := by
  obtain ⟨δ, hδ, h1, h2⟩ := h.exists_smul hw
  by_contra hcon
  push Not at hcon
  have h3 : r + δ • w = r - δ • w := (hcon _ h1).trans (hcon _ h2).symm
  have h4 : (2 * δ) • w = 0 := by
    rw [mul_smul, two_smul]
    calc δ • w + δ • w = (r + δ • w) - (r - δ • w) := by abel
      _ = 0 := sub_eq_zero.2 h3
  exact hw0 ((smul_eq_zero.1 h4).resolve_left (by positivity))

end Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem eq_of_finrank_zero {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 0) {z : E}
    {P : E → Prop} (h : ∀ᵐ w : W, P (z + w)) : P z := by
  obtain ⟨w, hw⟩ := h.exists
  have h1 : (w : E) = 0 := by
    exact (Submodule.mem_bot ℝ).1 ((Submodule.finrank_eq_zero.1 hW).le w.2)
  rwa [h1, add_zero] at hw

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mult_singleton (η : E → ℝ) (x z : E) : mult {x} η z = η (z - x) := by
  unfold mult
  rw [finsum_eq_single _ (z - x) fun u hu => by
    rw [ind_of_notMem fun h => hu ?_, mul_zero]
    rw [← mem_singleton_iff.1 h, sub_sub_cancel], sub_sub_cancel, ind_of_mem (mem_singleton x), mul_one]

/-- A segment with zero multiplicity along its line gives a period. -/
theorem segment_period {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 1) {x y : E} (hxy : x ≠ y)
    (hJ : InFlat (segment ℝ x y) W) {η : E → ℝ} (hη : LocallyFiniteWeight η)
    (h : ZeroAlong W (mult (segment ℝ x y) η)) : Period η (x - y) := by
  have hn : x - y ∈ W := hJ x (left_mem_segment ℝ x y) y (right_mem_segment ℝ x y)
  have hn0 : x - y ≠ 0 := sub_ne_zero.2 hxy
  have hpos : 0 < inner ℝ (x - y) (x - y) := real_inner_self_pos.2 hn0
  rw [inner_sub_right] at hpos
  have h1 := h.constAlong.faceEq (isPolytope_segment x y) hJ hη _ hn hn0
  have hdim : Module.finrank ℝ (W ⊓ (ℝ ∙ (x - y))ᗮ : Submodule ℝ E) = 0 := by
    have := finrank_inf_eq hn hn0; omega
  have hf1 : face (segment ℝ x y) (x - y) = {x} := by
    rw [segment_symm]; exact face_segment_right (by linarith)
  have hf2 : face (segment ℝ x y) (-(x - y)) = {y} :=
    face_segment_right (by rw [inner_neg_left, inner_neg_left]; linarith)
  intro u
  have h2 := eq_of_finrank_zero (P := fun z => mult (face (segment ℝ x y) (x - y)) η z =
    mult (face (segment ℝ x y) (-(x - y))) η z) hdim (h1 (u + x))
  rw [hf1, hf2, mult_singleton, mult_singleton, add_sub_cancel_right] at h2
  rw [h2]; congr 1; abel

variable {Λ : Submodule ℤ E} [DiscreteTopology Λ] {X : Set E}

/-- **An edge period.** An edge of a Voronoi tile with zero multiplicity for a nonzero single
difference of the tiling is, up to sign, a period of the difference and a tight lattice vector at
each end. -/
theorem edge_period (hK : TileBody (voronoiCell Λ)) (hX : IsTranslativeTiling (voronoiCell Λ) X)
    {φ a x y : E} (hJ : face (voronoiCell Λ) φ = segment ℝ x y) (hxy : x ≠ y) {W : Submodule ℝ E}
    (hW : Module.finrank ℝ W = 1) (hJW : InFlat (face (voronoiCell Λ) φ) W)
    (hν : ∃ u, diff a (ind X) u ≠ 0)
    (h : ZeroAlong W (mult (face (voronoiCell Λ) φ) (diff a (ind X)))) :
    Tight Λ x (x - y) ∧ Period (diff a (ind X)) (x - y) := by
  have hη := hX.locallyFinite.diff a
  have hper : Period (diff a (ind X)) (x - y) := by
    rw [hJ] at h hJW
    exact segment_period hW hxy hJW hη h
  refine ⟨?_, hper⟩
  have hn : x - y ∈ W := hJW x (hJ ▸ left_mem_segment ℝ x y) y (hJ ▸ right_mem_segment ℝ x y)
  have hn0 : x - y ≠ 0 := sub_ne_zero.2 hxy
  have hpos : 0 < inner ℝ (x - y) (x - y) := real_inner_self_pos.2 hn0
  rw [inner_sub_right] at hpos
  have hf1 : face (face (voronoiCell Λ) φ) (x - y) = {x} := by
    rw [hJ, segment_symm]; exact face_segment_right (by linarith)
  have hf2 : face (face (voronoiCell Λ) φ) (-(x - y)) = {y} := by
    rw [hJ]; exact face_segment_right (by rw [inner_neg_left, inner_neg_left]; linarith)
  have hdim : Module.finrank ℝ (W ⊓ (ℝ ∙ (x - y))ᗮ : Submodule ℝ E) = 0 := by
    have := finrank_inf_eq hn hn0; omega
  rcases dichotomy hK hX hJW hn hn0 h with h1 | ⟨β, t, h1⟩ | ⟨h1, -⟩
  · rw [hf1, hf2, singleton_eq_singleton_iff] at h1
    exact absurd h1 hxy
  · have h2 := (h1.face_translate y).1 (by rw [hf2]; rfl)
    rw [hf1, mem_singleton_iff] at h2
    have h3 : t = x - y := by rw [← h2]; abel
    have h4 := (h1.lattice hK.isPolytope.isCompact).2.2 x (hJ ▸ left_mem_segment ℝ x y)
    rw [h3, hf1] at h4
    exact h4.1 rfl
  · obtain ⟨u, hu⟩ := hν
    have h2 := eq_of_finrank_zero (P := fun z => mult _ (diff a (ind X)) z = 0) hdim (h1 (u + x))
    rw [hf1, mult_singleton, add_sub_cancel_right] at h2
    exact absurd h2 hu

/-- The edges of a two-dimensional exposed face at a vertex: there is one that misses a given
point. Its difference with the vertex is a tight period, or a tight vector pairs it. -/
theorem edge_at (hK : TileBody (voronoiCell Λ)) (hX : IsTranslativeTiling (voronoiCell Λ) X)
    {φ a x z ψ c : E} {V : Submodule ℝ E} (hV : InFlat (face (voronoiCell Λ) φ) V)
    (hdim : Module.finrank ℝ V = 2) (hc : InnerPt V (face (voronoiCell Λ) φ) c)
    (hx : face (face (voronoiCell Λ) φ) ψ = {x}) (hz : z ∈ face (voronoiCell Λ) φ) (hzx : z ≠ x)
    (hν : ∃ u, diff a (ind X) u ≠ 0)
    (h0 : ZeroAlong V (mult (face (voronoiCell Λ) φ) (diff a (ind X)))) :
    ∃ n y, n ∈ V ∧ n ≠ 0 ∧ y ≠ x ∧ face (face (voronoiCell Λ) φ) n = segment ℝ x y ∧
      z ∉ segment ℝ x y ∧ x - y ∈ V ∧
      ((Tight Λ x (x - y) ∧ Period (diff a (ind X)) (x - y)) ∨
        ∃ u ∈ V, u ≠ 0 ∧ Tight Λ x u ∧ Tight Λ y u ∧ ¬ Tight Λ z u ∧
          Period (diff u (diff a (ind X))) (x - y)) := by
  set C := face (voronoiCell Λ) φ with hC
  have hCp : IsPolytope C := hK.isPolytope.face φ
  have hxC : x ∈ C := (hx ▸ mem_singleton x : x ∈ face C ψ).1
  obtain ⟨n, hn, hn0, ⟨r, hr⟩, hxn, hzn⟩ := hCp.exists_facet_in hV hc hz
    (show z ∉ face C ψ by rw [hx]; exact hzx)
  rw [hx, singleton_subset_iff] at hxn
  have hdimW : Module.finrank ℝ (V ⊓ (ℝ ∙ n)ᗮ : Submodule ℝ E) = 1 := by
    have := finrank_inf_eq hn hn0; omega
  obtain ⟨a₀, b₀, hab⟩ := exists_segment (hCp.face n) ⟨x, hxn⟩ (hV.face n) hdimW.le
  have hxJ : face (face C n) ψ = {x} := by
    refine Subset.antisymm (fun q hq => ?_) (singleton_subset_iff.2 ⟨hxn, fun q hq => ?_⟩)
    · rw [← hx]
      have h1 : x ∈ face C ψ := hx ▸ mem_singleton x
      exact mem_face_of_eq h1 hq.1.1 (le_antisymm (h1.2 q hq.1.1) (hq.2 x hxn))
    · exact (hx ▸ mem_singleton x : x ∈ face C ψ).2 q hq.1
  obtain ⟨y, hy⟩ := exists_other_end hab hxJ
  have hyJ : y ∈ face C n := hy ▸ right_mem_segment ℝ x y
  have hyx : y ≠ x := by
    rintro rfl
    obtain ⟨⟨w, hw⟩, hw0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)
      (M := (V ⊓ (ℝ ∙ n)ᗮ : Submodule ℝ E))).1 (by omega)
    obtain ⟨z', hz', hne⟩ := hr.exists_ne hw (fun h => hw0 (Subtype.ext h)) y
    rw [hy, segment_same] at hz'
    exact hne hz'
  refine ⟨n, y, hn, hn0, hyx, hy, hy ▸ hzn, hV x hxC y hyJ.1, ?_⟩
  have hη := hX.locallyFinite.diff a
  rcases dichotomy hK hX hV hn hn0 h0 with h1 | ⟨β, t, h1⟩ | ⟨h1, -⟩
  · exfalso
    obtain ⟨z', hz'⟩ := exists_mem_face hCp.isCompact ⟨x, hxC⟩ (-n)
    rw [← h1] at hz'
    have h2 := (h1 ▸ hz' : z' ∈ face C (-n)).2 z hz
    rw [inner_neg_left, inner_neg_left, neg_le_neg_iff] at h2
    exact hzn (mem_face_of_eq hz' hz (le_antisymm (hz'.2 z hz) h2))
  · right
    obtain ⟨-, ht0, htight⟩ := h1.lattice hK.isPolytope.isCompact
    have h2 : x - t ∈ face C (-n) := (h1.face_translate _).2 (by rwa [sub_add_cancel])
    have h3 := hV x hxC _ h2.1
    rw [sub_sub_cancel] at h3
    refine ⟨t, h3, ht0, (htight x hxC).1 hxn, (htight y hyJ.1).1 hyJ,
      fun h => hzn ((htight z hz).2 h), ?_⟩
    have h4 : ZeroAlong (V ⊓ (ℝ ∙ n)ᗮ) (mult (face C n) (diff t (diff a (ind X)))) := by
      intro z
      filter_upwards [h0.constAlong.faceEq hCp hV hη n hn hn0 z] with w hw
      rw [mult_diff hη (hCp.face n).isCompact.isBounded, hw, mult_translate h1.face_translate,
        sub_self]
    rw [hy] at h4
    exact segment_period hdimW hyx.symm (hy ▸ hV.face n) (hη.diff t) h4
  · left
    obtain ⟨φ', hφ'⟩ := hK.isPolytope.face_face φ n
    have h2 := hV.face n
    rw [← hC] at hφ'
    rw [hφ'] at h1 h2 hy
    exact edge_period hK hX hy hyx.symm hdimW h2 hν h1

/-- **An edge at a vertex with two possible tight vectors.** Let `x` be a vertex of the
three-dimensional exposed face `R`, which has zero multiplicity for a nonzero single difference
`ν` of the tiling. Suppose that only `b` and `c`, both orthogonal to `e`, can be tight at `x` in the
direction space of `R`, and that neither is a period of `ν`. If `x + κ e ∈ R`, then some other point
`y` with `y - x` orthogonal to `e` lies in a face of `R` with `x` but not `x + κ e`. Moreover `b`
and a second vector orthogonal to `e` are tight at `y`, and `x - y` is a period of the difference
of `ν` by `b`. -/
theorem horizontal_edge (hK : TileBody (voronoiCell Λ))
    (hX : IsTranslativeTiling (voronoiCell Λ) X) {φ a x x₂ ψ ρ b c e : E} {κ : ℝ}
    {V : Submodule ℝ E} (hV : InFlat (face (voronoiCell Λ) φ) V) (hdim : Module.finrank ℝ V = 3)
    (hρ : InnerPt V (face (voronoiCell Λ) φ) ρ)
    (hx : face (face (voronoiCell Λ) φ) ψ = {x}) (hx₂ : x₂ ∈ face (voronoiCell Λ) φ)
    (hxe : x₂ = x + κ • e) (hxx : x₂ ≠ x) (hν : ∃ u, diff a (ind X) u ≠ 0)
    (h0 : ZeroAlong V (mult (face (voronoiCell Λ) φ) (diff a (ind X))))
    (hbe : inner ℝ b e = 0) (hce : inner ℝ c e = 0)
    (htight : ∀ v ∈ V, v ≠ 0 → Tight Λ x v → v = b ∨ v = c)
    (hbp : ¬ Period (diff a (ind X)) b) (hcp : ¬ Period (diff a (ind X)) c) :
    ∃ y ∈ face (voronoiCell Λ) φ, y ≠ x ∧ inner ℝ e (x - y) = 0 ∧ Tight Λ y b ∧
      (∃ γ : E, (∀ z ∈ face (voronoiCell Λ) φ, inner ℝ γ z ≤ inner ℝ γ y) ∧
        inner ℝ γ x₂ < inner ℝ γ x) ∧
      (∃ v ∈ V, inner ℝ v e = 0 ∧ v ≠ 0 ∧ v ≠ b ∧ Tight Λ y v) ∧
      Period (diff b (diff a (ind X))) (x - y) := by
  set R := face (voronoiCell Λ) φ with hR
  have hRp : IsPolytope R := hK.isPolytope.face φ
  have hxmem : x ∈ face R ψ := hx ▸ mem_singleton x
  have hxR : x ∈ R := hxmem.1
  -- a facet through the vertex that misses the other point
  obtain ⟨γ, hγ, hγ0, ⟨r, hr⟩, hxγ, hx₂γ⟩ := hRp.exists_facet_in hV hρ hx₂
    (show x₂ ∉ face R ψ by rw [hx]; exact hxx)
  rw [hx, singleton_subset_iff] at hxγ
  have hγlt : inner ℝ γ x₂ < inner ℝ γ x :=
    lt_of_le_of_ne (hxγ.2 _ hx₂) fun h => hx₂γ (mem_face_of_eq hxγ hx₂ h)
  have hγe : inner ℝ γ e ≠ 0 := by
    intro h
    rw [hxe, inner_add_right, real_inner_smul_right, h, mul_zero, add_zero] at hγlt
    exact lt_irrefl _ hγlt
  have horth : ∀ v ∈ V, v ≠ 0 → Tight Λ x v → inner ℝ v e = 0 := by
    intro v hv hv0 h
    rcases htight v hv hv0 h with rfl | rfl <;> assumption
  -- this facet has zero multiplicity
  have hzero : ZeroAlong (V ⊓ (ℝ ∙ γ)ᗮ) (mult (face R γ) (diff a (ind X))) := by
    rcases dichotomy hK hX hV hγ hγ0 h0 with h1 | ⟨β, t, h1⟩ | ⟨h1, -⟩
    · exfalso
      have h2 := (h1 ▸ hxγ : x ∈ face R (-γ)).2 x₂ hx₂
      rw [inner_neg_left, inner_neg_left] at h2
      linarith
    · exfalso
      obtain ⟨-, ht0, ht⟩ := h1.lattice hK.isPolytope.isCompact
      have h2 : x - t ∈ face R (-γ) := (h1.face_translate _).2 (by rwa [sub_add_cancel])
      have h3 := hV x hxR _ h2.1
      rw [sub_sub_cancel] at h3
      have h4 := (ht x hxR).1 hxγ
      obtain ⟨l, hl⟩ := eq_smul_of_perp hγ hγ0 h3 fun w hw =>
        hr.inner_eq_zero (fun g hg =>
          (((ht _ hr.mem.1).1 hr.mem).mem_face hr.mem.1.1).2 g hg.1.1) hw
      have h5 := horth t h3 ht0 h4
      rw [hl, real_inner_smul_left] at h5
      refine ht0 ?_
      rw [hl, (mul_eq_zero.1 h5).resolve_right hγe, zero_smul]
    · exact h1
  obtain ⟨φ', hφ'⟩ := hK.isPolytope.face_face φ γ
  rw [← hR] at hφ'
  set C := face R γ with hC
  set VC := V ⊓ (ℝ ∙ γ)ᗮ with hVC
  have hCV : InFlat C VC := hV.face γ
  have hdimC : Module.finrank ℝ VC = 2 := by
    rw [hVC]
    have := finrank_inf_eq hγ hγ0
    omega
  have hxC : face C ψ = {x} := by
    refine Subset.antisymm (fun q hq => ?_) (singleton_subset_iff.2 ⟨hxγ, fun q hq =>
      hxmem.2 q hq.1⟩)
    rw [← hx]
    exact mem_face_of_eq hxmem hq.1.1 (le_antisymm (hxmem.2 q hq.1.1) (hq.2 x hxγ))
  rw [hφ'] at hCV hr hzero hxC
  have hCR : ∀ q, q ∈ face (voronoiCell Λ) φ' → q ∈ C := fun q hq => hφ' ▸ hq
  -- no edge at the vertex gives a period, so each edge is paired
  have hedge : ∀ z ∈ face (voronoiCell Λ) φ', z ≠ x → ∃ y, y ∈ C ∧ y ≠ x ∧ (∃ n,
      face (face (voronoiCell Λ) φ') n = segment ℝ x y) ∧
      ∃ u ∈ VC, u ≠ 0 ∧ Tight Λ x u ∧ Tight Λ y u ∧ ¬ Tight Λ z u ∧
        Period (diff u (diff a (ind X))) (x - y) := by
    intro z hz hzx
    obtain ⟨n, y, -, -, hyx, hJ, -, hyV, h1⟩ := edge_at hK hX hCV hdimC hr hxC hz hzx hν hzero
    refine ⟨y, hCR y (hJ ▸ right_mem_segment ℝ x y : y ∈ face _ n).1, hyx, ⟨n, hJ⟩, ?_⟩
    rcases h1 with ⟨h1, h2⟩ | h1
    · exfalso
      rcases htight _ hyV.1 (sub_ne_zero.2 hyx.symm) h1 with h3 | h3
      · exact hbp (h3 ▸ h2)
      · exact hcp (h3 ▸ h2)
    · exact h1
  obtain ⟨⟨w, hw⟩, hw0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := VC)).1
    (hdimC.symm ▸ two_pos)
  obtain ⟨z₀, hz₀, hz₀x⟩ := hr.exists_ne hw (fun h => hw0 (Subtype.ext h)) x
  obtain ⟨y₁, hy₁C, hy₁, hJ₁, u₁, hu₁, hu₁0, hu₁x, hu₁y, -, hper₁⟩ := hedge z₀ hz₀ hz₀x
  obtain ⟨y₂, hy₂C, hy₂, hJ₂, u₂, hu₂, hu₂0, hu₂x, hu₂y, hu₂n, hper₂⟩ :=
    hedge y₁ (hφ' ▸ hy₁C) hy₁
  have hne : u₁ ≠ u₂ := fun h => hu₂n (h ▸ hu₁y)
  -- the facet is orthogonal to `e`
  have hflat : ∀ v ∈ VC, inner ℝ v e = 0 := by
    have he₁ := horth u₁ hu₁.1 hu₁0 hu₁x
    have he₂ := horth u₂ hu₂.1 hu₂0 hu₂x
    have hli : LinearIndependent ℝ ![(⟨u₁, hu₁⟩ : VC), ⟨u₂, hu₂⟩] := by
      rw [LinearIndependent.pair_iff' fun h => hu₁0 (congrArg Subtype.val h)]
      intro k hk
      have hk : k • u₁ = u₂ := congrArg Subtype.val hk
      have h1 := hu₁x.2
      have h2 := hu₂x.2
      rw [← hk, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right] at h2
      have h3 : 0 < inner ℝ u₁ u₁ := real_inner_self_pos.2 hu₁0
      have hk0 : k ≠ 0 := fun h => hu₂0 (by rw [← hk, h, zero_smul])
      have h4 : k * inner ℝ u₁ u₁ * (k - 1) = 0 := by linear_combination -h2 + k * h1
      have h5 : k = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (mul_ne_zero hk0 h3.ne'))
      exact hne (by rw [← hk, h5, one_smul])
    have hspan := hli.span_eq_top_of_card_eq_finrank' (by rw [hdimC]; rfl)
    intro v hv
    have h1 : (⟨v, hv⟩ : VC) ∈ Submodule.span ℝ (Set.range ![(⟨u₁, hu₁⟩ : VC), ⟨u₂, hu₂⟩]) := by
      rw [hspan]; trivial
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union,
      Submodule.mem_span_pair] at h1
    obtain ⟨p, q, hpq⟩ := h1
    have hpq : p • u₁ + q • u₂ = v := congrArg Subtype.val hpq
    rw [← hpq, inner_add_left, real_inner_smul_left, real_inner_smul_left, he₁, he₂]
    ring
  -- one of the two edges is paired by `b`
  obtain ⟨y, hyC, hyx, ⟨n, hJ⟩, hbx, hby, hper⟩ : ∃ y, y ∈ C ∧ y ≠ x ∧ (∃ n,
      face (face (voronoiCell Λ) φ') n = segment ℝ x y) ∧ Tight Λ x b ∧ Tight Λ y b ∧
      Period (diff b (diff a (ind X))) (x - y) := by
    rcases htight u₁ hu₁.1 hu₁0 hu₁x with h1 | h1
    · subst h1; exact ⟨y₁, hy₁C, hy₁, hJ₁, hu₁x, hu₁y, hper₁⟩
    · rcases htight u₂ hu₂.1 hu₂0 hu₂x with h2 | h2
      · subst h2; exact ⟨y₂, hy₂C, hy₂, hJ₂, hu₂x, hu₂y, hper₂⟩
      · exact absurd (h1.trans h2.symm) hne
  have hyV : x - y ∈ VC := hCV x (hφ' ▸ hxγ) y (hφ' ▸ hyC)
  refine ⟨y, hyC.1, hyx, by rw [real_inner_comm]; exact hflat _ hyV, hby, ⟨γ, hyC.2, hγlt⟩, ?_,
    hper⟩
  -- the other edge at the second vertex gives another tight vector
  obtain ⟨ψ', hψ'⟩ := (hK.isPolytope.face φ').face_face n (y - x)
  have hyv : face (face (voronoiCell Λ) φ') ψ' = {y} := by
    rw [← hψ', hJ]
    refine face_segment_right ?_
    have : 0 < inner ℝ (y - x) (y - x) := real_inner_self_pos.2 (sub_ne_zero.2 hyx)
    rw [inner_sub_right] at this
    linarith
  obtain ⟨-, y₃, -, -, hy₃, -, -, hy₃V, h1⟩ :=
    edge_at hK hX hCV hdimC hr hyv (hφ' ▸ hxγ) hyx.symm hν hzero
  rcases h1 with ⟨h1, h2⟩ | ⟨u, hu, hu0, huy, -, hux, -⟩
  · exact ⟨y - y₃, hy₃V.1, hflat _ hy₃V, sub_ne_zero.2 hy₃.symm, fun h => hbp (h ▸ h2), h1⟩
  · exact ⟨u, hu.1, hflat _ hu, hu0, fun h => hux (h ▸ hbx), huy⟩

end ErdosRogersStarNumber
