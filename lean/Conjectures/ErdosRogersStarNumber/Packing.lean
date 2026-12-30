import Conjectures.ErdosRogersStarNumber.Facet
import Conjectures.ErdosRogersStarNumber.Zonotope

/-!
# Separating contacts by packing

Let `Q` be an exposed face of a tile. If translates of two opposite facets of `Q` overlap in a
tiling, then a pair of opposite facets of the tile cuts them out of `Q`. Otherwise the zero
equation for a single difference of the tiling splits into one equation for each of the two
facets.
-/

open Set Metric Topology MeasureTheory Filter Pointwise

namespace ErdosRogersStarNumber

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The necessary conditions of Minkowski, Venkov and McMullen that the argument uses: a centrally
symmetric polytope, here centered at the origin, with centrally symmetric facets. -/
structure TileBody (K : Set E) : Prop where
  isPolytope : IsPolytope K
  nonempty_interior : (interior K).Nonempty
  neg : ∀ x ∈ K, -x ∈ K
  facet_symmetric : ∀ β, β ≠ 0 → IsFacet K β →
    ∃ c : E, ∀ x ∈ face K β, (2 : ℝ) • c - x ∈ face K β

/-- The vector `t` pairs the facets of `face K φ` with outer normals `n` and `-n`: they are cut out
by the opposite facets `face K β` and `face K (-β) = face K β - t` of `K`. -/
structure Paired (K : Set E) (φ n β t : E) : Prop where
  ne_zero : β ≠ 0
  isFacet : IsFacet K β
  translate : ∀ u, u ∈ face K (-β) ↔ u + t ∈ face K β
  inner_eq_zero : inner ℝ φ t = 0
  face_eq : face (face K φ) n = face K φ ∩ face K β
  face_neg_eq : face (face K φ) (-n) = face K φ ∩ face K (-β)

theorem Paired.face_translate {K : Set E} {φ n β t : E} (h : Paired K φ n β t) (u : E) :
    u ∈ face (face K φ) (-n) ↔ u + t ∈ face (face K φ) n := by
  rw [h.face_eq, h.face_neg_eq, mem_inter_iff, mem_inter_iff, h.translate]
  refine and_congr_left fun hu => ?_
  have h1 : inner ℝ φ (u + t) = inner ℝ φ u := by rw [inner_add_right, h.inner_eq_zero, add_zero]
  have h2 := (h.translate u).2 hu
  simp only [face, Set.mem_ofPred_eq, h1]
  exact and_congr_left fun _ => ⟨fun _ => hu.1, fun _ => h2.1⟩

theorem TileBody.mem_face_neg {K : Set E} (hK : ∀ x ∈ K, -x ∈ K) (β u : E) :
    u ∈ face K (-β) ↔ -u ∈ face K β := by
  have h1 : ∀ x, x ∈ K ↔ -x ∈ K := fun x => ⟨hK x, fun h => by simpa using hK _ h⟩
  simp only [face, Set.mem_ofPred_eq, ← h1 u, inner_neg_left, inner_neg_right, neg_le_neg_iff]
  refine and_congr_right fun _ => ⟨fun h q hq => ?_, fun h q hq => ?_⟩
  · have := h (-q) (hK q hq)
    rw [inner_neg_right] at this
    linarith
  · have := h (-q) (hK q hq)
    rw [inner_neg_right] at this
    linarith

theorem TileBody.exists_translate {K : Set E} (hK : TileBody K) {β : E} (hβ : β ≠ 0)
    (h : IsFacet K β) : ∃ t, ∀ u, u ∈ face K (-β) ↔ u + t ∈ face K β := by
  obtain ⟨c, hc⟩ := hK.facet_symmetric β hβ h
  refine ⟨(2 : ℝ) • c, fun u => ?_⟩
  rw [TileBody.mem_face_neg hK.neg]
  constructor
  · intro h
    convert hc _ h using 1
    abel
  · intro h
    convert hc _ h using 1
    abel

variable [FiniteDimensional ℝ E]

/-- **The separation argument.** If translates of opposite facets of the exposed face `face K φ`
meet in inner points of both, the facets are paired. -/
theorem exists_paired {K X : Set E} (hK : TileBody K) (hX : IsTranslativeTiling K X)
    {V : Submodule ℝ E} {φ n p x y : E} (hV : InFlat (face K φ) V) (hn : n ∈ V) (hx : x ∈ X)
    (hy : y ∈ X) (hr : InnerPt (V ⊓ (ℝ ∙ n)ᗮ) (face (face K φ) n) (p - x))
    (hs : InnerPt (V ⊓ (ℝ ∙ n)ᗮ) (face (face K φ) (-n)) (p - y))
    (hlt : inner ℝ n (p - y) < inner ℝ n (p - x)) : ∃ β t, Paired K φ n β t := by
  have hrK := hr.mem.1.1
  have hsK := hs.mem.1.1
  have hne : x ≠ y := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  -- a separating functional
  obtain ⟨f, c, hf1, hf2⟩ := geometric_hahn_banach_open_open
    (hX.recenter x).convex.interior isOpen_interior (hX.recenter y).convex.interior isOpen_interior
    (hX.disjoint x hx y hy hne)
  set ψ := (InnerProductSpace.toDual ℝ E).symm f
  have hψ : ∀ u, inner ℝ ψ u = f u := fun u => InnerProductSpace.toDual_symm_apply
  have hcl : ∀ z, tileAt K z ⊆ closure (interior (tileAt K z)) := by
    intro z
    rw [(hX.recenter z).convex.closure_interior_eq_closure_of_nonempty_interior
      (hX.recenter z).nonempty_interior]
    exact subset_closure
  have h1 : ∀ u ∈ tileAt K x, f u ≤ c := fun u hu =>
    closure_minimal (fun v hv => (hf1 v hv).le) (isClosed_le f.continuous continuous_const)
      (hcl x hu)
  have h2 : ∀ u ∈ tileAt K y, c ≤ f u := fun u hu =>
    closure_minimal (fun v hv => (hf2 v hv).le) (isClosed_le continuous_const f.continuous)
      (hcl y hu)
  have hpc : f p = c := le_antisymm (h1 p (mem_tileAt.2 hrK)) (h2 p (mem_tileAt.2 hsK))
  have hrψ : ∀ u ∈ K, inner ℝ ψ u ≤ inner ℝ ψ (p - x) := by
    intro u hu
    have h3 := h1 (u + x) (mem_tileAt.2 (by simpa using hu))
    rw [map_add, ← hpc] at h3
    rw [hψ, hψ, map_sub]; linarith
  have hsψ : ∀ u ∈ K, inner ℝ ψ (p - y) ≤ inner ℝ ψ u := by
    intro u hu
    have h3 := h2 (u + y) (mem_tileAt.2 (by simpa using hu))
    rw [map_add, ← hpc] at h3
    rw [hψ, hψ, map_sub]; linarith
  -- the functional is not constant on the tile
  have hsr : inner ℝ ψ (p - y) < inner ℝ ψ (p - x) := by
    obtain ⟨u, hu⟩ := (hX.recenter x).nonempty_interior
    have h3 : f u < f p := hpc ▸ hf1 u hu
    have h4 := hsψ (u - x) (mem_tileAt.1 (interior_subset hu))
    have h5 := hrψ (u - x) (mem_tileAt.1 (interior_subset hu))
    refine lt_of_le_of_ne (hsψ _ hrK) fun h => ?_
    have h6 : inner ℝ ψ (u - x) = inner ℝ ψ (p - x) := le_antisymm h5 (h ▸ h4)
    rw [hψ, hψ, map_sub, map_sub] at h6
    linarith
  have hsnot : p - y ∉ face K ψ := fun h => absurd (h.2 _ hrK) (not_le.2 hsr)
  obtain ⟨β, hβ0, hβ, hψβ, hsβ⟩ := hK.isPolytope.exists_facet hK.nonempty_interior hsK hsnot
  obtain ⟨t, ht⟩ := hK.exists_translate hβ0 hβ
  have hrβ : p - x ∈ face K β := hψβ ⟨hrK, hrψ⟩
  have hsβ' : p - y ∈ face K (-β) := by
    rw [TileBody.mem_face_neg hK.neg]
    refine hψβ ⟨hK.neg _ hsK, fun u hu => ?_⟩
    have := hsψ _ (hK.neg u hu)
    rw [inner_neg_right] at this ⊢
    linarith
  have hβsr : inner ℝ β (p - y) < inner ℝ β (p - x) :=
    lt_of_le_of_ne (hrβ.2 _ hsK) fun h => hsβ (mem_face_of_eq hrβ hsK h)
  -- on the flat of the face, `β` is a positive multiple of `n`
  have hβW : ∀ w ∈ V ⊓ (ℝ ∙ n)ᗮ, inner ℝ β w = 0 := fun w hw =>
    hr.inner_eq_zero (fun g hg => hrβ.2 g hg.1.1) hw
  have hn0 : n ≠ 0 := fun h => by simp [h] at hlt
  have hnn : 0 < inner ℝ n n := real_inner_self_pos.2 hn0
  set l := inner ℝ β n / inner ℝ n n with hl
  have hβV : ∀ v ∈ V, inner ℝ β v = l * inner ℝ n v := by
    intro v hv
    have h3 : v - (inner ℝ n v / inner ℝ n n) • n ∈ V ⊓ (ℝ ∙ n)ᗮ := by
      refine ⟨V.sub_mem hv (V.smul_mem _ hn), ?_⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right, div_mul_cancel₀ _ hnn.ne', sub_self]
    have h4 := hβW _ h3
    rw [inner_sub_right, real_inner_smul_right, sub_eq_zero] at h4
    rw [h4, hl]; ring
  have hβd : ∀ u v, u - v ∈ V →
      inner ℝ β u - inner ℝ β v = l * (inner ℝ n u - inner ℝ n v) := fun u v h => by
    rw [← inner_sub_right, ← inner_sub_right, hβV _ h]
  have hsQ := hs.mem.1
  have hrQ := hr.mem.1
  have hl0 : 0 < l := by
    have h3 := hβd _ _ (hV _ hrQ _ hsQ)
    by_contra hneg
    nlinarith
  have hface1 : ∀ q ∈ face K φ, (q ∈ face (face K φ) n ↔ q ∈ face K β) := by
    intro q hq
    have h3 := hβd _ _ (hV _ hq _ hrQ)
    constructor
    · intro h
      refine mem_face_of_eq hrβ hq.1 ?_
      rw [inner_eq_of_mem_face h hr.mem, sub_self, mul_zero] at h3
      linarith
    · intro h
      refine mem_face_of_eq hr.mem hq ?_
      rw [inner_eq_of_mem_face h hrβ, sub_self] at h3
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3.symm).resolve_left hl0.ne')
  have hface2 : ∀ q ∈ face K φ, (q ∈ face (face K φ) (-n) ↔ q ∈ face K (-β)) := by
    intro q hq
    have h3 := hβd _ _ (hV _ hq _ hsQ)
    constructor
    · intro h
      refine mem_face_of_eq hsβ' hq.1 ?_
      have h4 := inner_eq_of_mem_face h hs.mem
      rw [inner_neg_left, inner_neg_left, neg_inj] at h4 ⊢
      rw [h4, sub_self, mul_zero] at h3
      linarith
    · intro h
      refine mem_face_of_eq hs.mem hq ?_
      have h4 := inner_eq_of_mem_face h hsβ'
      rw [inner_neg_left, inner_neg_left, neg_inj] at h4 ⊢
      rw [h4, sub_self] at h3
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3.symm).resolve_left hl0.ne')
  refine ⟨β, t, hβ0, hβ, ht, le_antisymm ?_ ?_, ?_, ?_⟩
  · have h3 := hsQ.2 _ ((ht _).1 hsβ').1
    rw [inner_add_right] at h3
    linarith
  · have h3 := hrQ.2 _ ((ht (p - x - t)).2 (by rwa [sub_add_cancel])).1
    rw [inner_sub_right] at h3
    linarith
  · ext q
    exact ⟨fun h => ⟨h.1, (hface1 q h.1).1 h⟩, fun h => (hface1 q h.1).2 h.2⟩
  · ext q
    exact ⟨fun h => ⟨h.1, (hface2 q h.1).1 h⟩, fun h => (hface2 q h.1).2 h.2⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- **The dichotomy for opposite facets.** Suppose the face `Q = face K φ` has zero multiplicity
for a single difference of the tiling. Then its opposite facets are equal, or are paired, or have
zero multiplicity separately. -/
theorem dichotomy {K X : Set E} (hK : TileBody K) (hX : IsTranslativeTiling K X)
    {V : Submodule ℝ E} {φ n a : E} (hV : InFlat (face K φ) V) (hn : n ∈ V) (hn0 : n ≠ 0)
    (h0 : ZeroAlong V (mult (face K φ) (diff a (ind X)))) :
    face (face K φ) n = face (face K φ) (-n) ∨ (∃ β t, Paired K φ n β t) ∨
      (ZeroAlong (V ⊓ (ℝ ∙ n)ᗮ) (mult (face (face K φ) n) (diff a (ind X))) ∧
        ZeroAlong (V ⊓ (ℝ ∙ n)ᗮ) (mult (face (face K φ) (-n)) (diff a (ind X)))) := by
  classical
  set Q := face K φ with hQ
  have hQp : IsPolytope Q := hK.isPolytope.face φ
  have hη := hX.locallyFinite
  by_cases hflat : ∀ q ∈ Q, ∀ q' ∈ Q, inner ℝ n q = inner ℝ n q'
  · left
    have h1 : ∀ n', (∀ q ∈ Q, ∀ q' ∈ Q, inner ℝ n' q = inner ℝ n' q') → face Q n' = Q :=
      fun n' h => Subset.antisymm (face_subset _ _) fun q hq => ⟨hq, fun q' hq' => (h q' hq' q hq).le⟩
    rw [h1 n hflat, h1 (-n) fun q hq q' hq' => by
      rw [inner_neg_left, inner_neg_left, hflat q hq q' hq']]
  right
  by_cases hp : ∃ β t, Paired K φ n β t
  · exact Or.inl hp
  right
  push Not at hflat
  obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := hflat
  set W := V ⊓ (ℝ ∙ n)ᗮ
  have hW : InFlat (face Q n) W := hV.face n
  have hW' : InFlat (face Q (-n)) W := by
    have := hV.face (-n)
    rwa [← Set.neg_singleton, Submodule.span_neg] at this
  have hXmem : ∀ x, ind X x ≠ 0 → x ∈ X := fun x hx => by
    by_contra h; exact hx (ind_of_notMem h)
  -- overlapping translates of the two facets are impossible
  have hdisj : ∀ z, ∀ᵐ w : W, mult (face Q n) (ind X) (z + w) = 0 ∨
      mult (face Q (-n)) (ind X) (z + w) = 0 := by
    intro z
    filter_upwards [ae_innerPt (hQp.face n) hW hη z, ae_innerPt (hQp.face (-n)) hW' hη z]
      with w h1 h2
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx1, hx2⟩ := exists_of_mult_ne_zero hcon.1
    obtain ⟨y, hy1, hy2⟩ := exists_of_mult_ne_zero hcon.2
    refine hp (exists_paired hK hX hV hn (hXmem x hx1) (hXmem y hy1) (h1 x hx1 hx2) (h2 y hy1 hy2)
      (lt_of_le_of_ne (hx2.2 _ hy2.1) fun h => hne ?_))
    have h3 := hx2.2
    have h4 := hy2.2
    simp only [inner_neg_left, neg_le_neg_iff] at h4
    have := h3 q₁ hq₁; have := h3 q₂ hq₂; have := h4 q₁ hq₁; have := h4 q₂ hq₂
    linarith
  have hnonneg : ∀ (G : Set E) z, 0 ≤ mult G (ind X) z := by
    intro G z
    refine finsum_nonneg fun x => mul_nonneg ?_ ?_ <;> · unfold ind; split_ifs <;> norm_num
  have hb := (hQp.face n).isCompact.isBounded
  have hb' := (hQp.face (-n)).isCompact.isBounded
  have heq := h0.constAlong.faceEq hQp hV (hη.diff a) n hn hn0
  have key : ∀ z, ∀ᵐ w : W, mult (face Q n) (diff a (ind X)) (z + w) = 0 ∧
      mult (face Q (-n)) (diff a (ind X)) (z + w) = 0 := by
    intro z
    filter_upwards [hdisj z, hdisj (z + a), heq z] with w h1 h2 h3
    rw [add_right_comm] at h2
    have h3 : mult (face Q n) (diff a (ind X)) (z + w) =
      mult (face Q (-n)) (diff a (ind X)) (z + w) := h3
    rw [mult_diff hη hb, mult_diff hη hb'] at h3 ⊢
    have := hnonneg (face Q n) (z + w)
    have := hnonneg (face Q (-n)) (z + w)
    have := hnonneg (face Q n) (z + w + a)
    have := hnonneg (face Q (-n)) (z + w + a)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at h3 ⊢ <;>
      constructor <;> linarith
  exact ⟨fun z => (key z).mono fun _ h => h.1, fun z => (key z).mono fun _ h => h.2⟩

end ErdosRogersStarNumber
