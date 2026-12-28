import Conjectures.ErdosPurdyIsoscelesTriangles.Partition
import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
# Equal distances between regular parts

On a triple of regular parts the equation `dist x y = dist x z` either holds identically or for
at most a small fraction of the triples.  An identity forces the parts of the base points to be
spherical and perpendicular to the part of the apex.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic functions `x ↦ c + ⟪v, x⟫ + s ‖x‖²`, that is, affine functions of the lift. -/
noncomputable def ev : (ℝ × E × ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun f x := f.1 + ⟪f.2.1, x⟫ + f.2.2 * ‖x‖ ^ 2
  map_add' f g := by
    ext x; simp [inner_add_left]; ring
  map_smul' c f := by
    ext x; simp [inner_smul_left]; ring

lemma ev_apply (f : ℝ × E × ℝ) (x : E) : ev f x = f.1 + ⟪f.2.1, x⟫ + f.2.2 * ‖x‖ ^ 2 := rfl

lemma dist_eq_iff_sq {x y z w : E} : dist x y = dist z w ↔ ‖x - y‖ ^ 2 = ‖z - w‖ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).symm

/-- As a function of `y`, equality of distances from `x` is the vanishing of a function `ev f`. -/
lemma exists_ev_base (x z : E) : ∃ f : ℝ × E × ℝ, ∀ y, ev f y = 0 ↔ dist x y = dist x z := by
  refine ⟨(‖x‖ ^ 2 - ‖x - z‖ ^ 2, (-2 : ℝ) • x, 1), fun y => ?_⟩
  rw [ev_apply, dist_eq_iff_sq, @norm_sub_sq_real _ _ _ x y]
  simp only [inner_smul_left]
  constructor <;> intro h <;> simp at h ⊢ <;> linarith

lemma exists_ev_apex (y z : E) : ∃ f : ℝ × E × ℝ, ∀ x, ev f x = 0 ↔ dist x y = dist x z := by
  refine ⟨(‖y‖ ^ 2 - ‖z‖ ^ 2, (2 : ℝ) • (z - y), 0), fun x => ?_⟩
  rw [ev_apply, dist_eq_iff_sq, norm_sub_sq_real, norm_sub_sq_real, inner_smul_left,
    inner_sub_left, real_inner_comm x z, real_inner_comm x y]
  constructor <;> intro h <;> simp at h ⊢ <;> linarith

/-- All points of `X` are equidistant from all points of `Y ∪ Z`, for each point of `X`. -/
def ApexId (X Y Z : Finset E) : Prop := ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, dist x y = dist x z

lemma card_agree {ε : ℝ} (h0 : 0 < ε) {X Y Z : Finset E} (hX : Reg ev ε X) (hY : Reg ev ε Y)
    (hZ : Reg ev ε Z) (h : ¬ ApexId X Y Z) :
    (#{t ∈ X ×ˢ Y ×ˢ Z | dist t.1 t.2.1 = dist t.1 t.2.2} : ℝ) ≤ 3 * ε * (#X * #Y * #Z) := by
  unfold ApexId at h
  push Not at h
  obtain ⟨x0, hx0, y0, hy0, z0, hz0, h⟩ := h
  -- apices for which all base pairs agree
  set G := {x ∈ X | ∀ y ∈ Y, ∀ z ∈ Z, dist x y = dist x z} with hG
  have hGc : (#G : ℝ) ≤ ε * #X := by
    obtain ⟨f, hf⟩ := exists_ev_apex y0 z0
    rcases hX f with h1 | h1
    · exact absurd ((hf x0).1 (h1 x0 hx0)) h
    · refine le_trans ?_ h1
      exact_mod_cast card_le_card fun x hx => by
        rw [hG, mem_filter] at hx
        exact mem_filter.2 ⟨hx.1, (hf x).2 (hx.2 y0 hy0 z0 hz0)⟩
  have hrow : ∀ x ∈ X, x ∉ G →
      (#{p ∈ Y ×ˢ Z | dist x p.1 = dist x p.2} : ℝ) ≤ 2 * ε * (#Y * #Z) := by
    intro x hx hxG
    have hsw : ∀ z ∈ Z, (∀ y ∈ Y, dist x y = dist x z) ∨
        (#{y ∈ Y | dist x y = dist x z} : ℝ) ≤ ε * #Y := by
      intro z _
      obtain ⟨f, hf⟩ := exists_ev_base x z
      rcases hY f with h1 | h1
      · exact Or.inl fun y hy => (hf y).1 (h1 y hy)
      · right
        simpa only [hf] using h1
    -- the exceptional base points
    set K := {z ∈ Z | ∀ y ∈ Y, dist x y = dist x z} with hK
    have hKc : (#K : ℝ) ≤ ε * #Z := by
      by_cases hKe : K.Nonempty
      · obtain ⟨z1, hz1⟩ := hKe
        rw [hK, mem_filter] at hz1
        obtain ⟨f, hf⟩ := exists_ev_base x z1
        rcases hZ f with h1 | h1
        · exfalso
          apply hxG
          rw [hG, mem_filter]
          refine ⟨hx, fun y hy z hz => ?_⟩
          rw [hz1.2 y hy, (hf z).1 (h1 z hz)]
        · refine le_trans ?_ h1
          exact_mod_cast card_le_card fun z hz => by
            rw [hK, mem_filter] at hz
            exact mem_filter.2 ⟨hz.1, (hf z).2 (by rw [← hz.2 y0 hy0, ← hz1.2 y0 hy0])⟩
      · rw [not_nonempty_iff_eq_empty.1 hKe]
        simp only [card_empty, Nat.cast_zero]; positivity
    have e : #{p ∈ Y ×ˢ Z | dist x p.1 = dist x p.2} =
        ∑ z ∈ Z, #{y ∈ Y | dist x y = dist x z} := by
      rw [Finset.card_filter, Finset.sum_product_right]
      exact Finset.sum_congr rfl fun z _ => (Finset.card_filter _ _).symm
    rw [e]
    push_cast
    calc ∑ z ∈ Z, (#{y ∈ Y | dist x y = dist x z} : ℝ)
        ≤ ∑ z ∈ Z, (ε * #Y + if z ∈ K then (#Y : ℝ) else 0) := by
          refine sum_le_sum fun z hz => ?_
          rcases hsw z hz with h1 | h1
          · have : z ∈ K := by rw [hK, mem_filter]; exact ⟨hz, h1⟩
            rw [ite_eq_left this]
            have h2 : (#{y ∈ Y | dist x y = dist x z} : ℝ) ≤ #Y := by
              exact_mod_cast card_filter_le _ _
            have : 0 ≤ ε * (#Y : ℝ) := by positivity
            linarith
          · refine h1.trans (le_add_of_nonneg_right ?_)
            split_ifs <;> positivity
      _ = ε * #Y * #Z + #K * #Y := by
          rw [sum_add_distrib, sum_const, ← sum_filter, sum_const,
            filter_mem_eq_inter, inter_eq_right.2 (filter_subset _ _)]
          simp only [nsmul_eq_mul]; ring
      _ ≤ 2 * ε * (#Y * #Z) := by
          have := mul_le_mul_of_nonneg_right hKc (Nat.cast_nonneg (α := ℝ) #Y)
          linarith
  have e : #{t ∈ X ×ˢ Y ×ˢ Z | dist t.1 t.2.1 = dist t.1 t.2.2} =
      ∑ x ∈ X, #{p ∈ Y ×ˢ Z | dist x p.1 = dist x p.2} := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun z _ => (Finset.card_filter _ _).symm
  rw [e]
  push_cast
  calc ∑ x ∈ X, (#{p ∈ Y ×ˢ Z | dist x p.1 = dist x p.2} : ℝ)
      ≤ ∑ x ∈ X, (2 * ε * (#Y * #Z) + if x ∈ G then (#Y * #Z : ℝ) else 0) := by
        refine sum_le_sum fun x hx => ?_
        by_cases hxG : x ∈ G
        · rw [ite_eq_left hxG]
          have h2 : (#{p ∈ Y ×ˢ Z | dist x p.1 = dist x p.2} : ℝ) ≤ #Y * #Z := by
            have := card_filter_le (Y ×ˢ Z) fun p => dist x p.1 = dist x p.2
            rw [card_product] at this
            exact_mod_cast this
          have : 0 ≤ 2 * ε * (#Y * #Z : ℝ) := by positivity
          linarith
        · rw [ite_eq_right hxG, add_zero]; exact hrow x hx hxG
    _ = 2 * ε * (#Y * #Z) * #X + #G * (#Y * #Z) := by
        rw [sum_add_distrib, sum_const, ← sum_filter, sum_const,
          filter_mem_eq_inter, inter_eq_right.2 (filter_subset _ _)]
        simp only [nsmul_eq_mul]; ring
    _ ≤ 3 * ε * (#X * #Y * #Z) := by
        have := mul_le_mul_of_nonneg_right hGc (by positivity : (0 : ℝ) ≤ #Y * #Z)
        linarith

/-- An identity at one of the three parts. -/
def TripleId (X Y Z : Finset E) : Prop := ApexId X Y Z ∨ ApexId Y X Z ∨ ApexId Z X Y

/-- Some point of an ordered triple is equidistant from the two others. -/
def IsoTriple (t : E × E × E) : Prop :=
  dist t.1 t.2.1 = dist t.1 t.2.2 ∨ dist t.2.1 t.1 = dist t.2.1 t.2.2 ∨
    dist t.2.2 t.1 = dist t.2.2 t.2.1

lemma card_iso_le {ε : ℝ} (h0 : 0 < ε) {X Y Z : Finset E} (hX : Reg ev ε X) (hY : Reg ev ε Y)
    (hZ : Reg ev ε Z) (h : ¬ TripleId X Y Z) :
    (#{t ∈ X ×ˢ Y ×ˢ Z | IsoTriple t} : ℝ) ≤ 9 * ε * (#X * #Y * #Z) := by
  unfold TripleId at h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  have a1 := card_agree h0 hX hY hZ h1
  have a2 := card_agree h0 hY hX hZ h2
  have a3 := card_agree h0 hZ hX hY h3
  have b2 : #{t ∈ X ×ˢ Y ×ˢ Z | dist t.2.1 t.1 = dist t.2.1 t.2.2} ≤
      #{t ∈ Y ×ˢ X ×ˢ Z | dist t.1 t.2.1 = dist t.1 t.2.2} := by
    refine card_le_card_of_injOn (fun t => (t.2.1, t.1, t.2.2)) ?_ ?_
    · rintro ⟨x, y, z⟩ ht
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at ht ⊢
      tauto
    · rintro ⟨x, y, z⟩ - ⟨x', y', z'⟩ - h
      simp only [Prod.mk.injEq] at h ⊢
      tauto
  have b3 : #{t ∈ X ×ˢ Y ×ˢ Z | dist t.2.2 t.1 = dist t.2.2 t.2.1} ≤
      #{t ∈ Z ×ˢ X ×ˢ Y | dist t.1 t.2.1 = dist t.1 t.2.2} := by
    refine card_le_card_of_injOn (fun t => (t.2.2, t.1, t.2.1)) ?_ ?_
    · rintro ⟨x, y, z⟩ ht
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at ht ⊢
      tauto
    · rintro ⟨x, y, z⟩ - ⟨x', y', z'⟩ - h
      simp only [Prod.mk.injEq] at h ⊢
      tauto
  have c : #{t ∈ X ×ˢ Y ×ˢ Z | IsoTriple t} ≤
      #{t ∈ X ×ˢ Y ×ˢ Z | dist t.1 t.2.1 = dist t.1 t.2.2} +
      (#{t ∈ X ×ˢ Y ×ˢ Z | dist t.2.1 t.1 = dist t.2.1 t.2.2} +
      #{t ∈ X ×ˢ Y ×ˢ Z | dist t.2.2 t.1 = dist t.2.2 t.2.1}) := by
    refine le_trans (card_le_card ?_)
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    intro t ht
    obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
    simp only [mem_union, mem_filter, ht1, true_and]
    exact ht2
  have b2' : (#{t ∈ X ×ˢ Y ×ˢ Z | dist t.2.1 t.1 = dist t.2.1 t.2.2} : ℝ) ≤ _ :=
    (Nat.cast_le (α := ℝ)).2 b2
  have b3' : (#{t ∈ X ×ˢ Y ×ˢ Z | dist t.2.2 t.1 = dist t.2.2 t.2.1} : ℝ) ≤ _ :=
    (Nat.cast_le (α := ℝ)).2 b3
  have c' := (Nat.cast_le (α := ℝ)).2 c
  push_cast at c'
  linarith

lemma Tri.isoTriple {b : Prop} {x y z : E} (h : Tri b x y z) : IsoTriple (x, y, z) :=
  (hasEqualSides_iff h.1 h.2.1 h.2.2.1).1 h.2.2.2.1

/-- The number of ordered counted triples is at most the volume of the identity triples of parts,
up to a small error. -/
lemma ordCnt_le {ε κ : ℝ} (h0 : 0 < ε) (b : Prop) {S : Finset E} {Q : Finset (Finset E)}
    (hQ : ∀ X ∈ Q, X ⊆ S ∧ Reg ev ε X) (hd : (Q : Set (Finset E)).PairwiseDisjoint id)
    (hS : (#S : ℝ) ≤ ∑ X ∈ Q, (#X : ℝ) + κ * #S) :
    (ordCnt b S : ℝ) ≤ ∑ t ∈ Q ×ˢ Q ×ˢ Q with TripleId t.1 t.2.1 t.2.2,
      ((#t.1 : ℝ) * #t.2.1 * #t.2.2) + (9 * ε + 3 * κ) * (#S : ℝ) ^ 3 := by
  set U := Q.biUnion id with hU
  have hUS : U ⊆ S := biUnion_subset.2 fun X hX => (hQ X hX).1
  have hUc : (#U : ℝ) = ∑ X ∈ Q, (#X : ℝ) := by
    rw [hU, card_biUnion hd]; push_cast; rfl
  have hR : (#(S \ U) : ℝ) ≤ κ * #S := by
    have : #(S \ U) + #U = #S := card_sdiff_add_card_eq_card hUS
    have : (#(S \ U) : ℝ) + #U = #S := by exact_mod_cast this
    linarith
  have hUle : (#U : ℝ) ≤ #S := by exact_mod_cast card_le_card hUS
  have h1 : {t ∈ S ×ˢ S ×ˢ S | Tri b t.1 t.2.1 t.2.2} ⊆
      ((Q ×ˢ Q ×ˢ Q).biUnion fun t => {s ∈ t.1 ×ˢ t.2.1 ×ˢ t.2.2 | IsoTriple s}) ∪
      ((S \ U) ×ˢ S ×ˢ S ∪ (S ×ˢ (S \ U) ×ˢ S ∪ S ×ˢ S ×ˢ (S \ U))) := by
    rintro ⟨x, y, z⟩ ht
    simp only [mem_filter, mem_product] at ht
    obtain ⟨⟨hx, hy, hz⟩, ht⟩ := ht
    by_cases hx' : x ∈ U
    · by_cases hy' : y ∈ U
      · by_cases hz' : z ∈ U
        · refine mem_union_left _ ?_
          rw [hU, mem_biUnion] at hx' hy' hz'
          obtain ⟨X, hX, hx'⟩ := hx'
          obtain ⟨Y, hY, hy'⟩ := hy'
          obtain ⟨Z, hZ, hz'⟩ := hz'
          refine mem_biUnion.2 ⟨(X, Y, Z), ?_, ?_⟩
          · simp [hX, hY, hZ]
          · simp only [mem_filter, mem_product]
            exact ⟨⟨hx', hy', hz'⟩, ht.isoTriple⟩
        · simp [hx, hy, hz, hz']
      · simp [hx, hy, hz, hy']
    · simp [hx, hy, hz, hx']
  have h2 := card_le_card h1
  have h3 : (ordCnt b S : ℝ) ≤ ∑ t ∈ Q ×ˢ Q ×ˢ Q,
      (#{s ∈ t.1 ×ˢ t.2.1 ×ˢ t.2.2 | IsoTriple s} : ℝ) + 3 * (#(S \ U) * #S * #S) := by
    have a := card_union_le ((Q ×ˢ Q ×ˢ Q).biUnion fun t =>
      {s ∈ t.1 ×ˢ t.2.1 ×ˢ t.2.2 | IsoTriple s})
      ((S \ U) ×ˢ S ×ˢ S ∪ (S ×ˢ (S \ U) ×ˢ S ∪ S ×ˢ S ×ˢ (S \ U)))
    have a1 := card_union_le ((S \ U) ×ˢ S ×ˢ S) (S ×ˢ (S \ U) ×ˢ S ∪ S ×ˢ S ×ˢ (S \ U))
    have a2 := card_union_le (S ×ˢ (S \ U) ×ˢ S) (S ×ˢ S ×ˢ (S \ U))
    have a3 := card_biUnion_le (s := Q ×ˢ Q ×ˢ Q) (t := fun t =>
      {s ∈ t.1 ×ˢ t.2.1 ×ˢ t.2.2 | IsoTriple s})
    simp only [card_product] at a a1 a2
    have a4 : ordCnt b S ≤ ∑ t ∈ Q ×ˢ Q ×ˢ Q, #{s ∈ t.1 ×ˢ t.2.1 ×ˢ t.2.2 | IsoTriple s} +
        3 * (#(S \ U) * #S * #S) := by
      unfold ordCnt
      have : 3 * (#(S \ U) * #S * #S) = #(S \ U) * (#S * #S) + (#S * (#(S \ U) * #S) +
        #S * (#S * #(S \ U))) := by ring
      omega
    exact_mod_cast a4
  have hdiv : ∑ t ∈ Q ×ˢ Q ×ˢ Q, (#{s ∈ t.1 ×ˢ t.2.1 ×ˢ t.2.2 | IsoTriple s} : ℝ) ≤
      ∑ t ∈ Q ×ˢ Q ×ˢ Q with TripleId t.1 t.2.1 t.2.2, ((#t.1 : ℝ) * #t.2.1 * #t.2.2) +
      ∑ t ∈ Q ×ˢ Q ×ˢ Q, 9 * ε * ((#t.1 : ℝ) * #t.2.1 * #t.2.2) := by
    rw [sum_filter, ← sum_add_distrib]
    refine sum_le_sum ?_
    rintro ⟨X, Y, Z⟩ ht
    simp only [mem_product] at ht
    by_cases hid : TripleId X Y Z
    · rw [ite_eq_left hid]
      have : (#{s ∈ X ×ˢ Y ×ˢ Z | IsoTriple s} : ℝ) ≤ #X * #Y * #Z := by
        have := card_filter_le (X ×ˢ Y ×ˢ Z) IsoTriple
        rw [card_product, card_product, ← mul_assoc] at this
        exact_mod_cast this
      have : 0 ≤ 9 * ε * ((#X : ℝ) * #Y * #Z) := by positivity
      linarith
    · rw [ite_eq_right hid, zero_add]
      exact card_iso_le h0 (hQ X ht.1).2 (hQ Y ht.2.1).2 (hQ Z ht.2.2).2 hid
  have hcube : ∑ t ∈ Q ×ˢ Q ×ˢ Q, 9 * ε * ((#t.1 : ℝ) * #t.2.1 * #t.2.2) = 9 * ε * (#U) ^ 3 := by
    rw [← mul_sum, sum_product]
    simp_rw [sum_product, mul_assoc, ← mul_sum, ← sum_mul]
    rw [hUc]; ring
  have hU3 : (#U : ℝ) ^ 3 ≤ (#S : ℝ) ^ 3 := by gcongr
  have hR3 : (#(S \ U) : ℝ) * #S * #S ≤ κ * #S * #S * #S := by gcongr
  have := mul_le_mul_of_nonneg_left hU3 (by positivity : 0 ≤ 9 * ε)
  rw [hcube] at hdiv
  linarith

/-! ### Directions of parts -/

/-- The span of the differences of points of `X`. -/
noncomputable def dir (X : Finset E) : Submodule ℝ E := vectorSpan ℝ (X : Set E)

/-- `X` lies on a sphere. -/
def Sph (X : Finset E) : Prop := ∃ (c : E) (r : ℝ), ∀ x ∈ X, dist x c = r

lemma dir_isOrtho_of {X Y : Finset E}
    (h : ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, ⟪x - x', y - y'⟫ = 0) : dir X ⟂ dir Y := by
  rw [dir, dir, vectorSpan_def, vectorSpan_def, Submodule.isOrtho_span]
  rintro _ ⟨x, hx, x', hx', rfl⟩ _ ⟨y, hy, y', hy', rfl⟩
  exact h x hx x' hx' y hy y' hy'

lemma sub_mem_dir {X : Finset E} {x y : E} (hx : x ∈ X) (hy : y ∈ X) : x - y ∈ dir X :=
  vsub_mem_vectorSpan ℝ (mem_coe.2 hx) (mem_coe.2 hy)

lemma inner_diff_eq_zero {x x' y y' : E} (h : dist x y = dist x y') (h' : dist x' y = dist x' y') :
    ⟪x - x', y - y'⟫ = 0 := by
  rw [dist_eq_iff_sq, norm_sub_sq_real, norm_sub_sq_real] at h h'
  simp only [inner_sub_left, inner_sub_right]
  linarith

lemma ApexId.const_left {X Y Z : Finset E} (h : ApexId X Y Z) (hZ : Z.Nonempty) {x y y' : E}
    (hx : x ∈ X) (hy : y ∈ Y) (hy' : y' ∈ Y) : dist x y = dist x y' := by
  obtain ⟨z, hz⟩ := hZ
  rw [h x hx y hy z hz, h x hx y' hy' z hz]

lemma ApexId.symm {X Y Z : Finset E} (h : ApexId X Y Z) : ApexId X Z Y :=
  fun x hx y hy z hz => (h x hx z hz y hy).symm

lemma ApexId.ortho {X Y Z : Finset E} (h : ApexId X Y Z) (hZ : Z.Nonempty) : dir X ⟂ dir Y :=
  dir_isOrtho_of fun _ hx _ hx' _ hy _ hy' =>
    inner_diff_eq_zero (h.const_left hZ hx hy hy') (h.const_left hZ hx' hy hy')

lemma ApexId.sph {X Y Z : Finset E} (h : ApexId X Y Z) (hX : X.Nonempty) (hZ : Z.Nonempty) :
    Sph Y := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨z, hz⟩ := hZ
  exact ⟨x, dist x z, fun y hy => by rw [dist_comm, h x hx y hy z hz]⟩

variable [FiniteDimensional ℝ E]

lemma one_le_finrank_dir {X : Finset E} (h : 2 ≤ #X) : 1 ≤ Module.finrank ℝ (dir X) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < #X by omega)
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro h0
  have := sub_mem_dir hx hy
  rw [h0, Submodule.mem_bot, sub_eq_zero] at this
  exact hxy this

lemma two_le_finrank_dir {X : Finset E} (h : 3 ≤ #X) (hs : Sph X) :
    2 ≤ Module.finrank ℝ (dir X) := by
  by_contra hlt
  have hc : Collinear ℝ (X : Set E) := by
    rw [collinear_iff_finrank_le_one]
    change Module.finrank ℝ (dir X) ≤ 1
    omega
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 (show 2 < #X by omega)
  obtain ⟨c, r, hcr⟩ := hs
  have hcos : EuclideanGeometry.Cospherical (X : Set E) := ⟨c, r, fun p hp => hcr p hp⟩
  have := hcos.affineIndependent_of_mem_of_ne (mem_coe.2 hx) (mem_coe.2 hy) (mem_coe.2 hz)
    hxy hxz hyz
  rw [affineIndependent_iff_not_collinear_set] at this
  refine this (hc.subset ?_)
  rintro a (rfl | rfl | rfl) <;> assumption

end ErdosPurdyIsoscelesTriangles
