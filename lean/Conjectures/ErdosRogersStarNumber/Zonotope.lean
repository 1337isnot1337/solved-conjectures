import Conjectures.ErdosRogersStarNumber.Dilation
import Conjectures.ErdosRogersStarNumber.Translative

/-!
# Zonotopes and tilings by translates of a zonotope

Zonotopes satisfy the weighted multiplicity theorem in every dimension. For a tiling by translates
of a zonotope this gives the lower bound `2 ^ (d + 1) - 1` for every star.
-/

open Set Metric Topology MeasureTheory Filter Pointwise

namespace ErdosRogersStarNumber

section Faces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A zonotope: a finite Minkowski sum of segments. -/
def IsZonotope (Q : Set E) : Prop :=
  ∃ (k : ℕ) (a b : Fin k → E), Q = ∑ i, segment ℝ (a i) (b i)

theorem face_add (A B : Set E) (n : E) : face (A + B) n = face A n + face B n := by
  ext z
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, h⟩
    refine ⟨a, ⟨ha, fun a' ha' => ?_⟩, b, ⟨hb, fun b' hb' => ?_⟩, rfl⟩
    · have := h _ (add_mem_add ha' hb)
      simpa [inner_add_right] using this
    · have := h _ (add_mem_add ha hb')
      simpa [inner_add_right] using this
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨add_mem_add ha.1 hb.1, ?_⟩
    rintro _ ⟨a', ha', b', hb', rfl⟩
    simp only [inner_add_right]
    exact add_le_add (ha.2 _ ha') (hb.2 _ hb')

theorem face_sum {ι : Type*} (s : Finset ι) (S : ι → Set E) (n : E) :
    face (∑ i ∈ s, S i) n = ∑ i ∈ s, face (S i) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext z
    simp only [Finset.sum_empty, face, Set.mem_ofPred_eq, Set.mem_zero, forall_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]⟩⟩
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, face_add, ih]

theorem inner_segment {a b : E} (n : E) (θ : ℝ) :
    inner ℝ n (a + θ • (b - a)) = inner ℝ n a + θ * (inner ℝ n b - inner ℝ n a) := by
  rw [inner_add_right, real_inner_smul_right, inner_sub_right]

/-- A linear form that increases along a segment is maximal only at the end. -/
theorem face_segment_right {a b n : E} (h : inner ℝ n a < inner ℝ n b) :
    face (segment ℝ a b) n = {b} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨right_mem_segment ℝ a b, ?_⟩)
  · rintro q ⟨hq, hq'⟩
    rw [segment_eq_image'] at hq
    obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hq
    have h2 := hq' b (right_mem_segment ℝ a b)
    rw [inner_segment] at h2
    have h3 : θ = 1 := le_antisymm h1 (by nlinarith)
    simp [h3]
  · intro q hq
    rw [segment_eq_image'] at hq
    obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hq
    rw [inner_segment]
    nlinarith

/-- Opposite faces of a segment are translates. -/
theorem face_segment (a b n : E) : ∃ a' b' t : E, face (segment ℝ a b) n = segment ℝ a' b' ∧
    segment ℝ a' b' = face (segment ℝ a b) (-n) + {t} := by
  rcases lt_trichotomy (inner ℝ n a) (inner ℝ n b) with h | h | h
  · refine ⟨b, b, b - a, by rw [face_segment_right h, segment_same], ?_⟩
    rw [segment_symm ℝ a b, face_segment_right (n := -n) (by simpa using h), segment_same, singleton_add_singleton,
      add_sub_cancel]
  · have h1 : ∀ n : E, inner ℝ n a = inner ℝ n b → face (segment ℝ a b) n = segment ℝ a b := by
      intro n h
      refine Subset.antisymm (face_subset _ _) fun q hq => ⟨hq, fun q' hq' => ?_⟩
      rw [segment_eq_image'] at hq hq'
      obtain ⟨θ, _, rfl⟩ := hq
      obtain ⟨θ', _, rfl⟩ := hq'
      rw [inner_segment, inner_segment, h, sub_self, mul_zero, mul_zero]
    exact ⟨a, b, 0, h1 n h, by rw [h1 (-n) (by simpa using h), singleton_zero, add_zero]⟩
  · refine ⟨a, a, a - b, by rw [segment_symm, face_segment_right h, segment_same], ?_⟩
    rw [face_segment_right (n := -n) (by simpa using h), segment_same, singleton_add_singleton, add_sub_cancel]

omit [InnerProductSpace ℝ E] in
theorem mem_iff_of_eq_add {G H : Set E} {t : E} (h : G = H + {t}) (u : E) :
    u ∈ H ↔ u + t ∈ G := by
  rw [h, add_singleton, (add_left_injective t).mem_set_image]

/-- Faces of zonotopes are zonotopes, and opposite faces are translates. -/
theorem IsZonotope.face {Q : Set E} (h : IsZonotope Q) (n : E) :
    IsZonotope (face Q n) ∧ ∃ t, ∀ u, u ∈ face Q (-n) ↔ u + t ∈ face Q n := by
  obtain ⟨k, a, b, rfl⟩ := h
  choose a' b' t h1 h2 using fun i => face_segment (a i) (b i) n
  refine ⟨⟨k, a', b', by rw [face_sum]; exact Finset.sum_congr rfl fun i _ => h1 i⟩, ∑ i, t i,
    mem_iff_of_eq_add ?_⟩
  rw [face_sum, face_sum, Finset.sum_congr rfl fun i _ => (h1 i).trans (h2 i),
    Finset.sum_add_distrib]
  congr 1
  exact (map_sum (Set.singletonAddMonoidHom (α := E)) t Finset.univ).symm

theorem isPolytope_segment (a b : E) : IsPolytope (segment ℝ a b) :=
  ⟨{a, b}, by simp, (convexHull_pair a b).symm⟩

theorem IsPolytope.add {A B : Set E} (hA : IsPolytope A) (hB : IsPolytope B) :
    IsPolytope (A + B) := by
  obtain ⟨s, hs, rfl⟩ := hA
  obtain ⟨t, ht, rfl⟩ := hB
  exact ⟨s + t, hs.add ht, (convexHull_add s t).symm⟩

theorem IsZonotope.isPolytope {Q : Set E} (h : IsZonotope Q) : IsPolytope Q := by
  classical
  obtain ⟨k, a, b, rfl⟩ := h
  refine Finset.sum_induction _ IsPolytope (fun _ _ => IsPolytope.add)
    ⟨{0}, finite_singleton _, by rw [convexHull_singleton]; rfl⟩ fun i _ => isPolytope_segment _ _

/-- Zonotopes are centrally symmetric. -/
theorem IsZonotope.symmetric {Q : Set E} (h : IsZonotope Q) :
    ∃ c : E, ∀ x ∈ Q, (2 : ℝ) • c - x ∈ Q := by
  obtain ⟨k, a, b, rfl⟩ := h
  refine ⟨∑ i, (1 / 2 : ℝ) • (a i + b i), fun x hx => ?_⟩
  rw [Set.mem_finsetSum] at hx ⊢
  obtain ⟨g, hg, rfl⟩ := hx
  refine ⟨fun i => a i + b i - g i, fun {i} hi => ?_, ?_⟩
  · obtain ⟨s, t, hs, ht, hst, hgi⟩ := hg hi
    refine ⟨t, s, ht, hs, by rw [add_comm, hst], ?_⟩
    change _ = a i + b i - g i
    rw [← hgi, eq_sub_iff_add_eq'.2 hst]
    module
  · rw [Finset.sum_sub_distrib, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by module

end Faces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem IsZonotope.dilates {Q : Set E} (h : IsZonotope Q) {V : Submodule ℝ E} (hV : InFlat Q V) :
    Dilates V Q := by
  induction hk : Module.finrank ℝ V using Nat.strong_induction_on generalizing Q V with
  | _ k ih =>
    refine dilates_of_translate h.isPolytope hV fun n hn hn0 => ?_
    obtain ⟨h1, t, ht⟩ := h.face n
    exact ⟨t, ht, ih _ (hk ▸ finrank_inf_lt hn hn0) h1 (hV.face n) rfl⟩

theorem ae_top_iff {P : E → Prop} (z : E) :
    (∀ᵐ v : (⊤ : Submodule ℝ E), P (z + v)) ↔ ∀ᵐ x : E, P x := by
  have h1 : MeasurePreserving (fun v : (⊤ : Submodule ℝ E) => z + (v : E)) :=
    (measurePreserving_add_left volume z).comp
      (LinearIsometryEquiv.ofTop E (⊤ : Submodule ℝ E) rfl).measurePreserving
  have h2 : MeasurableEmbedding fun v : (⊤ : Submodule ℝ E) => z + (v : E) :=
    ((Homeomorph.addLeft z).measurableEmbedding).comp
      (LinearIsometryEquiv.ofTop E (⊤ : Submodule ℝ E) rfl).toHomeomorph.measurableEmbedding
  rw [← h1.map_eq, h2.ae_map_iff]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inFlat_top (Q : Set E) : InFlat Q ⊤ := fun _ _ _ _ => trivial

/-- **Recovering the constant.** A full-dimensional polytope with constant multiplicity `c` whose
dilate satisfies the face equations has constant multiplicity `m ^ d c` after dilation. -/
theorem mult_smul_of_faceEq {Q : Set E} (hQ : IsPolytope Q) (hne : (interior Q).Nonempty)
    {η : E → ℝ} (hη : LocallyFiniteWeight η) {c : ℝ} (h : ∀ᵐ z, mult Q η z = c) {m : ℝ}
    (hm : 0 < m) (hF : FaceEq ⊤ (m • Q) η) :
    ∀ᵐ z, mult (m • Q) η z = m ^ Module.finrank ℝ E * c := by
  obtain ⟨c', hc'⟩ := hF.constAlong (hQ.smul m) (inFlat_top _) hη 0
  obtain ⟨p, hp⟩ := hne
  have h1 := recover hQ.isCompact (inFlat_top Q) hη (interior_subset hp) hm
    ((ae_top_iff (P := fun z => mult Q η z = c) _).2 h) hc'
  have hvol : volume.real {v : (⊤ : Submodule ℝ E) | p + v ∈ Q} ≠ 0 := by
    have hcl : Topology.IsClosedEmbedding fun v : (⊤ : Submodule ℝ E) => p + (v : E) :=
      (Homeomorph.addLeft p).isClosedEmbedding.comp
        (⊤ : Submodule ℝ E).closed_of_finiteDimensional.isClosedEmbedding_subtypeVal
    have h2 : 0 < volume {v : (⊤ : Submodule ℝ E) | p + v ∈ Q} := by
      refine lt_of_lt_of_le (IsOpen.measure_pos volume
        (isOpen_interior.preimage hcl.continuous) ⟨0, ?_⟩)
        (measure_mono fun v hv => interior_subset (s := Q) hv)
      simpa using hp
    exact (ENNReal.toReal_pos h2.ne' (hcl.isCompact_preimage hQ.isCompact).measure_lt_top.ne).ne'
  rw [finrank_top] at h1
  rw [← mul_right_cancel₀ hvol h1]
  exact (ae_top_iff (P := fun z => mult (m • Q) η z = c') 0).1 hc'

/-- **Weighted multiplicity for zonotopes.** Let `Q` be a full-dimensional zonotope and let `η` be
a locally finite real weight. If almost every point has total weight `c` with respect to the
translates of `Q`, then almost every point has total weight `m ^ d c` with respect to the
translates of `m Q`. -/
theorem zonotope_weighted {Q : Set E} (hQ : IsZonotope Q) (hne : (interior Q).Nonempty)
    {η : E → ℝ} (hη : LocallyFiniteWeight η) {c : ℝ} (h : ∀ᵐ z, mult Q η z = c) {m : ℕ}
    (hm : 0 < m) :
    ∀ᵐ z, mult ((m : ℝ) • Q) η z = (m : ℝ) ^ Module.finrank ℝ E * c := by
  have hm0 : (0 : ℝ) < m := by positivity
  have h1 : ConstAlong ⊤ (mult Q η) := fun z =>
    ⟨c, (ae_top_iff (P := fun z => mult Q η z = c) z).2 h⟩
  refine mult_smul_of_faceEq hQ.isPolytope hne hη h hm0
    ((h1.faceEq hQ.isPolytope (inFlat_top _) hη).smul_of_translate hQ.isPolytope hη
      (fun n _ _ => ?_) hm.ne')
  obtain ⟨h1, t, ht⟩ := hQ.face n
  exact ⟨t, ht, h1.dilates ((inFlat_top Q).face n)⟩

section Tiling

variable {K X : Set E}

omit [MeasurableSpace E] [BorelSpace E] in
theorem IsTranslativeTiling.locallyFinite (h : IsTranslativeTiling K X) :
    LocallyFiniteWeight (ind X) := by
  intro R
  refine (h.finite_near 0 R).subset fun x hx => ⟨?_, hx.2⟩
  by_contra hX
  exact hx.1 (ind_of_notMem hX)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For the indicator weight, the multiplicity counts the translates that contain the point. -/
theorem mult_ind (hX : LocallyFiniteWeight (ind X)) {Q : Set E} (hQ : Bornology.IsBounded Q)
    (z : E) (n : ℕ) : mult Q (ind X) z = n ↔ {x ∈ X | z ∈ tileAt Q x}.encard = n := by
  classical
  obtain ⟨T, hT, h⟩ := exists_finset hX hQ ‖z‖
  have hTX : ∀ x ∈ T, x ∈ X := fun x hx => by
    by_contra h'; exact hT x hx (ind_of_notMem h')
  have h1 : {x ∈ X | z ∈ tileAt Q x} = ((T.filter fun x => z - x ∈ Q : Finset E) : Set E) := by
    ext x
    rw [Finset.coe_filter]
    simp only [Set.mem_ofPred_eq, mem_tileAt]
    refine ⟨fun hx => ⟨?_, hx.2⟩, fun hx => ⟨hTX x hx.1, hx.2⟩⟩
    by_contra hxT
    have h2 := h (insert x T) (Finset.subset_insert _ _) z le_rfl
    rw [Finset.sum_insert hxT, h T subset_rfl z le_rfl, ind_of_mem hx.1, ind_of_mem hx.2] at h2
    linarith
  have h2 : mult Q (ind X) z = (T.filter fun x => z - x ∈ Q).card := by
    rw [h T subset_rfl z le_rfl, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [ind_of_mem (hTX x hx), one_mul, ind]
    split_ifs <;> simp
  rw [h1, h2, encard_coe_eq_coe_finsetCard, Nat.cast_inj, Nat.cast_inj]

theorem hasMultiplicity_iff (h : IsTranslativeTiling K X) (m : ℕ) : HasMultiplicity K X m ↔
    ∀ᵐ z, mult ((m : ℝ) • K) (ind X) z = (m : ℝ) ^ Module.finrank ℝ E := by
  refine eventually_congr (Eventually.of_forall fun z => ?_)
  rw [← mult_ind h.locallyFinite (h.isCompact.isBounded.smul₀ _)]
  push_cast; rfl

/-- Almost every point lies in exactly one tile. -/
theorem IsTranslativeTiling.mult_eq_one (h : IsTranslativeTiling K X) :
    ∀ᵐ z, mult K (ind X) z = 1 := by
  have hXc : X.Countable := by
    refine h.locallyFinite.countable.mono fun x hx => ?_
    change ind X x ≠ 0
    rw [ind_of_mem hx]; exact one_ne_zero
  have h1 : ∀ᵐ z : E, ∀ x ∈ X, z - x ∉ frontier K := by
    rw [ae_ball_iff hXc]
    intro x _
    exact (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.1 (h.convex.addHaar_frontier volume))
  filter_upwards [h1] with z hz
  have h2 : ∀ x ∈ X, z ∈ tileAt K x → z ∈ interior (tileAt K x) := by
    intro x hx hzx
    rw [interior_tileAt, mem_tileAt]
    rw [mem_tileAt] at hzx
    by_contra h'
    exact hz x hx ⟨subset_closure hzx, h'⟩
  rw [← Nat.cast_one, mult_ind h.locallyFinite h.isCompact.isBounded, Nat.cast_one, encard_eq_one]
  obtain ⟨x, hx, hzx⟩ := h.cover z
  refine ⟨x, Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 ⟨hx, hzx⟩)⟩
  by_contra hne
  exact Set.disjoint_left.1 (h.disjoint y hy.1 x hx hne) (h2 y hy.1 hy.2) (h2 x hx hzx)

/-- The conclusion of the star theorem for the tile at `x`, in dimension `d`: it meets `s` tiles,
itself included, and `H` of the others in codimension one, with
`H ≤ 2 (2 ^ d - 1)` and `2 ^ (d + 1) - 1 ≤ s`. Equality in either bound holds exactly when every
contact with another tile has codimension one. -/
def ContactBounds (K X : Set E) (x : E) : Prop :=
  ∃ s H : ℕ, (starVectors K X x).encard = s ∧ (hyperneighbors K X x).encard = H ∧
    H ≤ 2 * (2 ^ Module.finrank ℝ E - 1) ∧ 2 ^ (Module.finrank ℝ E + 1) - 1 ≤ s ∧
    (s = 2 ^ (Module.finrank ℝ E + 1) - 1 ↔
      ∀ y ∈ starVectors K X x, y ≠ x → contactDim K x y + 1 = Module.finrank ℝ E) ∧
    (H = 2 * (2 ^ Module.finrank ℝ E - 1) ↔
      ∀ y ∈ starVectors K X x, y ≠ x → contactDim K x y + 1 = Module.finrank ℝ E)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tileAt_comm (K : Set E) (s x : E) : tileAt (tileAt K s) x = tileAt (tileAt K x) s := by
  ext z
  simp only [mem_tileAt]
  rw [sub_right_comm]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tileAt_inter (A B : Set E) (s : E) : tileAt A s ∩ tileAt B s = tileAt (A ∩ B) s := by
  ext z
  simp only [mem_inter_iff, mem_tileAt]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem IsTranslativeTiling.recenter (h : IsTranslativeTiling K X) (s : E) :
    IsTranslativeTiling (tileAt K s) X where
  isCompact := h.isCompact.image (continuous_id.add continuous_const)
  convex := by
    have h1 := h.convex.vadd s
    convert h1 using 1
    ext p; rw [mem_tileAt, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  nonempty_interior := by
    rw [interior_tileAt]; exact h.nonempty_interior.image _
  cover z := by
    obtain ⟨x, hx, hz⟩ := h.cover (z - s)
    refine ⟨x, hx, ?_⟩
    rw [mem_tileAt] at hz
    rwa [mem_tileAt, mem_tileAt, sub_right_comm]
  disjoint x hx y hy hxy := by
    rw [tileAt_comm, tileAt_comm K s y, interior_tileAt _ s, interior_tileAt _ s]
    exact (disjoint_image_iff (add_left_injective s)).2 (h.disjoint x hx y hy hxy)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem starVectors_recenter (K X : Set E) (s x : E) :
    starVectors (tileAt K s) X x = starVectors K X x := by
  ext y
  refine and_congr_right fun _ => ?_
  rw [tileAt_comm, tileAt_comm K s y, tileAt_inter]
  exact image_nonempty

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contactDim_recenter (K : Set E) (s x y : E) :
    contactDim (tileAt K s) x y = contactDim K x y := by
  unfold contactDim
  rw [tileAt_comm, tileAt_comm K s y, tileAt_inter]
  have h1 : tileAt (tileAt K x ∩ tileAt K y) s = s +ᵥ (tileAt K x ∩ tileAt K y) := by
    ext p; rw [mem_tileAt, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  rw [h1, vectorSpan_vadd]

theorem HasMultiplicity.recenter {m : ℕ} (h : HasMultiplicity K X m) (s : E) :
    HasMultiplicity (tileAt K s) X m := by
  have h1 := (measurePreserving_sub_right (volume : Measure E)
    ((m : ℝ) • s)).quasiMeasurePreserving.ae h
  filter_upwards [h1] with z hz
  rw [← hz]
  congr 1
  ext x
  refine and_congr_right fun _ => ?_
  rw [mem_tileAt, mem_tileAt]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, h2⟩
    have h2 : (m : ℝ) • (u + s) = z - x := h2
    exact ⟨u, hu, by change (m : ℝ) • u = _; rw [sub_right_comm, ← h2, smul_add]; abel⟩
  · rintro ⟨u, hu, h2⟩
    have h2 : (m : ℝ) • u = z - (m : ℝ) • s - x := h2
    exact ⟨u + s, ⟨u, hu, rfl⟩, by change (m : ℝ) • (u + s) = _; rw [smul_add, h2]; abel⟩

/-- Multiplicity `2 ^ d` of the doubled tiles gives the contact bounds, for a tile that is
symmetric about any point. -/
theorem ContactBounds.of_multiplicity (h : IsTranslativeTiling K X)
    (hsym : ∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) (h2 : HasMultiplicity K X 2) {x : E}
    (hx : x ∈ X) : ContactBounds K X x := by
  obtain ⟨c, hc⟩ := hsym
  have hsym' : ∀ u ∈ tileAt K (-c), -u ∈ tileAt K (-c) := by
    intro u hu
    rw [mem_tileAt] at hu ⊢
    convert hc _ hu using 1
    module
  have h3 := contacts_of_multiplicity (h.recenter (-c)) hsym' (h2.recenter (-c)) hx
  unfold ContactBounds
  simpa only [hyperneighbors, starVectors_recenter, contactDim_recenter] using h3

/-- **Multiplicity for zonotopal tiles**, in every dimension. -/
theorem zonotope_multiplicity (h : IsTranslativeTiling K X) (hK : IsZonotope K) {m : ℕ}
    (hm : 0 < m) : HasMultiplicity K X m := by
  rw [hasMultiplicity_iff h]
  simpa using zonotope_weighted hK h.nonempty_interior h.locallyFinite h.mult_eq_one hm

/-- **The star bound for zonotopal tiles**, in every dimension. -/
theorem zonotope_contacts (h : IsTranslativeTiling K X) (hK : IsZonotope K) {x : E} (hx : x ∈ X) :
    ContactBounds K X x :=
  .of_multiplicity h hK.symmetric (zonotope_multiplicity h hK two_pos) hx

end Tiling

end ErdosRogersStarNumber
