import Conjectures.AugmentedChowSimplexMinimum.Config
import Conjectures.AugmentedChowSimplexMinimum.PosetMaps
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Convex polytopes and their face posets
-/

namespace AugmentedChowSimplexMinimum

open Finset Module

set_option linter.unusedSectionVars false

/-- Euclidean space. -/
abbrev Eu (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- A nonempty convex polytope in `ℝ ^ N`, not necessarily of full dimension. -/
structure Polytope (N : ℕ) where
  /-- The set of points. -/
  carrier : Set (Eu N)
  nonempty : carrier.Nonempty
  exists_finset : ∃ s : Finset (Eu N), carrier = convexHull ℝ ↑s

/-- The face lattice: the exposed subsets, including the empty set and the whole polytope. -/
abbrev Face {N : ℕ} (P : Polytope N) := {F : Set (Eu N) // IsExposed ℝ P.carrier F}

/-- The dimension of a nonempty set plus one, and `0` for the empty set. -/
noncomputable def dimOne {N : ℕ} (F : Set (Eu N)) : ℕ :=
  open scoped Classical in if F = ∅ then 0 else finrank ℝ (vectorSpan ℝ F) + 1

/-- The dimension of a polytope. -/
noncomputable def Polytope.dim {N : ℕ} (P : Polytope N) : ℕ := finrank ℝ (vectorSpan ℝ P.carrier)

lemma dimOne_carrier {N : ℕ} (P : Polytope N) : dimOne P.carrier = P.dim + 1 := by
  rw [dimOne, ite_eq_right P.nonempty.ne_empty, Polytope.dim]

/-! ### Convex hulls of finite families -/

section family

variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- The points `p i`, placed at height one. -/
def lift (p : ι → Eu N) (i : ι) : Eu N × ℝ := (p i, 1)

lemma lift_pos (p : ι → Eu N) : Pos (lift p) := ⟨LinearMap.snd ℝ _ _, fun _ => one_pos⟩

lemma mem_hull_image (p : ι → Eu N) (I : Finset ι) (x : Eu N) : x ∈ convexHull ℝ (p '' I) ↔
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i ∉ I, w i = 0) ∧ ∑ i, w i = 1 ∧ x = ∑ i, w i • p i := by
  classical
  constructor
  · intro hx
    refine convexHull_min (t := {x | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i ∉ I, w i = 0) ∧ ∑ i, w i = 1 ∧
      x = ∑ i, w i • p i}) ?_ ?_ hx
    · rintro _ ⟨i, hi, rfl⟩
      refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num, fun j hj => ite_eq_right ?_, by simp, by simp⟩
      rintro rfl; exact hj hi
    · rintro _ ⟨w, h1, h2, h3, rfl⟩ _ ⟨v, h4, h5, h6, rfl⟩ a b ha hb hab
      refine ⟨fun i => a * w i + b * v i, fun i => add_nonneg (mul_nonneg ha (h1 i)) (mul_nonneg hb (h4 i)),
        fun i hi => by simp [h2 i hi, h5 i hi], ?_, ?_⟩
      · rw [sum_add_distrib, ← mul_sum, ← mul_sum, h3, h6, mul_one, mul_one, hab]
      · simp only [add_smul, mul_smul, sum_add_distrib, smul_sum]
  · rintro ⟨w, h1, h2, h3, rfl⟩
    rw [← sum_subset (subset_univ I) fun i _ hi => by rw [h2 i hi, zero_smul]]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => h1 i) ?_ fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩
    rw [sum_subset (subset_univ I) fun i _ hi => h2 i hi, h3]

lemma mem_hull_range (p : ι → Eu N) (x : Eu N) : x ∈ convexHull ℝ (Set.range p) ↔
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ x = ∑ i, w i • p i := by
  have := mem_hull_image p univ x
  simpa using this

/-- The part of the hull where a supporting functional vanishes. -/
lemma zero_set_eq (p : ι → Eu N) {I : Finset ι} (φ : Eu N × ℝ →ₗ[ℝ] ℝ) (h1 : ∀ i, φ (lift p i) ≤ 0)
    (h2 : ∀ i, i ∈ I ↔ φ (lift p i) = 0) :
    (∀ x ∈ convexHull ℝ (Set.range p), φ (x, 1) ≤ 0) ∧
      convexHull ℝ (p '' I) = {x ∈ convexHull ℝ (Set.range p) | φ (x, 1) = 0} := by
  have h3 : ∀ w : ι → ℝ, ∑ i, w i = 1 → φ (∑ i, w i • p i, 1) = ∑ i, w i * φ (lift p i) := by
    intro w hw
    have : ((∑ i, w i • p i, 1) : Eu N × ℝ) = ∑ i, w i • lift p i := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; rfl
      · rw [Prod.snd_sum]; simp [lift, hw]
    rw [this, map_sum]; simp
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨w, h4, h5, rfl⟩ := (mem_hull_range p x).1 hx
    rw [h3 w h5]; exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (h4 i) (h1 i)
  · ext x
    rw [mem_hull_image, Set.mem_ofPred_eq, mem_hull_range]
    constructor
    · rintro ⟨w, h4, h5, h6, rfl⟩
      refine ⟨⟨w, h4, h6, rfl⟩, ?_⟩
      rw [h3 w h6]
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ I
      · rw [(h2 i).1 hi, mul_zero]
      · rw [h5 i hi, zero_mul]
    · rintro ⟨⟨w, h4, h6, rfl⟩, h7⟩
      refine ⟨w, h4, fun i hi => ?_, h6, rfl⟩
      rw [h3 w h6] at h7
      have h8 := (sum_eq_zero_iff_of_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (h4 i) (h1 i)).1 h7 i (mem_univ i)
      exact (mul_eq_zero.1 h8).resolve_right fun e => hi ((h2 i).2 e)

/-- The exposed subset belonging to a face of the configuration. -/
lemma isExposed_hull (p : ι → Eu N) {I : Finset ι} (hI : IsF (lift p) I) :
    IsExposed ℝ (convexHull ℝ (Set.range p)) (convexHull ℝ (p '' I)) := by
  obtain ⟨φ, h1, h2⟩ := hI
  obtain ⟨h3, h4⟩ := zero_set_eq p φ h1 h2
  rintro ⟨x₀, hx₀⟩
  rw [h4] at hx₀
  have h5 : ∀ x, φ (x, 1) = φ (x, 0) + φ (0, 1) := fun x => by rw [← map_add]; simp
  refine ⟨LinearMap.toContinuousLinearMap (φ.comp (LinearMap.inl ℝ _ _)), ?_⟩
  rw [h4]
  ext x
  simp only [Set.mem_ofPred_eq, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.inl_apply]
  refine and_congr_right fun hx => ⟨fun h y hy => ?_, fun h => ?_⟩
  · have := h3 y hy; have h6 := h5 x; have h7 := h5 y; linarith
  · have := h3 x hx; have h6 := h5 x; have h7 := h5 x₀; have h8 := h x₀ hx₀.1; have h9 := hx₀.2
    linarith

/-- The set of indices of an exposed subset. -/
lemma isF_of_isExposed (p : ι → Eu N) {F : Set (Eu N)} (hF : IsExposed ℝ (convexHull ℝ (Set.range p)) F) :
    ∃ I : Finset ι, IsF (lift p) I ∧ F = convexHull ℝ (p '' I) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, (lift_pos p).isF_empty, by simp⟩
  obtain ⟨l, hl⟩ := hF hne
  obtain ⟨x₀, hx₀⟩ := hne
  rw [hl] at hx₀
  let φ : Eu N × ℝ →ₗ[ℝ] ℝ := l.toLinearMap.comp (LinearMap.fst ℝ _ _) - l x₀ • LinearMap.snd ℝ _ _
  have hφ : ∀ x, φ (x, 1) = l x - l x₀ := fun x => by simp [φ]
  have h1 : ∀ i, φ (lift p i) ≤ 0 := fun i => by
    rw [lift, hφ]; exact sub_nonpos.2 (hx₀.2 _ (subset_convexHull ℝ _ ⟨i, rfl⟩))
  refine ⟨univ.filter fun i => φ (lift p i) = 0, ⟨φ, h1, by simp⟩, ?_⟩
  rw [(zero_set_eq p φ h1 (by simp)).2, hl]
  ext x
  simp only [Set.mem_ofPred_eq, hφ]
  refine and_congr_right fun hx => ⟨fun h => ?_, fun h y hy => ?_⟩
  · exact sub_eq_zero.2 (le_antisymm (hx₀.2 x hx) (h x₀ hx₀.1))
  · rw [sub_eq_zero.1 h]; exact hx₀.2 y hy

lemma mem_face_iff (p : ι → Eu N) {I : Finset ι} (hI : IsF (lift p) I) (i : ι) :
    p i ∈ convexHull ℝ (p '' I) ↔ i ∈ I := by
  obtain ⟨φ, h1, h2⟩ := hI
  rw [(zero_set_eq p φ h1 h2).2, h2]
  exact ⟨fun h => h.2, fun h => ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, h⟩⟩

lemma hull_le_iff (p : ι → Eu N) {I J : Finset ι} (hJ : IsF (lift p) J) :
    convexHull ℝ (p '' I) ⊆ convexHull ℝ (p '' J) ↔ I ⊆ J :=
  ⟨fun h i hi => (mem_face_iff p hJ i).1 (h (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)),
    fun h => convexHull_mono (Set.image_mono (coe_subset.2 h))⟩

/-- The rank of a face. -/
lemma dimOne_hull (p : ι → Eu N) (I : Finset ι) : dimOne (convexHull ℝ (p '' I)) = rk (lift p) I := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · rw [dimOne, rk, coe_empty, Set.image_empty, Set.image_empty, Submodule.span_empty, finrank_bot]; simp
  have hne : (convexHull ℝ (p '' (I : Set ι))).Nonempty := ⟨_, subset_convexHull ℝ _ ⟨i₀, hi₀, rfl⟩⟩
  rw [dimOne, ite_eq_right hne.ne_empty, rk,
    ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  set S := Submodule.span ℝ (lift p '' I) with hS
  have hi₁ : lift p i₀ ∈ S := Submodule.subset_span ⟨i₀, hi₀, rfl⟩
  have h2 := LinearMap.finrank_range_add_finrank_ker ((LinearMap.snd ℝ (Eu N) ℝ).domRestrict S)
  have h3 : LinearMap.range ((LinearMap.snd ℝ (Eu N) ℝ).domRestrict S) = ⊤ :=
    LinearMap.range_eq_top.2 fun c => ⟨c • ⟨lift p i₀, hi₁⟩, by simp [lift]⟩
  have h4 : finrank ℝ (LinearMap.ker ((LinearMap.snd ℝ (Eu N) ℝ).domRestrict S)) =
      finrank ℝ (vectorSpan ℝ (p '' I)) := by
    have h5 : Submodule.map S.subtype (LinearMap.ker ((LinearMap.snd ℝ (Eu N) ℝ).domRestrict S)) =
        Submodule.map (LinearMap.inl ℝ (Eu N) ℝ) (vectorSpan ℝ (p '' I)) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨⟨y, hy⟩, h, rfl⟩
        have h6 : y.2 = 0 := h
        have h7 : S ≤ (Submodule.map (LinearMap.inl ℝ (Eu N) ℝ) (vectorSpan ℝ (p '' I))) ⊔ Submodule.span ℝ {lift p i₀} := by
          rw [hS, Submodule.span_le]
          rintro _ ⟨i, hi, rfl⟩
          refine Submodule.mem_sup.2 ⟨(p i - p i₀, 0), ⟨p i - p i₀, vsub_mem_vectorSpan ℝ ⟨i, hi, rfl⟩ ⟨i₀, hi₀, rfl⟩, rfl⟩,
            lift p i₀, Submodule.mem_span_singleton_self _, by simp [lift]⟩
        obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, e⟩ := Submodule.mem_sup.1 (h7 hy)
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
        have h8 : c = 0 := by rw [← e] at h6; simpa [lift] using h6
        rw [h8, zero_smul, add_zero] at e
        exact ⟨a, ha, e⟩
      · rw [vectorSpan_eq_span_vsub_set_right ℝ (show p i₀ ∈ p '' (I : Set ι) from ⟨i₀, hi₀, rfl⟩),
          Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
        have h6 : lift p i - lift p i₀ ∈ S := Submodule.sub_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩) hi₁
        exact ⟨⟨_, h6⟩, by simp [lift], by simp [lift]⟩
    rw [← Submodule.finrank_map_subtype_eq, h5]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ LinearMap.inl_injective _)).symm
  rw [h3, finrank_top, finrank_self, h4] at h2
  omega

/-- The face lattice of the convex hull of a finite family is the poset of faces of the family placed
at height one. -/
noncomputable def faceIso (P : Polytope N) (p : ι → Eu N) (hP : P.carrier = convexHull ℝ (Set.range p)) :
    CF (lift p) ≃o Face P where
  toFun I := ⟨convexHull ℝ (p '' I.1), hP ▸ isExposed_hull p I.2⟩
  invFun F := ⟨(isF_of_isExposed p (hP ▸ F.2)).choose, (isF_of_isExposed p (hP ▸ F.2)).choose_spec.1⟩
  left_inv I := by
    have h := (isF_of_isExposed p (isExposed_hull p I.2)).choose_spec
    refine Subtype.ext (Subset.antisymm ?_ ?_)
    · exact (hull_le_iff p I.2).1 h.2.ge
    · exact (hull_le_iff p h.1).1 h.2.le
  right_inv F := Subtype.ext (isF_of_isExposed p (hP ▸ F.2)).choose_spec.2.symm
  map_rel_iff' {I J} := hull_le_iff p J.2

lemma dimOne_faceIso (P : Polytope N) (p : ι → Eu N) (hP : P.carrier = convexHull ℝ (Set.range p)) (I : CF (lift p)) :
    dimOne (faceIso P p hP I).1 = rk (lift p) I.1 := dimOne_hull p I.1

/-- The convex hull of a nonempty finite family. -/
noncomputable def hullP [Nonempty ι] (p : ι → Eu N) : Polytope N where
  carrier := convexHull ℝ (Set.range p)
  nonempty := (Set.range_nonempty p).convexHull
  exists_finset := ⟨(Set.finite_range p).toFinset, by simp⟩

end family

section poly

variable {N : ℕ} (P : Polytope N)

lemma Polytope.exists_family : ∃ (s : Finset (Eu N)), P.carrier = convexHull ℝ (Set.range fun i : s => i.1) := by
  obtain ⟨s, hs⟩ := P.exists_finset
  exact ⟨s, by rw [hs]; simp⟩

instance : Finite (Face P) := by
  obtain ⟨s, hs⟩ := P.exists_family
  exact Finite.of_equiv _ (faceIso P _ hs).toEquiv

noncomputable instance : Fintype (Face P) := Fintype.ofFinite _

noncomputable instance : LocallyFiniteOrder (Face P) := by
  classical exact Fintype.toLocallyFiniteOrder

instance : OrderBot (Face P) where
  bot := ⟨∅, isExposed_empty⟩
  bot_le _ := Set.empty_subset _

instance : OrderTop (Face P) where
  top := ⟨P.carrier, IsExposed.refl _⟩
  le_top F := F.2.subset

/-- The rank function of the face lattice: the dimension plus one. -/
noncomputable def frank (F : Face P) : ℕ := dimOne F.1

@[simp] lemma frank_bot : frank P ⊥ = 0 := by
  show dimOne (∅ : Set (Eu N)) = 0
  simp [dimOne]
lemma frank_top : frank P ⊤ = P.dim + 1 := dimOne_carrier P

/-- The face lattice of a polytope is an **Eulerian poset**. -/
theorem isEulerian_face : IsEulerian (frank P) := by
  obtain ⟨s, hs⟩ := P.exists_family
  let e := (faceIso P _ hs).symm
  refine IsEulerian.of_embed e.toOrderEmbedding (k := 0) (fun F => ?_) (fun _ _ b _ _ => e.surjective b)
    (isEulerian_CF (lift fun i : s => i.1))
  have := dimOne_faceIso P _ hs (e F)
  rw [show faceIso P _ hs (e F) = F from (faceIso P _ hs).apply_symm_apply F] at this
  exact this.symm

lemma face_bot_lt_top : (⊥ : Face P) < ⊤ := by
  refine lt_of_le_of_ne bot_le fun h => P.nonempty.ne_empty ?_
  exact (congrArg Subtype.val h).symm

/-- The `cd`-index of a polytope. -/
noncomputable def cdIndex : CD := cdx (frank P) ⊥ ⊤

end poly

/-! ### Posets with the same order -/

section rank

variable {α β : Type*} [PartialOrder α] [LocallyFiniteOrder α] [OrderBot α]
  [PartialOrder β] [LocallyFiniteOrder β] [OrderBot β]

/-- The rank function is determined by the order. -/
lemma rank_unique {r s : α → ℕ} (hr : IsEulerian r) (hs : IsEulerian s) (h : r ⊥ = s ⊥) (x : α) : r x = s x := by
  have key : ∀ x b : α, b = ⊥ → r x = s x := by
    intro x b hb
    refine Ioo_right_induction (P := fun b x => b = ⊥ → r x = s x) ?_ b x hb
    rintro _ x ih rfl
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ x) with rfl | hx
    · exact h
    obtain ⟨y, hy⟩ := (Ico ⊥ x).exists_maximal ⟨⊥, mem_Ico.2 ⟨le_rfl, hx⟩⟩
    have hyx := (mem_Ico.1 hy.1).2
    have hcov : y ⋖ x := ⟨hyx, fun z h1 h2 => h1.not_ge (hy.2 (mem_Ico.2 ⟨bot_le, h2⟩) h1.le)⟩
    have hy' : r y = s y := by
      rcases eq_or_lt_of_le (bot_le : ⊥ ≤ y) with h1 | h1
      · rw [← h1, h]
      · exact ih y (mem_Ioo.2 ⟨h1, hyx⟩) rfl
    rw [hr.cov _ _ hcov, hs.cov _ _ hcov, hy']
  exact key x ⊥ rfl

lemma isEulerian_iso (e : α ≃o β) {s : β → ℕ} (hs : IsEulerian s) : IsEulerian fun a => s (e a) :=
  IsEulerian.of_embed e.toOrderEmbedding (k := 0) (fun _ => rfl) (fun _ _ b _ _ => e.surjective b) hs

lemma rank_iso (e : α ≃o β) {r : α → ℕ} {s : β → ℕ} (hr : IsEulerian r) (hs : IsEulerian s)
    (h : r ⊥ = 0) (h' : s ⊥ = 0) (x : α) : s (e x) = r x :=
  rank_unique (isEulerian_iso e hs) hr (by rw [map_bot, h, h']) x

/-- Isomorphic Eulerian posets have the same `cd`-index. -/
lemma cdx_iso (e : α ≃o β) {r : α → ℕ} {s : β → ℕ} (hr : IsEulerian r) (hs : IsEulerian s)
    (h : r ⊥ = 0) (h' : s ⊥ = 0) (x z : α) : cdx s (e x) (e z) = cdx r x z :=
  cdx_embed e.toOrderEmbedding (k := 0) (fun a => rank_iso e hr hs h h' a) (fun _ _ b _ _ => e.surjective b) x z

end rank

/-! ### Realising configurations as polytopes -/

section realize

variable {ι : Type*} [Fintype ι] {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

/-- Every pointed configuration is the configuration of a polytope. -/
theorem exists_realize [Nonempty ι] {u : ι → U} (hu : Pos u) :
    ∃ (N : ℕ) (P : Polytope N), Nonempty (CF u ≃o Face P) := by
  obtain ⟨h, hh⟩ := hu
  let T : U ≃ₗ[ℝ] Eu (finrank ℝ U) := LinearEquiv.ofFinrankEq _ _ (by simp)
  let p : ι → Eu (finrank ℝ U) := fun i => (h (u i))⁻¹ • T (u i)
  have h1 : ∀ I : Finset ι, IsF u I ↔ IsF (lift p) I := isF_congr
    (fun φ hφ => ⟨φ.comp (T.symm.toLinearMap.comp (LinearMap.fst ℝ _ _)), fun i => by
      have e : (φ.comp (T.symm.toLinearMap.comp (LinearMap.fst ℝ _ _))) (lift p i) = (h (u i))⁻¹ * φ (u i) := by
        simp [lift, p]
      rw [e]
      exact ⟨mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 (hh i)).le (hφ i), by simp [(hh i).ne']⟩⟩)
    (fun φ hφ => ⟨φ.comp (T.toLinearMap.prod h), fun i => by
      have e : (φ.comp (T.toLinearMap.prod h)) (u i) = h (u i) * φ (lift p i) := by
        rw [← smul_eq_mul, ← map_smul]
        simp only [LinearMap.comp_apply, LinearMap.prod_apply, lift, p]
        congr 1
        refine Prod.ext ?_ ?_
        · simp [smul_smul, mul_inv_cancel₀ (hh i).ne']
        · simp
      rw [e]
      exact ⟨mul_nonpos_of_nonneg_of_nonpos (hh i).le (hφ i), by simp [(hh i).ne']⟩⟩)
  let e1 : CF u ≃o CF (lift p) :=
    { toFun := fun I => ⟨I.1, (h1 _).1 I.2⟩
      invFun := fun I => ⟨I.1, (h1 _).2 I.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨_, hullP p, ⟨e1.trans (faceIso (hullP p) p rfl)⟩⟩

end realize

/-- The quotient polytope `y / x`: every interval of the face lattice of a polytope is isomorphic to
the face lattice of a polytope. -/
theorem exists_quotient {N : ℕ} (P : Polytope N) {x y : Face P} (hxy : x < y) :
    ∃ (M : ℕ) (Q : Polytope M) (f : Face Q ↪o Face P), (∀ F, F ∈ Set.range f ↔ x ≤ F ∧ F ≤ y) ∧
      f ⊥ = x ∧ f ⊤ = y ∧ ∀ F, frank P (f F) = frank Q F + frank P x := by
  classical
  obtain ⟨s, hs⟩ := P.exists_family
  let e := faceIso P _ hs
  let u := lift fun i : s => i.1
  let I := e.symm x
  let J := e.symm y
  have hIJ : I < J := e.symm.lt_iff_lt.2 hxy
  obtain ⟨j, hj, hjI⟩ := exists_of_ssubset (show I.1 ⊂ J.1 from hIJ)
  have : Nonempty {i // i ∈ J.1 \ I.1} := ⟨⟨j, mem_sdiff.2 ⟨hj, hjI⟩⟩⟩
  obtain ⟨M, Q, ⟨e2⟩⟩ := exists_realize (quo_pos (J := J.1) I.2)
  let f : Face Q ↪o Face P := e2.symm.toOrderEmbedding.trans ((quoEmb I J hIJ.le).trans e.toOrderEmbedding)
  have hf : ∀ F, F ∈ Set.range f ↔ x ≤ F ∧ F ≤ y := by
    intro F
    have h1 := quoEmb_range I J hIJ.le (e.symm F)
    rw [e.symm.le_iff_le, e.symm.le_iff_le] at h1
    rw [← h1]
    constructor
    · rintro ⟨G, rfl⟩; exact ⟨e2.symm G, (e.symm_apply_apply _).symm⟩
    · rintro ⟨G, hG⟩; exact ⟨e2 G, by
        change e (quoEmb I J hIJ.le (e2.symm (e2 G))) = F
        rw [e2.symm_apply_apply, hG, e.apply_symm_apply]⟩
  have h1 : f ⊥ = x := by
    obtain ⟨G, hG⟩ := (hf x).2 ⟨le_rfl, hxy.le⟩
    exact le_antisymm (hG ▸ f.le_iff_le.2 bot_le) ((hf _).1 ⟨⊥, rfl⟩).1
  have h2 : f ⊤ = y := by
    obtain ⟨G, hG⟩ := (hf y).2 ⟨hxy.le, le_rfl⟩
    exact le_antisymm ((hf _).1 ⟨⊤, rfl⟩).2 (hG ▸ f.le_iff_le.2 le_top)
  refine ⟨M, Q, f, hf, h1, h2, fun F => ?_⟩
  have hE := isEulerian_face P
  have h3 : ∀ F, frank P x ≤ frank P (f F) := fun F => hE.mono.monotone ((hf _).1 ⟨F, rfl⟩).1
  have h4 : IsEulerian fun F => frank P (f F) - frank P x :=
    IsEulerian.of_embed f (k := frank P x) (fun F => by have := h3 F; omega)
      (fun a b c h1 h2 => (hf c).2 ⟨((hf _).1 ⟨a, rfl⟩).1.trans h1, h2.trans ((hf _).1 ⟨b, rfl⟩).2⟩) hE
  have h5 := rank_unique h4 (isEulerian_face Q) (by simp [h1]) F
  have := h3 F
  omega

/-- The `cd`-index of an interval is the `cd`-index of the quotient polytope. -/
lemma cdx_quotient {N : ℕ} (P : Polytope N) {x y : Face P} (hxy : x < y) :
    ∃ (M : ℕ) (Q : Polytope M), cdx (frank P) x y = cdIndex Q ∧ Q.dim + 1 + frank P x = frank P y := by
  obtain ⟨M, Q, f, hf, h1, h2, h3⟩ := exists_quotient P hxy
  refine ⟨M, Q, ?_, ?_⟩
  · rw [cdIndex, ← cdx_embed f h3 (fun a b c h4 h5 => (hf c).2 ⟨((hf _).1 ⟨a, rfl⟩).1.trans h4.le,
      h5.le.trans ((hf _).1 ⟨b, rfl⟩).2⟩), h1, h2]
  · rw [← frank_top, ← h3, h2]

end AugmentedChowSimplexMinimum
