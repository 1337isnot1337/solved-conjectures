import Conjectures.AugmentedChowSimplexMinimum.Polytope
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Supporting functionals of the faces of a polytope
-/

namespace AugmentedChowSimplexMinimum

open Finset Module

set_option linter.unusedSectionVars false

variable {N : ℕ}

lemma map_lift_sub (ψ : Eu N × ℝ →ₗ[ℝ] ℝ) (x y : Eu N) : ψ (x - y, 0) = ψ (x, 1) - ψ (y, 1) := by
  rw [← map_sub]; simp

lemma sum_lift {ι : Type*} (I : Finset ι) (p : ι → Eu N) (w : ι → ℝ) :
    ∑ i ∈ I, w i • lift p i = (∑ i ∈ I, w i • p i, ∑ i ∈ I, w i) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]; rfl
  · rw [Prod.snd_sum]; exact sum_congr rfl fun i _ => mul_one _

/-- Every face is the zero set of an affine function that is nonpositive on the polytope. -/
lemma face_fun (P : Polytope N) (F : Face P) : ∃ ψ : Eu N × ℝ →ₗ[ℝ] ℝ,
    (∀ x ∈ P.carrier, ψ (x, 1) ≤ 0) ∧ ∀ x, x ∈ F.1 ↔ x ∈ P.carrier ∧ ψ (x, 1) = 0 := by
  obtain ⟨s, hs⟩ := P.exists_family
  obtain ⟨I, ⟨ψ, h1, h2⟩, h3⟩ := isF_of_isExposed (fun i : s => i.1) (F := F.1) (by rw [← hs]; exact F.2)
  obtain ⟨h4, h5⟩ := zero_set_eq _ ψ h1 h2
  refine ⟨ψ, fun x hx => h4 x (hs ▸ hx), fun x => ?_⟩
  rw [h3, h5, ← hs]; rfl

/-- The zero set of an affine function that is nonpositive on a face is a face. -/
lemma face_trans (P : Polytope N) (F : Face P) (ψ : Eu N × ℝ →ₗ[ℝ] ℝ) (h : ∀ x ∈ F.1, ψ (x, 1) ≤ 0) :
    ∃ G : Face P, ∀ x, x ∈ G.1 ↔ x ∈ F.1 ∧ ψ (x, 1) = 0 := by
  classical
  obtain ⟨s, hs⟩ := P.exists_family
  obtain ⟨φ, h1, h2⟩ := face_fun P F
  let p : s → Eu N := fun i => i.1
  have hp : ∀ i, p i ∈ P.carrier := fun i => by rw [hs]; exact subset_convexHull ℝ _ ⟨i, rfl⟩
  let M : ℝ := ∑ i, |ψ (lift p i)| * |φ (lift p i)|⁻¹ + 1
  have hM : ∀ i, φ (lift p i) < 0 → ψ (lift p i) + M * φ (lift p i) < 0 := by
    intro i hi
    have h3 : |ψ (lift p i)| * |φ (lift p i)|⁻¹ < M :=
      (single_le_sum (f := fun i => |ψ (lift p i)| * |φ (lift p i)|⁻¹) (fun i _ => by positivity) (mem_univ i)).trans_lt
        (lt_add_one _)
    have h4 : |φ (lift p i)| = -φ (lift p i) := abs_of_neg hi
    rw [← div_eq_mul_inv, div_lt_iff₀ (by rw [h4]; linarith), h4] at h3
    have := le_abs_self (ψ (lift p i))
    linarith
  have h5 : ∀ i, (ψ + M • φ) (lift p i) ≤ 0 ∧
      ((ψ + M • φ) (lift p i) = 0 ↔ φ (lift p i) = 0 ∧ ψ (lift p i) = 0) := by
    intro i
    have e : (ψ + M • φ) (lift p i) = ψ (lift p i) + M * φ (lift p i) := by simp
    rw [e]
    rcases (h1 _ (hp i)).lt_or_eq with h6 | h6
    · have := hM i h6
      exact ⟨this.le, fun h => absurd h this.ne, fun h => absurd h.1 (show φ (lift p i) ≠ 0 from h6.ne)⟩
    · have h7 : φ (lift p i) = 0 := h6
      rw [h7, mul_zero, add_zero]
      exact ⟨h _ ((h2 _).2 ⟨hp i, h6⟩), fun h => ⟨rfl, h⟩, fun h => h.2⟩
  have hI : IsF (lift p) (univ.filter fun i => φ (lift p i) = 0 ∧ ψ (lift p i) = 0) :=
    ⟨ψ + M • φ, fun i => (h5 i).1, fun i => by simp only [mem_filter, mem_univ, true_and]; exact (h5 i).2.symm⟩
  obtain ⟨h6, h7⟩ := zero_set_eq p (I := univ.filter fun i => φ (lift p i) = 0 ∧ ψ (lift p i) = 0) (ψ + M • φ) (fun i => (h5 i).1)
    (fun i => by simpa only [mem_filter, mem_univ, true_and] using (h5 i).2.symm)
  refine ⟨⟨_, hs ▸ isExposed_hull p hI⟩, fun x => ?_⟩
  have h8 : x ∈ convexHull ℝ (p '' ({i | φ (lift p i) = 0 ∧ ψ (lift p i) = 0} : Finset s)) ↔
      x ∈ P.carrier ∧ (ψ + M • φ) (x, 1) = 0 := by rw [h7, hs]; rfl
  change x ∈ convexHull ℝ _ ↔ _
  constructor
  · intro hx
    have h9 : φ (x, 1) = 0 ∧ ψ (x, 1) = 0 := by
      obtain ⟨w, _, h10, h11, rfl⟩ := (mem_hull_image p _ x).1 hx
      have h12 : ((∑ i, w i • p i, 1) : Eu N × ℝ) = ∑ i, w i • lift p i := by rw [sum_lift, h11]
      rw [h12, map_sum, map_sum]
      constructor <;> refine sum_eq_zero fun i _ => ?_
      all_goals
        by_cases hi : φ (lift p i) = 0 ∧ ψ (lift p i) = 0
        · simp [hi.1, hi.2]
        · rw [h10 i (by simpa using hi), zero_smul, map_zero]
    exact ⟨(h2 x).2 ⟨(h8.1 hx).1, h9.1⟩, h9.2⟩
  · rintro ⟨hx, hx'⟩
    obtain ⟨h9, h10⟩ := (h2 x).1 hx
    exact h8.2 ⟨h9, by simp [h10, hx']⟩

lemma face_convex (P : Polytope N) (F : Face P) : Convex ℝ F.1 := by
  obtain ⟨s, hs⟩ := P.exists_family
  obtain ⟨I, _, h3⟩ := isF_of_isExposed (fun i : s => i.1) (F := F.1) (by rw [← hs]; exact F.2)
  rw [h3]; exact convex_convexHull ℝ _

lemma face_inf (P : Polytope N) (F G : Face P) : ∃ H : Face P, ∀ x, x ∈ H.1 ↔ x ∈ F.1 ∧ x ∈ G.1 :=
  ⟨⟨F.1 ∩ G.1, F.2.inter G.2⟩, fun _ => Iff.rfl⟩

/-- Every point of a polytope is in the relative interior of a face. -/
lemma exists_smallest (P : Polytope N) {y : Eu N} (hy : y ∈ P.carrier) : ∃ G : Face P, y ∈ G.1 ∧
    (∀ F : Face P, y ∈ F.1 → G ≤ F) ∧ ∀ v ∈ G.1, ∃ ε > (0 : ℝ), y + ε • (y - v) ∈ G.1 := by
  classical
  obtain ⟨s, hs⟩ := P.exists_family
  let p : s → Eu N := fun i => i.1
  have hy' := hy
  rw [hs] at hy'
  obtain ⟨w, h1, h2, h3⟩ := (mem_hull_range p y).1 hy'
  have h4 : ((y, 1) : Eu N × ℝ) = ∑ i, w i • lift p i := by rw [sum_lift, h2, h3]
  obtain ⟨I, hI, c, h5, h6⟩ := exists_relint (lift_pos p) ⟨w, h1, h4⟩
  have h6' := h6
  rw [sum_lift, Prod.mk.injEq] at h6'
  have h7 : ∑ i ∈ I, c i = 1 := h6'.2.symm
  have h8 : y = ∑ i ∈ I, c i • p i := h6'.1
  have hconv := convex_convexHull ℝ (p '' (I : Set s))
  have hyG : y ∈ convexHull ℝ (p '' (I : Set s)) := by
    rw [h8]
    exact hconv.sum_mem (fun i hi => (h5 i hi).le) h7 fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  refine ⟨⟨_, hs ▸ isExposed_hull p hI⟩, hyG, fun F hF => ?_, fun v hv => ?_⟩
  · obtain ⟨ψ, h9, h10⟩ := face_fun P F
    have h11 := ((h10 y).1 hF).2
    have hpP : ∀ i, p i ∈ P.carrier := fun i => by rw [hs]; exact subset_convexHull ℝ _ ⟨i, rfl⟩
    rw [h6, map_sum] at h11
    have h12 := (sum_eq_zero_iff_of_nonpos fun i hi => by
      rw [map_smul, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos (h5 i hi).le (h9 _ (hpP i))).1 h11
    refine convexHull_min ?_ (face_convex P F)
    rintro _ ⟨i, hi, rfl⟩
    have h13 := h12 i hi
    rw [map_smul, smul_eq_mul] at h13
    exact (h10 _).2 ⟨hpP i, (mul_eq_zero.1 h13).resolve_left (h5 i hi).ne'⟩
  · obtain ⟨b, h9, h10, h11, h12⟩ := (mem_hull_image p I v).1 hv
    rw [← sum_subset (subset_univ I) fun i _ hi => h10 i hi] at h11
    rw [← sum_subset (subset_univ I) fun i _ hi => by rw [h10 i hi, zero_smul]] at h12
    have hne : I.Nonempty := by
      rw [nonempty_iff_ne_empty]; rintro rfl; simp at h7
    obtain ⟨j, hj, hj'⟩ := I.exists_min_image c hne
    refine ⟨c j, h5 j hj, ?_⟩
    have e : y + c j • (y - v) = ∑ i ∈ I, (c i + c j * (c i - b i)) • p i := by
      simp only [add_smul, mul_smul, sub_smul, sum_add_distrib, ← smul_sum, sum_sub_distrib, ← h8, ← h12]
    change _ ∈ convexHull ℝ _
    rw [e]
    have hb : ∀ i ∈ I, b i ≤ 1 := fun i hi => h11 ▸ single_le_sum (fun i _ => h9 i) hi
    refine hconv.sum_mem (fun i hi => ?_) ?_ fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩
    · have h13 := hj' i hi
      have h14 := hb i hi
      have h15 := h5 j hj
      have h16 := (h5 i hi).le
      nlinarith [mul_nonneg h15.le h16, mul_nonneg h15.le (sub_nonneg.2 h14)]
    · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, h7, h11]; ring

/-- The dimension of a face containing `v` is the rank of the vectors `x - v`. -/
lemma frank_of_mem (P : Polytope N) (F : Face P) {v : Eu N} (hv : v ∈ F.1) :
    finrank ℝ (Submodule.span ℝ ((fun x => x - v) '' F.1)) + 1 = frank P F := by
  rw [frank, dimOne, ite_eq_right (Set.Nonempty.ne_empty ⟨v, hv⟩), vectorSpan_eq_span_vsub_set_right ℝ hv]
  rfl

/-- The rank of a face not containing `v` is the rank of the vectors `x - v`. -/
lemma frank_of_notMem (P : Polytope N) (F : Face P) {v : Eu N} (hv : v ∈ P.carrier) (hvF : v ∉ F.1) :
    finrank ℝ (Submodule.span ℝ ((fun x => x - v) '' F.1)) = frank P F := by
  obtain ⟨s, hs⟩ := P.exists_family
  obtain ⟨I, hI, h3⟩ := isF_of_isExposed (fun i : s => i.1) (F := F.1) (by rw [← hs]; exact F.2)
  let p : s → Eu N := fun i => i.1
  obtain ⟨ψ, h1, h2⟩ := face_fun P F
  have hpF : ∀ i ∈ I, p i ∈ F.1 := fun i hi => by rw [h3]; exact subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  have h4 : frank P F = rk (lift p) I := by rw [frank, h3]; exact dimOne_hull p I
  let L : Eu N × ℝ →ₗ[ℝ] Eu N := LinearMap.fst ℝ _ _ - (LinearMap.toSpanSingleton ℝ _ v).comp (LinearMap.snd ℝ _ _)
  have hL : ∀ x t, L (x, t) = x - t • v := fun x t => by simp [L]
  have h5 : Submodule.span ℝ ((fun x => x - v) '' F.1) = Submodule.map L (Submodule.span ℝ (lift p '' I)) := by
    rw [Submodule.map_span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨x, hx, rfl⟩
      rw [h3] at hx
      obtain ⟨w, _, h6, h7, rfl⟩ := (mem_hull_image p I x).1 hx
      have h8 : (∑ i, w i • p i) - v = ∑ i, w i • (p i - v) := by
        simp only [smul_sub, sum_sub_distrib, ← sum_smul, h7, one_smul]
      change (∑ i, w i • p i) - v ∈ _
      rw [h8]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : i ∈ I
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨lift p i, ⟨i, hi, rfl⟩, by rw [lift, hL, one_smul]⟩)
      · rw [h6 i hi, zero_smul]; exact Submodule.zero_mem _
    · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨p i, hpF i hi, by rw [lift, hL, one_smul]⟩
  have h6 : ψ (v, 1) ≠ 0 := fun h => hvF ((h2 v).2 ⟨hv, h⟩)
  have h7 : ∀ y ∈ Submodule.span ℝ (lift p '' I), ψ y = 0 := by
    intro y hy
    refine (Submodule.span_le (p := LinearMap.ker ψ)).2 ?_ hy
    rintro _ ⟨i, hi, rfl⟩
    exact ((h2 _).1 (hpF i hi)).2
  have h8 : Function.Injective (L.domRestrict (Submodule.span ℝ (lift p '' I))) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨x, t⟩, hy⟩ h9
    have h10 : x = t • v := sub_eq_zero.1 ((hL x t).symm.trans h9)
    have h11 : ((x, t) : Eu N × ℝ) = t • (v, 1) := by rw [h10]; simp
    have h12 := h7 _ hy
    rw [h11, map_smul, smul_eq_mul] at h12
    have h13 := (mul_eq_zero.1 h12).resolve_right h6
    ext1; change ((x, t) : Eu N × ℝ) = 0
    rw [h11, h13, zero_smul]
  rw [h5, h4, rk, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj h8

lemma exists_vertex (P : Polytope N) {V : Face P} (hV : frank P V = 1) : ∃ v ∈ P.carrier, V.1 = {v} := by
  have h1 : V.1.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro h
    rw [frank, dimOne, ite_eq_left h] at hV; omega
  obtain ⟨v, hv⟩ := h1
  have h2 := frank_of_mem P V hv
  refine ⟨v, V.2.subset hv, Set.eq_singleton_iff_unique_mem.2 ⟨hv, fun x hx => ?_⟩⟩
  have h3 : finrank ℝ (Submodule.span ℝ ((fun x => x - v) '' V.1)) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at h3
  have h4 : x - v ∈ Submodule.span ℝ ((fun x => x - v) '' V.1) := Submodule.subset_span ⟨x, hx, rfl⟩
  rw [h3, Submodule.mem_bot] at h4
  exact sub_eq_zero.1 h4

lemma isCompact_carrier (P : Polytope N) : IsCompact P.carrier := by
  obtain ⟨s, hs⟩ := P.exists_finset
  rw [hs]; exact s.finite_toSet.isCompact_convexHull ℝ

/-- A ray from `v` through a point of the polytope leaves the polytope in a face that does not contain `v`. -/
lemma exists_exit (P : Polytope N) {v x : Eu N} (hx : x ∈ P.carrier) (hne : x ≠ v) :
    ∃ (G : Face P) (y : Eu N) (s : ℝ), v ∉ G.1 ∧ y ∈ G.1 ∧ 1 ≤ s ∧ y - v = s • (x - v) ∧
      ∀ F : Face P, v ∈ F.1 → x ∈ F.1 → G ≤ F := by
  let g : ℝ → Eu N := fun s => v + s • (x - v)
  have hg : Continuous g := by fun_prop
  have hxv : x - v ≠ 0 := sub_ne_zero.2 hne
  have h1 : IsCompact (g ⁻¹' P.carrier) := by
    have h2 : Topology.IsClosedEmbedding g :=
      (Homeomorph.addLeft v).isClosedEmbedding.comp (isClosedEmbedding_smul_left (𝕜 := ℝ) hxv)
    exact h2.isCompact_preimage (isCompact_carrier P)
  have h2 : (1 : ℝ) ∈ g ⁻¹' P.carrier := by simpa [g] using hx
  obtain ⟨s, hs, hs'⟩ := h1.exists_isMaxOn ⟨1, h2⟩ continuousOn_id
  have h3 : 1 ≤ s := hs' h2
  obtain ⟨G, h4, h5, h6⟩ := exists_smallest P (show g s ∈ P.carrier from hs)
  refine ⟨G, g s, s, fun h => ?_, h4, h3, by simp [g], fun F hvF hxF => h5 F ?_⟩
  · obtain ⟨ε, hε, h7⟩ := h6 v h
    have h8 : g s + ε • (g s - v) = g (s + ε * s) := by simp only [g]; module
    rw [h8] at h7
    have h9 : s + ε * s ≤ s := hs' (G.2.subset h7)
    nlinarith
  · obtain ⟨ψ, h7, h8⟩ := face_fun P F
    refine (h8 _).2 ⟨hs, ?_⟩
    have h9 := map_lift_sub ψ (g s) v
    rw [show g s - v = s • (x - v) by simp [g], show ((s • (x - v), 0) : Eu N × ℝ) = s • (x - v, 0) by simp,
      map_smul, map_lift_sub, ((h8 _).1 hvF).2, ((h8 _).1 hxF).2] at h9
    simpa using h9.symm

end AugmentedChowSimplexMinimum
