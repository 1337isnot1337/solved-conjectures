module

public import Conjectures.DisjointConvexTilings.TheoremOne
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Corollaries 2, 3 and 4 and Remark 2
-/

@[expose] public section

namespace DisjointConvexTilings

open Set Metric Topology Pointwise Filter

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Near `x` the tiling consists of two tiles separated by a closed hyperplane: some open
neighbourhood `W` of `x` meets exactly two tiles, and the union of the boundaries agrees in `W` with
a closed hyperplane `{y | φ y = c}`, `φ ≠ 0`. -/
def IsFlatPoint (T : Set (Set X)) (x : X) : Prop :=
  ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
    (∃ E ∈ T, ∃ E' ∈ T, E ≠ E' ∧ {C ∈ T | (C ∩ W).Nonempty} = {E, E'}) ∧
    ∃ φ : X →L[ℝ] ℝ, φ ≠ 0 ∧ ∃ c : ℝ, boundarySet T ∩ W = {y | φ y = c} ∩ W

lemma exists_pos_of_ne_zero {φ : X →L[ℝ] ℝ} (hφ : φ ≠ 0) : ∃ v, 0 < φ v := by
  by_contra! h
  refine hφ (ContinuousLinearMap.ext fun v => le_antisymm (h v) ?_)
  have := h (-v)
  rw [map_neg] at this
  simpa using this

lemma exists_small_step {O : Set X} (hO : IsOpen O) {y : X} (hy : y ∈ O) (v : X) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, |a| ≤ ε → y + a • v ∈ O := by
  have hc : Continuous fun a : ℝ => y + a • v := by fun_prop
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 (hO.preimage hc) 0 (by simpa using hy)
  refine ⟨δ / 2, by positivity, fun a ha => h ?_⟩
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
  linarith

namespace IsTiling

variable {T : Set (Set X)} (hT : IsTiling T)
include hT

lemma boundarySet_nonempty : (boundarySet T).Nonempty := by
  obtain ⟨C, hC, C', hC', hne⟩ := hT.nontrivial
  obtain ⟨x, hx⟩ := (hT.body C hC).nonempty_interior
  obtain ⟨y, hy⟩ := (hT.body C' hC').nonempty_interior
  obtain ⟨z, -, hz⟩ := exists_mem_frontier (s := univ) convex_univ.isPreconnected
    (hT.body C hC).isClosed ⟨x, mem_univ _, interior_subset hx⟩
    ⟨y, mem_univ _, fun h => (hT.disjoint_interior hC hC' hne).le_bot ⟨h, hy⟩⟩
  exact ⟨z, mem_iUnion₂.2 ⟨C, hC, hz⟩⟩

lemma notMem_interior {x : X} (hx : x ∈ boundarySet T) {C : Set X} (hC : C ∈ T) :
    x ∉ interior C := by
  intro hxC
  obtain ⟨E, hE, hxE⟩ := mem_iUnion₂.1 hx
  by_cases h : E = C
  · subst h; exact disjoint_interior_frontier.le_bot ⟨hxC, hxE⟩
  · exact (hT.disjoint_interior hE hC h).le_bot
      ⟨(hT.body E hE).isClosed.frontier_subset hxE, hxC⟩

lemma mem_boundarySet {x : X} {E E' : Set X} (hE : E ∈ T) (hE' : E' ∈ T) (hne : E ≠ E')
    (hx : x ∈ E) (hx' : x ∈ E') : x ∈ frontier E :=
  (hT.body E hE).isClosed.frontier_eq ▸
    ⟨hx, fun h => (hT.disjoint_interior hE' hE hne.symm).le_bot ⟨hx', h⟩⟩

/-- Two different tiles are separated by a closed hyperplane, which contains their common points. -/
lemma exists_separation {E E' : Set X} (hE : E ∈ T) (hE' : E' ∈ T) (hne : E ≠ E') :
    ∃ p : (X →L[ℝ] ℝ) × ℝ, p.1 ≠ 0 ∧ ∀ x ∈ E, x ∈ E' → p.1 x = p.2 := by
  have hB := hT.body E hE
  obtain ⟨φ, c, h1, h2⟩ := geometric_hahn_banach_open hB.convex.interior isOpen_interior
    (hT.body E' hE').convex (hT.disjoint_interior hE' hE hne.symm).symm
  refine ⟨(φ, c), ?_, fun x hx hx' => le_antisymm ?_ (h2 x hx')⟩
  · rintro rfl
    obtain ⟨a, ha⟩ := hB.nonempty_interior
    obtain ⟨b, hb⟩ := (hT.body E' hE').nonempty_interior
    have := (h1 a ha).trans_le (h2 b (interior_subset hb))
    simp at this
  · rw [← hB.closure_interior] at hx
    exact closure_minimal (fun y hy => (h1 y hy).le) (isClosed_le φ.continuous continuous_const) hx

/-- Near a regular point the boundary set is covered by finitely many closed hyperplanes. -/
lemma exists_finite_cover {x₀ : X} {r : ℝ}
    (hfin : {C ∈ T | (C ∩ ball x₀ r).Nonempty}.Finite) :
    ∃ P : Finset ((X →L[ℝ] ℝ) × ℝ), (∀ p ∈ P, p.1 ≠ 0) ∧
      ∀ x ∈ boundarySet T ∩ ball x₀ r, ∃ p ∈ P, p.1 x = p.2 := by
  classical
  have hsep : ∀ q : Set X × Set X, ∃ p : (X →L[ℝ] ℝ) × ℝ, q.1 ∈ T → q.2 ∈ T → q.1 ≠ q.2 →
      p.1 ≠ 0 ∧ ∀ x ∈ q.1, x ∈ q.2 → p.1 x = p.2 := by
    intro q
    by_cases h : q.1 ∈ T ∧ q.2 ∈ T ∧ q.1 ≠ q.2
    · obtain ⟨p, hp⟩ := hT.exists_separation h.1 h.2.1 h.2.2
      exact ⟨p, fun _ _ _ => hp⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose sep hs using hsep
  let I := (hfin.toFinset ×ˢ hfin.toFinset).filter fun q => q.1 ≠ q.2
  have hI : ∀ q ∈ I, q.1 ∈ T ∧ q.2 ∈ T ∧ q.1 ≠ q.2 := by
    intro q hq
    simp only [I, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset] at hq
    exact ⟨hq.1.1.1, hq.1.2.1, hq.2⟩
  refine ⟨I.image sep, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact (hs q (hI q hq).1 (hI q hq).2.1 (hI q hq).2.2).1
  · rintro x ⟨hxS, hxr⟩
    obtain ⟨E, hE, hxE⟩ := mem_iUnion₂.1 hxS
    have hxE' : x ∈ E := (hT.body E hE).isClosed.frontier_subset hxE
    -- a second tile contains `x`
    obtain ⟨E', ⟨hE', hE'r⟩, hne, hx'⟩ : ∃ E' ∈ {C ∈ T | (C ∩ ball x₀ r).Nonempty},
        E' ≠ E ∧ x ∈ E' := by
      by_contra! hcon
      have hcl : IsClosed (⋃ C ∈ {C ∈ T | (C ∩ ball x₀ r).Nonempty} \ {E}, C) :=
        (hfin.subset sdiff_subset).isClosed_biUnion fun C hC => (hT.body C hC.1.1).isClosed
      have hsub : ball x₀ r ∩ (⋃ C ∈ {C ∈ T | (C ∩ ball x₀ r).Nonempty} \ {E}, C)ᶜ ⊆ E := by
        rintro y ⟨hy, hy'⟩
        obtain ⟨C, hC, hyC⟩ := hT.exists_mem y
        by_cases h : C = E
        · exact h ▸ hyC
        · exact absurd (mem_iUnion₂.2 ⟨C, ⟨⟨hC, y, hyC, hy⟩, h⟩, hyC⟩) hy'
      refine hT.notMem_interior hxS hE (interior_maximal hsub
        (isOpen_ball.inter hcl.isOpen_compl) ⟨hxr, fun h => ?_⟩)
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 h
      exact hcon C hC.1 hC.2 hxC
    have hq : (E, E') ∈ I := by
      simp only [I, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset]
      exact ⟨⟨⟨hE, x, hxE', hxr⟩, hE', hE'r⟩, hne.symm⟩
    exact ⟨_, Finset.mem_image_of_mem _ hq, (hs _ hE hE' hne.symm).2 x hxE' hx'⟩

omit hT in
/-- Finitely many hyperplanes can be reduced to one by passing to a smaller ball. -/
lemma exists_single_cover (V : Set X) (P : Finset ((X →L[ℝ] ℝ) × ℝ)) :
    ∀ (x₀ : X) (r : ℝ), x₀ ∈ boundarySet T → 0 < r → ball x₀ r ⊆ V → (∀ p ∈ P, p.1 ≠ 0) →
      (∀ x ∈ boundarySet T ∩ ball x₀ r, ∃ p ∈ P, p.1 x = p.2) →
      ∃ x ∈ boundarySet T, ∃ ρ : ℝ, 0 < ρ ∧ ball x ρ ⊆ V ∧ ∃ φ : X →L[ℝ] ℝ, φ ≠ 0 ∧ ∃ c : ℝ,
        ∀ y ∈ boundarySet T ∩ ball x ρ, φ y = c := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro x₀ r hx₀ hr _ _ h
    obtain ⟨p, hp, -⟩ := h x₀ ⟨hx₀, mem_ball_self hr⟩
    simp at hp
  | insert p P _ ih =>
    intro x₀ r hx₀ hr hV hP h
    by_cases hall : ∀ y ∈ boundarySet T ∩ ball x₀ r, p.1 y = p.2
    · exact ⟨x₀, hx₀, r, hr, hV, p.1, hP p (Finset.mem_insert_self _ _), p.2, hall⟩
    · push Not at hall
      obtain ⟨y, ⟨hyS, hyr⟩, hyp⟩ := hall
      have hO : IsOpen (ball x₀ r ∩ {z | p.1 z ≠ p.2}) :=
        isOpen_ball.inter (isOpen_ne_fun p.1.continuous continuous_const)
      obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hO y ⟨hyr, hyp⟩
      refine ih y ρ hyS hρ ((hsub.trans inter_subset_left).trans hV)
        (fun q hq => hP q (Finset.mem_insert_of_mem hq)) fun z hz => ?_
      obtain ⟨q, hq, hqz⟩ := h z ⟨hz.1, (hsub hz.2).1⟩
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact absurd hqz (hsub hz.2).2
      · exact ⟨q, hq, hqz⟩

/-- The local form of Corollary 2, with the common part of the two tiles. It uses only the
conclusion of Theorem 1. -/
lemma exists_flat (hreg : boundarySet T ⊆ closure {x | IsRegularPoint T x}) {V : Set X} (hV : IsOpen V)
    (hSV : (boundarySet T ∩ V).Nonempty) :
    ∃ x ∈ boundarySet T, ∃ ρ : ℝ, 0 < ρ ∧ ball x ρ ⊆ V ∧ ∃ E ∈ T, ∃ E' ∈ T, E ≠ E' ∧
      {C ∈ T | (C ∩ ball x ρ).Nonempty} = {E, E'} ∧ ∃ φ : X →L[ℝ] ℝ, φ ≠ 0 ∧ ∃ c : ℝ,
        boundarySet T ∩ ball x ρ = {y | φ y = c} ∩ ball x ρ ∧
        {y | φ y = c} ∩ ball x ρ ⊆ E ∩ E' := by
  obtain ⟨y₀, hy₀, hy₀V⟩ := hSV
  obtain ⟨x₁, hx₁V, hx₁S, W, hW, hfin⟩ :=
    _root_.mem_closure_iff.1 (hreg hy₀) V hV hy₀V
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 (inter_mem hW (hV.mem_nhds hx₁V))
  obtain ⟨P, hP, hcov⟩ := hT.exists_finite_cover (x₀ := x₁) (r := r)
    (hfin.subset fun C hC => ⟨hC.1, hC.2.mono (inter_subset_inter_right _
      (hrW.trans inter_subset_left))⟩)
  obtain ⟨x, hxS, ρ, hρ, hρV, φ, hφ, c, hφc⟩ :=
    exists_single_cover V P x₁ r hx₁S hr (hrW.trans inter_subset_right) hP hcov
  have hxρ := mem_ball_self (x := x) hρ
  obtain ⟨v, hv⟩ := exists_pos_of_ne_zero hφ
  -- each open half-ball lies in the interior of one tile
  have hhalf : ∀ s : ℝ, s ≠ 0 → ∃ E ∈ T, {y | 0 < s * (φ y - c)} ∩ ball x ρ ⊆ interior E := by
    intro s hs
    have hopen : IsOpen {y | 0 < s * (φ y - c)} :=
      isOpen_lt continuous_const (by fun_prop)
    have hconv : Convex ℝ {y | 0 < s * (φ y - c)} := by
      intro a ha b hb α β hα hβ hαβ
      simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at ha hb ⊢
      have : s * (α * φ a + β * φ b - c) = α * (s * (φ a - c)) + β * (s * (φ b - c)) := by
        linear_combination (s * c) * hαβ
      rw [this]
      rcases hα.eq_or_lt with rfl | hα
      · have : β = 1 := by linarith
        subst this; simpa using hb
      · have := mul_pos hα ha
        have := mul_nonneg hβ hb.le
        linarith
    obtain ⟨ε, hε, hstep⟩ := exists_small_step isOpen_ball hxρ (s • v)
    have hpt : x + (ε • (s • v)) ∈ {y | 0 < s * (φ y - c)} ∩ ball x ρ := by
      refine ⟨?_, hstep ε (abs_of_pos hε).le⟩
      have h1 := hφc x ⟨hxS, hxρ⟩
      have h2 : s * (φ (x + (ε • (s • v))) - c) = ε * φ v * (s * s) := by
        simp only [map_add, map_smul, smul_eq_mul, h1]; ring
      rw [mem_ofPred_eq, h2]
      have := mul_self_pos.2 hs
      positivity
    obtain ⟨E, hE, hmem⟩ := hT.exists_mem (x + (ε • (s • v)))
    refine ⟨E, hE, interior_maximal ?_ (hopen.inter isOpen_ball)⟩
    by_contra hnot
    obtain ⟨y, hy, hyE⟩ := not_subset.1 hnot
    obtain ⟨z, hz, hzf⟩ := exists_mem_frontier (hconv.inter (convex_ball x ρ)).isPreconnected
      (hT.body E hE).isClosed ⟨_, hpt, hmem⟩ ⟨y, hy, hyE⟩
    have := hφc z ⟨mem_iUnion₂.2 ⟨E, hE, hzf⟩, hz.2⟩
    have h1 : 0 < s * (φ z - c) := hz.1
    rw [this] at h1; simp at h1
  obtain ⟨E, hE, hEsub⟩ := hhalf 1 one_ne_zero
  obtain ⟨E', hE', hE'sub⟩ := hhalf (-1) (by norm_num)
  -- the hyperplane is in the closure of both half-balls
  have hclos : ∀ s : ℝ, s ≠ 0 → ∀ F ∈ T, {y | 0 < s * (φ y - c)} ∩ ball x ρ ⊆ interior F →
      {y | φ y = c} ∩ ball x ρ ⊆ F := by
    rintro s hs F hF hsub y ⟨hy, hyρ⟩
    rw [← (hT.body F hF).isClosed.closure_eq, _root_.mem_closure_iff]
    intro O hO hyO
    obtain ⟨ε, hε, hstep⟩ := exists_small_step (hO.inter isOpen_ball) ⟨hyO, hyρ⟩ (s • v)
    have h := hstep ε (abs_of_pos hε).le
    refine ⟨_, h.1, interior_subset (hsub ⟨?_, h.2⟩)⟩
    have h2 : s * (φ (y + (ε • (s • v))) - c) = ε * φ v * (s * s) := by
      simp only [map_add, map_smul, smul_eq_mul, show φ y = c from hy]; ring
    rw [mem_ofPred_eq, h2]
    have := mul_self_pos.2 hs
    positivity
  have hLE := hclos 1 one_ne_zero E hE hEsub
  have hLE' := hclos (-1) (by norm_num) E' hE' hE'sub
  have hne : E ≠ E' := by
    rintro rfl
    refine hT.notMem_interior hxS hE (interior_maximal (fun y hy => ?_) isOpen_ball hxρ)
    rcases lt_trichotomy (φ y) c with h | h | h
    · exact interior_subset (hE'sub ⟨by simp only [mem_ofPred_eq]; linarith, hy⟩)
    · exact hLE ⟨h, hy⟩
    · exact interior_subset (hEsub ⟨by simp only [mem_ofPred_eq]; linarith, hy⟩)
  refine ⟨x, hxS, ρ, hρ, hρV, E, hE, E', hE', hne, ?_, φ, hφ, c, ?_, subset_inter hLE hLE'⟩
  · ext C
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hC, y, hyC, hyρ⟩
      rw [← (hT.body C hC).closure_interior] at hyC
      obtain ⟨z, hzρ, hzC⟩ := _root_.mem_closure_iff.1 hyC _ isOpen_ball hyρ
      obtain ⟨w, hwρ, hwC, hw⟩ : ∃ w ∈ ball x ρ, w ∈ interior C ∧ φ w ≠ c := by
        by_cases h : φ z = c
        · obtain ⟨ε, hε, hstep⟩ :=
            exists_small_step (isOpen_ball.inter isOpen_interior) ⟨hzρ, hzC⟩ v
          have h' := hstep ε (abs_of_pos hε).le
          refine ⟨_, h'.1, h'.2, ?_⟩
          rw [map_add, map_smul, h, smul_eq_mul]
          have := mul_pos hε hv
          linarith
        · exact ⟨z, hzρ, hzC, h⟩
      rcases hw.lt_or_gt with h | h
      · right
        by_contra hCE
        exact (hT.disjoint_interior hC hE' hCE).le_bot ⟨interior_subset hwC,
          hE'sub ⟨by simp only [mem_ofPred_eq]; linarith, hwρ⟩⟩
      · left
        by_contra hCE
        exact (hT.disjoint_interior hC hE hCE).le_bot ⟨interior_subset hwC,
          hEsub ⟨by simp only [mem_ofPred_eq]; linarith, hwρ⟩⟩
    · have hxL : x ∈ {y | φ y = c} ∩ ball x ρ := ⟨hφc x ⟨hxS, hxρ⟩, hxρ⟩
      rintro (rfl | rfl)
      · exact ⟨hE, x, hLE hxL, hxρ⟩
      · exact ⟨hE', x, hLE' hxL, hxρ⟩
  · ext y
    constructor
    · exact fun hy => ⟨hφc y hy, hy.2⟩
    · exact fun hy => ⟨mem_iUnion₂.2 ⟨E, hE,
        hT.mem_boundarySet hE hE' hne (hLE hy) (hLE' hy)⟩, hy.2⟩

end IsTiling

/-- **Corollary 2.** For every tiling of a weakly compactly generated Banach space there is a dense
and relatively open subset `G` of the union of the boundaries near each point of which the tiling
consists of two tiles and the union of the boundaries is a piece of a closed hyperplane. -/
theorem flatPoints_dense [CompleteSpace X] (hX : IsWCG X) {T : Set (Set X)} (hT : IsTiling T) :
    ∃ G ⊆ boundarySet T, boundarySet T ⊆ closure G ∧
      (∃ O, IsOpen O ∧ G = boundarySet T ∩ O) ∧ ∀ x ∈ G, IsFlatPoint T x := by
  refine ⟨{x ∈ boundarySet T | IsFlatPoint T x}, fun x hx => hx.1, fun x hx => ?_,
    ⟨{x | IsFlatPoint T x}, ?_, rfl⟩, fun x hx => hx.2⟩
  · rw [_root_.mem_closure_iff]
    intro V hV hxV
    obtain ⟨y, hyS, ρ, hρ, hρV, E, hE, E', hE', hne, htiles, φ, hφ, c, hS, -⟩ :=
      hT.exists_flat (regularPoints_dense hX hT) hV ⟨x, hx, hxV⟩
    exact ⟨y, hρV (mem_ball_self hρ), hyS, ball y ρ, isOpen_ball, mem_ball_self hρ,
      ⟨E, hE, E', hE', hne, htiles⟩, φ, hφ, c, hS⟩
  · refine isOpen_iff_forall_mem_open.2 ?_
    rintro x ⟨W, hW, hxW, h⟩
    exact ⟨W, fun y hy => ⟨W, hW, hy, h⟩, hW, hxW⟩

/-- In a disjoint tiling of any normed space the conclusion of Theorem 1 fails. -/
theorem IsDisjointTiling.not_regularPoints_dense {T : Set (Set X)} (hT : IsDisjointTiling T) :
    ¬ boundarySet T ⊆ closure {x | IsRegularPoint T x} := by
  intro hreg
  obtain ⟨x, hxS, ρ, hρ, -, E, hE, E', hE', hne, -, φ, -, c, hS, hsub⟩ :=
    hT.toIsTiling.exists_flat hreg isOpen_univ
      (by simpa using hT.toIsTiling.boundarySet_nonempty)
  have hx : x ∈ E ∩ E' := hsub (hS ▸ ⟨hxS, mem_ball_self hρ⟩)
  exact (hT.tiles_disjoint hE hE' hne).le_bot hx

/-- In a disjoint tiling of any normed space the conclusion of Corollary 2 fails. -/
theorem IsDisjointTiling.not_flatPoints_dense {T : Set (Set X)} (hT : IsDisjointTiling T) :
    ¬ ∃ G ⊆ boundarySet T, boundarySet T ⊆ closure G ∧
      (∃ O, IsOpen O ∧ G = boundarySet T ∩ O) ∧ ∀ x ∈ G, IsFlatPoint T x := by
  rintro ⟨G, hG, hd, -, hflat⟩
  refine hT.not_regularPoints_dense (hd.trans (closure_mono fun x hx => ⟨hG hx, ?_⟩))
  obtain ⟨W, hW, hxW, ⟨E, -, E', -, -, h⟩, -⟩ := hflat x hx
  exact ⟨W, hW.mem_nhds hxW, by rw [h]; exact (finite_singleton E').insert E⟩

/-- **Corollary 3.** No weakly compactly generated Banach space has a disjoint tiling. -/
theorem no_disjointTiling [CompleteSpace X] (hX : IsWCG X) (T : Set (Set X)) :
    ¬ IsDisjointTiling T := fun hT =>
  hT.not_regularPoints_dense (regularPoints_dense hX hT.toIsTiling)

/-- Corollary 3 without the vocabulary of tilings: in every covering of a weakly compactly
generated Banach space by at least two closed convex sets with nonempty interior, two different
sets have a common point. -/
theorem exists_common_point [CompleteSpace X] (hX : IsWCG X) (T : Set (Set X))
    (hT : T.Nontrivial) (hconv : ∀ C ∈ T, Convex ℝ C) (hcl : ∀ C ∈ T, IsClosed C)
    (hint : ∀ C ∈ T, (interior C).Nonempty) (hcov : ⋃₀ T = univ) :
    ∃ C ∈ T, ∃ C' ∈ T, C ≠ C' ∧ (C ∩ C').Nonempty := by
  by_contra! h
  have hd : T.PairwiseDisjoint id := fun C hC C' hC' hne =>
    disjoint_iff_inter_eq_empty.2 (h C hC C' hC' hne)
  exact no_disjointTiling hX T ⟨⟨hT, fun C hC => ⟨hconv C hC, hcl C hC, hint C hC⟩, hcov,
    fun C hC C' hC' hne => (hd hC hC' hne).mono interior_subset interior_subset⟩, hd⟩

/-- **Corollary 4.** No weakly compactly generated Banach space of dimension at least two has a
tiling by rotund bodies. -/
theorem no_rotundTiling [CompleteSpace X] (hX : IsWCG X) (hdim : 1 < Module.rank ℝ X)
    {T : Set (Set X)} (hT : IsTiling T) : ¬ ∀ C ∈ T, IsRotund C := by
  intro hrot
  obtain ⟨x, hxS, ρ, hρ, -, E, hE, E', hE', hne, -, φ, -, c, hS, hsub⟩ :=
    hT.exists_flat (regularPoints_dense hX hT) isOpen_univ (by simpa using hT.boundarySet_nonempty)
  obtain ⟨w, hw, hφw⟩ : ∃ w : X, w ≠ 0 ∧ φ w = 0 := by
    by_contra! hcon
    have hinj : Function.Injective φ.toLinearMap := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro m hm
      by_contra h
      exact hcon m h hm
    have := LinearMap.lift_rank_le_of_injective φ.toLinearMap hinj
    simp only [Module.rank_self, Cardinal.lift_one, Cardinal.lift_id']
      at this
    exact absurd hdim (not_lt.2 this)
  obtain ⟨ε, hε, hstep⟩ := exists_small_step isOpen_ball (mem_ball_self (x := x) hρ) w
  have hxL : φ x = c := (hS ▸ (⟨hxS, mem_ball_self hρ⟩ : x ∈ boundarySet T ∩ ball x ρ) :
    x ∈ {y | φ y = c} ∩ ball x ρ).1
  have hseg : segment ℝ x (x + ε • w) ⊆ frontier E := by
    rintro y hy
    rw [segment_eq_image'] at hy
    obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hy
    have hyL : x + θ • (x + ε • w - x) ∈ {y | φ y = c} ∩ ball x ρ := by
      rw [add_sub_cancel_left, smul_smul]
      refine ⟨by simp [hxL, hφw], hstep _ ?_⟩
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    exact hT.mem_boundarySet hE hE' hne (hsub hyL).1 (hsub hyL).2
  have := (hrot E hE).2 _ _ hseg
  rw [left_eq_add, smul_eq_zero] at this
  exact this.elim hε.ne' hw

/-- **Remark 2.** A weakly compactly generated Banach space is not the union of at least two
pairwise disjoint closed balls of positive radius of an equivalent norm. The statement holds for
every continuous seminorm `p`, in particular for every equivalent norm. -/
theorem no_disjoint_seminorm_balls [CompleteSpace X] (hX : IsWCG X) (p : Seminorm ℝ X)
    (hpc : Continuous p) (T : Set (Set X)) (hT : T.Nontrivial)
    (hball : ∀ C ∈ T, ∃ a r, 0 < r ∧ C = p.closedBall a r) (hcov : ⋃₀ T = univ) :
    ¬ T.PairwiseDisjoint id := by
  intro hd
  obtain ⟨C, hC, C', hC', hne, x, hx, hx'⟩ := exists_common_point hX T hT
    (fun C hC => by obtain ⟨a, r, -, rfl⟩ := hball C hC; exact p.convex_closedBall a r)
    (fun C hC => by
      obtain ⟨a, r, -, rfl⟩ := hball C hC
      exact isClosed_le (hpc.comp (continuous_id.sub continuous_const)) continuous_const)
    (fun C hC => by
      obtain ⟨a, r, hr, rfl⟩ := hball C hC
      refine ⟨a, interior_maximal (p.ball_subset_closedBall a r)
        (isOpen_lt (hpc.comp (continuous_id.sub continuous_const)) continuous_const) ?_⟩
      exact p.mem_ball_self hr) hcov
  exact (hd hC hC' hne).le_bot ⟨hx, hx'⟩

end DisjointConvexTilings
