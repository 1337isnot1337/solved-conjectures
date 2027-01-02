import Conjectures.AugmentedChowSimplexMinimum.Polar

/-!
# The faces of a polytope seen from a point

Let `P` be a polytope and let `p` be a point of its affine hull that is on no hyperplane of a facet. The
facets are divided into two classes, according to the side of their hyperplane on which `p` lies. This file
shows that the faces that are contained in facets of both classes, together with a greatest element, are the
faces of a polytope, and computes the Euler characteristic of the faces that are in no facet of a given class.
-/

namespace AugmentedChowSimplexMinimum

open Finset Module Filter Topology

variable {N : ℕ}

/-- The face `x` is contained in a facet `F` for which `a F (p - q) - 1` has the sign of `σ`. -/
def Side {P : Polytope N} (a : {F : Face P // F ⋖ ⊤} → Eu N →ₗ[ℝ] ℝ) (q p : Eu N) (σ : ℝ) (x : Face P) : Prop :=
  ∃ F, x ≤ F.1 ∧ 0 < σ * (a F (p - q) - 1)

section side

variable (P : Polytope N) {q : Eu N} (hq : q ∈ P.carrier) (hq' : ∀ F : Face P, q ∈ F.1 → F = ⊤)
  {a : {F : Face P // F ⋖ ⊤} → Eu N →ₗ[ℝ] ℝ}
  (ha : ∀ F, ∀ x ∈ P.carrier, a F (x - q) ≤ 1 ∧ (a F (x - q) = 1 ↔ x ∈ F.1.1))

lemma Side.mono {a : {F : Face P // F ⋖ ⊤} → Eu N →ₗ[ℝ] ℝ} {q p : Eu N} {σ : ℝ} {x y : Face P} (hxy : x ≤ y)
    (h : Side a q p σ y) : Side a q p σ x := by
  obtain ⟨F, h1, h2⟩ := h; exact ⟨F, hxy.trans h1, h2⟩

lemma Side.ne_top {a : {F : Face P // F ⋖ ⊤} → Eu N →ₗ[ℝ] ℝ} {q p : Eu N} {σ : ℝ} {x : Face P}
    (h : Side a q p σ x) : x < ⊤ := by
  obtain ⟨F, h1, _⟩ := h; exact h1.trans_lt F.2.lt

include hq hq' ha

/-- A point that satisfies the inequalities of the facets is in the polytope. -/
lemma mem_of_facets {y : Eu N} (hy : y - q ∈ vectorSpan ℝ P.carrier) (h : ∀ F, a F (y - q) ≤ 1) : y ∈ P.carrier := by
  by_cases h0 : y - q = 0
  · rw [sub_eq_zero.1 h0]; exact hq
  · obtain ⟨F, _, h1⟩ := exists_facet_dir P hq hq' ha hy h0
    have := h1 (h F)
    rwa [add_sub_cancel] at this

variable {p : Eu N} (hp : p - q ∈ vectorSpan ℝ P.carrier)
include hp

/-- From a relative interior point of a face `x` one can move towards `p` or away from `p` inside the polytope, if all facets
that contain `x` allow this. -/
lemma exists_move {x : Face P} (hx : x ≠ ⊥) (hxt : x ≠ ⊤) {τ : ℝ} (h : ∀ F, x ≤ F.1 → τ * (a F (p - q) - 1) < 0) :
    ∃ g ∈ x.1, ∃ ε > (0 : ℝ), g + (ε * τ) • (p - g) ∈ P.carrier ∧ g + (ε * τ) • (p - g) ∉ x.1 := by
  obtain ⟨g, h1, h2⟩ := exists_relint_face P hx
  have hgP := x.2.subset h1
  have hval : ∀ (ε : ℝ) F, a F (g + (ε * τ) • (p - g) - q) =
      a F (g - q) + ε * (τ * (a F (p - q) - a F (g - q))) := fun ε F => by
    rw [show g + (ε * τ) • (p - g) - q = (g - q) + (ε * τ) • ((p - q) - (g - q)) by module, map_add, map_smul,
      map_sub (a F) (p - q) (g - q), smul_eq_mul]; ring
  have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ F, a F (g - q) + ε * (τ * (a F (p - q) - a F (g - q))) ≤ 1 := by
    refine eventually_all.2 fun F => ?_
    by_cases h4 : g ∈ F.1.1
    · have h5 := h F (h2 _ h4)
      rw [((ha F g hgP).2).2 h4]
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have := mul_neg_of_pos_of_neg (show (0 : ℝ) < ε from hε) h5
      linarith
    · have h5 : 0 < 1 - a F (g - q) := sub_pos.2 (lt_of_le_of_ne (ha F g hgP).1 fun h9 => h4 (((ha F g hgP).2).1 h9))
      exact (eventually_pos (β := -(τ * (a F (p - q) - a F (g - q)))) h5).mono fun ε h9 => by linarith
  obtain ⟨ε, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
  refine ⟨g, h1, ε, h5, ?_, fun h6 => ?_⟩
  · refine mem_of_facets P hq hq' ha ?_ fun F => by rw [hval]; exact h4 F
    rw [show g + (ε * τ) • (p - g) - q = (g - q) + (ε * τ) • ((p - q) - (g - q)) by module]
    have h7 : g - q ∈ vectorSpan ℝ P.carrier := vsub_mem_vectorSpan ℝ hgP hq
    exact Submodule.add_mem _ h7 (Submodule.smul_mem _ _ (Submodule.sub_mem _ hp h7))
  · obtain ⟨F, h7, h8⟩ := exists_coatom_le (lt_of_le_of_ne le_top hxt)
    have h9 := ((ha ⟨F, h7⟩ _ (x.2.subset h6)).2).2 (h8 h6)
    rw [hval, ((ha ⟨F, h7⟩ g hgP).2).2 (h8 h1)] at h9
    have h10 := mul_neg_of_pos_of_neg (show (0 : ℝ) < ε from h5) (h ⟨F, h7⟩ h8)
    linarith

variable (hne : ∀ F, a F (p - q) ≠ 1)
include hne

/-- The sign of a supporting function of a face at the point `p`. -/
lemma side_of_support {σ : ℝ} (hσ : σ ≠ 0) {x : Face P} (hxt : x ≠ ⊤) {φ : Eu N × ℝ →ₗ[ℝ] ℝ}
    (h1 : ∀ y ∈ P.carrier, φ (y, 1) ≤ 0) (h2 : ∀ y ∈ P.carrier, φ (y, 1) = 0 ↔ y ∈ x.1) (h : σ * φ (p, 1) ≤ 0) :
    Side a q p (-σ) x := by
  by_contra hcon
  have h3 : ∀ F, x ≤ F.1 → 0 < σ * (a F (p - q) - 1) := fun F hF => by
    have h4 : ¬ 0 < -σ * (a F (p - q) - 1) := fun h5 => hcon ⟨F, hF, h5⟩
    have h5 : σ * (a F (p - q) - 1) ≠ 0 := mul_ne_zero hσ (sub_ne_zero.2 (hne F))
    exact lt_of_le_of_ne (by linarith) h5.symm
  obtain ⟨F₀, h4, h5⟩ := exists_coatom_le (lt_of_le_of_ne le_top hxt)
  by_cases hx : x = ⊥
  · subst hx
    have h6 : ∀ y ∈ P.carrier, φ (y, 1) < 0 := fun y hy => lt_of_le_of_ne (h1 y hy) fun h => ((h2 y hy).1 h).elim
    rcases lt_or_gt_of_ne hσ with hσ' | hσ'
    · have h7 : p ∈ P.carrier := mem_of_facets P hq hq' ha hp fun F => by
        have := h3 F bot_le
        by_contra h8
        push Not at h8
        have := mul_neg_of_neg_of_pos hσ' (sub_pos.2 h8)
        linarith
      have := mul_pos_of_neg_of_neg hσ' (h6 p h7)
      linarith
    · have h7 : ∀ F, 1 < a F (p - q) := fun F => by
        have := (mul_pos_iff_of_pos_left hσ').1 (h3 F bot_le); linarith
      have h8 : -(p - q) ≠ 0 := fun h => by
        have h9 := h7 ⟨F₀, h4⟩
        rw [neg_eq_zero.1 h, map_zero] at h9; linarith
      obtain ⟨F, h9, _⟩ := exists_facet_dir P hq hq' ha (Submodule.neg_mem _ hp) h8
      rw [map_neg] at h9
      have := h7 F
      linarith
  · obtain ⟨g, h6, ε, h7, h8, h9⟩ := exists_move P hq hq' ha hp hx hxt (τ := -σ) fun F hF => by
      have := h3 F hF; linarith
    refine h9 ((h2 _ h8).1 (le_antisymm (h1 _ h8) ?_))
    have h10 : ((g + (ε * -σ) • (p - g), 1) : Eu N × ℝ) = (1 - ε * -σ) • (g, 1) + (ε * -σ) • (p, 1) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst]; module
      · simp
    rw [h10, map_add, map_smul, map_smul, (h2 g (x.2.subset h6)).2 h6, smul_zero, zero_add, smul_eq_mul]
    have := mul_nonpos_of_nonneg_of_nonpos h7.le h
    linarith

omit hp hne in
/-- Supporting functions of a face, with a variable value at the point `p`. -/
lemma exists_support (x : Face P) : ∃ c₀ : ℝ, ∀ F, x ≤ F.1 → ∀ t : ℝ, 0 ≤ t → ∃ φ : Eu N × ℝ →ₗ[ℝ] ℝ,
    (∀ y ∈ P.carrier, φ (y, 1) ≤ 0) ∧ (∀ y ∈ P.carrier, φ (y, 1) = 0 ↔ y ∈ x.1) ∧
      φ (p, 1) = c₀ + t * (a F (p - q) - 1) := by
  classical
  let A : {F : Face P // F ⋖ ⊤} → Eu N × ℝ →ₗ[ℝ] ℝ := fun F =>
    (a F).comp (LinearMap.fst ℝ _ _) - (1 + a F q) • LinearMap.snd ℝ _ _
  have hA : ∀ F y, A F (y, 1) = a F (y - q) - 1 := fun F y => by simp [A]; ring
  let φ₀ := ∑ F with x ≤ F.1, A F
  have h0 : ∀ y ∈ P.carrier, φ₀ (y, 1) ≤ 0 := fun y hy => by
    rw [LinearMap.sum_apply]
    exact sum_nonpos fun F _ => by rw [hA]; exact sub_nonpos.2 (ha F y hy).1
  refine ⟨φ₀ (p, 1), fun F hF t ht => ⟨φ₀ + t • A F, fun y hy => ?_, fun y hy => ?_, ?_⟩⟩
  · have h1 := h0 y hy
    have h2 := mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.2 (ha F y hy).1)
    rw [LinearMap.add_apply, LinearMap.smul_apply, hA, smul_eq_mul]; linarith
  · rw [LinearMap.add_apply, LinearMap.smul_apply, hA, smul_eq_mul]
    have h2 := mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.2 (ha F y hy).1)
    constructor
    · intro h
      have h1 : φ₀ (y, 1) = 0 := le_antisymm (h0 y hy) (by linarith)
      rw [LinearMap.sum_apply, sum_eq_zero_iff_of_nonpos fun F _ => by
        rw [hA]; exact sub_nonpos.2 (ha F y hy).1] at h1
      obtain ⟨G, h3, h4, _⟩ := exists_smallest P hy
      refine le_of_facets P hq hq' ha (G := G) (G' := x) (fun F' hF' hx => h4 F' ?_) h3
      have h5 := h1 ⟨F', hF'⟩ (mem_filter.2 ⟨mem_univ _, hx⟩)
      rw [hA, sub_eq_zero] at h5
      exact ((ha ⟨F', hF'⟩ y hy).2).1 h5
    · intro h
      have h3 : ∀ F', x ≤ F'.1 → a F' (y - q) - 1 = 0 := fun F' hF' => sub_eq_zero.2 (((ha F' y hy).2).2 (hF' h))
      rw [h3 F hF, mul_zero, add_zero, LinearMap.sum_apply]
      exact sum_eq_zero fun F' hF' => by rw [hA]; exact h3 F' (mem_filter.1 hF').2
  · rw [LinearMap.add_apply, LinearMap.smul_apply, hA, smul_eq_mul]

omit hp hne in
lemma support_of_side {σ : ℝ} {x : Face P} (h : Side a q p (-σ) x) : ∃ φ : Eu N × ℝ →ₗ[ℝ] ℝ,
    (∀ y ∈ P.carrier, φ (y, 1) ≤ 0) ∧ (∀ y ∈ P.carrier, φ (y, 1) = 0 ↔ y ∈ x.1) ∧ σ * φ (p, 1) < 0 := by
  obtain ⟨c₀, h1⟩ := exists_support (p := p) P hq hq' ha x
  obtain ⟨F, h2, h3⟩ := h
  set b := a F (p - q) - 1 with hb
  have hb0 : 0 < -(σ * b) := by linarith
  obtain ⟨φ, h4, h5, h6⟩ := h1 F h2 ((|σ * c₀| + 1) / (-(σ * b))) (by positivity)
  refine ⟨φ, h4, h5, ?_⟩
  have h7 := div_mul_cancel₀ (|σ * c₀| + 1) hb0.ne'
  rw [h6, mul_add, ← hb, show σ * ((|σ * c₀| + 1) / (-(σ * b)) * b) = -((|σ * c₀| + 1) / (-(σ * b)) * (-(σ * b))) by ring, h7]
  have := le_abs_self (σ * c₀)
  linarith

omit hp hne in
lemma support_of_both {σ : ℝ} {x : Face P} (h : Side a q p σ x) (h' : Side a q p (-σ) x) : ∃ φ : Eu N × ℝ →ₗ[ℝ] ℝ,
    (∀ y ∈ P.carrier, φ (y, 1) ≤ 0) ∧ (∀ y ∈ P.carrier, φ (y, 1) = 0 ↔ y ∈ x.1) ∧ φ (p, 1) = 0 := by
  obtain ⟨c₀, h1⟩ := exists_support (p := p) P hq hq' ha x
  have key : ∀ F, x ≤ F.1 → a F (p - q) - 1 ≠ 0 → 0 ≤ -c₀ / (a F (p - q) - 1) → ∃ φ : Eu N × ℝ →ₗ[ℝ] ℝ,
      (∀ y ∈ P.carrier, φ (y, 1) ≤ 0) ∧ (∀ y ∈ P.carrier, φ (y, 1) = 0 ↔ y ∈ x.1) ∧ φ (p, 1) = 0 := by
    intro F hF h3 h4
    obtain ⟨φ, h5, h6, h7⟩ := h1 F hF _ h4
    exact ⟨φ, h5, h6, by rw [h7, div_mul_cancel₀ _ h3]; ring⟩
  obtain ⟨F, h2, h3⟩ := h
  obtain ⟨F', h4, h5⟩ := h'
  have h6 : a F (p - q) - 1 ≠ 0 := by intro h; rw [h, mul_zero] at h3; exact lt_irrefl _ h3
  have h7 : a F' (p - q) - 1 ≠ 0 := by intro h; rw [h, mul_zero] at h5; exact lt_irrefl _ h5
  have h8 : 0 < -((a F (p - q) - 1) * (a F' (p - q) - 1)) := by
    have h9 := mul_pos h3 h5
    have h10 : 0 < σ ^ 2 := by
      have : σ ≠ 0 := by rintro rfl; simp at h3
      positivity
    have h11 : 0 < σ ^ 2 * -((a F (p - q) - 1) * (a F' (p - q) - 1)) := by linarith
    exact (mul_pos_iff_of_pos_left h10).1 h11
  by_cases h9 : 0 ≤ -c₀ / (a F (p - q) - 1)
  · exact key F h2 h6 h9
  · refine key F' h4 h7 ?_
    push Not at h9
    have h10 : -c₀ / (a F' (p - q) - 1) =
        (-c₀ / (a F (p - q) - 1)) * ((a F (p - q) - 1) * (a F' (p - q) - 1)) / (a F' (p - q) - 1) ^ 2 := by
      field_simp
    rw [h10]
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos h9.le (by linarith)) (by positivity)

end side

end AugmentedChowSimplexMinimum
