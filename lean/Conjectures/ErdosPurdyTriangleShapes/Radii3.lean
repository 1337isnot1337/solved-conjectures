import Conjectures.ErdosPurdyTriangleShapes.Equilateral

/-!
# From planar sets to circles

A planar set with one weight per plane is a set `conf φ o ρ F`.  In dimension six the target is
isosceles, and equilateral in the congruence problem.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace Real

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {τ : Target} {S : Finset E} {o : E} {δ : ℝ}

/-- One positive radius per plane gives a configuration on circles. -/
lemma Planar.exists_conf {r : ℕ} {P : Fin r → Submodule ℝ E} (h : Planar τ S P o δ)
    {ρ : Fin r → ℝ} (hρ : ∀ i, 0 < ρ i) (hw : ∀ i, ∀ x ∈ inP S o (P i), ‖x - o‖ = ρ i) :
    ∃ (φ : Fin r → ℂ →ₗᵢ[ℝ] E) (F : Fin r → Finset Real.Angle), Circles P φ ρ ∧
      S = conf φ o ρ F ∧ ∀ i, #(F i) = #(inP S o (P i)) := by
  choose φ hφ hφ' using fun i => exists_plane_iso (h.frame.two i)
  choose F hF using fun i => exists_arc (hφ' i) (o := o) (hρ i) (inP S o (P i))
    fun x hx => ⟨(mem_inP.1 hx).2, hw i x hx⟩
  refine ⟨φ, F, ⟨h.frame, hφ, hρ⟩, ?_, fun i => ?_⟩
  · unfold conf; rw [← h.biUnion_eq]; exact biUnion_congr rfl fun i _ => (hF i).symm
  · rw [← hF i, card_arc _ _ (hρ i)]

variable {P : Fin 3 → Submodule ℝ E}

/-- In dimension six every plane carries one weight and the target is isosceles. -/
theorem weights_three (h : Planar τ S P o δ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 10 ^ 8)
    (hS : 100 ≤ #S) (hl : Low τ S P o) :
    (∃ ω : Fin 3 → ℝ, (∀ i, 0 < ω i) ∧ (∀ i, ∀ x ∈ inP S o (P i), wgt o x = ω i) ∧
      τ.R (ω 0) (ω 1) (ω 2)) ∧ (τ.α = τ.β ∨ τ.β = τ.γ) := by
  have hs : Planar.Small 3 δ := ⟨hδ, by push_cast; linarith⟩
  have hc : ∀ i, ∀ x ∈ inP S o (P i), ∀ x' ∈ inP S o (P i), wgt o x = wgt o x' := by
    intro i x hx x' hx'
    obtain ⟨j, hj, -⟩ := h.exists_third le_rfl i i
    obtain ⟨k, hk, hk'⟩ := h.exists_third le_rfl i j
    exact le_antisymm
      (not_lt.1 (const_weights h hδ hδ' hS hl hj.symm hk.symm hk'.symm hx' hx))
      (not_lt.1 (const_weights h hδ hδ' hS hl hj.symm hk.symm hk'.symm hx hx'))
  choose p hp using fun i => h.nonempty le_rfl hs (by omega) i
  refine ⟨⟨fun i => wgt o (p i), fun i => h.wgt_pos (mem_inP.1 (hp i)).1,
    fun i x hx => hc i x hx _ (hp i), ?_⟩, ?_⟩
  · obtain ⟨y, hy, z, hz, a, -⟩ := h.common' le_rfl hs (show (0 : Fin 3) ≠ 1 by decide)
      (show (0 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide) (hp 0) (hp 0)
    rwa [hc 1 y hy _ (hp 1), hc 2 z hz _ (hp 2)] at a
  · by_contra hno
    push Not at hno
    have h1 := lt_of_le_of_ne τ.αβ hno.1
    have h2 := lt_of_le_of_ne τ.βγ hno.2
    refine hl.not_small h (hδ'.trans (by norm_num)) hS
      (scalene_small h (hδ'.trans (by norm_num)) hS h1 h2 0 (fun i => wgt o (p i)) ?_ ?_)
    · intro j _
      rw [filter_eq_empty_iff.2 fun y hy hne => hne (hc j y hy _ (hp j)), card_empty,
        Nat.cast_zero]
      positivity
    · intro j hj x hx x' hx' y hy _ hq
      refine Target.scalene_ne h1 h2 hq ?_
      have hw := hc 0 x hx x' hx'
      rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero,
        dist_sq_ortho (frame_inner h.frame hj.symm (mem_inP.1 hx').2 (mem_inP.1 hy).2),
        dist_sq_ortho (frame_inner h.frame hj (mem_inP.1 hy).2 (mem_inP.1 hx).2)]
      unfold wgt at hw; linarith

/-- An isosceles target has legs `g` and base `f`. -/
lemma Target.exists_legs (τ : Target) (h : τ.α = τ.β ∨ τ.β = τ.γ) : ∃ g f : ℝ, 0 < g ∧ 0 < f ∧
    ((τ.a = g ∧ τ.b = g ∧ τ.c = f ∧ τ.β = τ.γ) ∨ (τ.a = f ∧ τ.b = g ∧ τ.c = g ∧ τ.α = τ.β)) := by
  have ha := τ.pos
  have hb := ha.trans_le τ.hab
  have hc := hb.trans_le τ.hbc
  rcases h with h | h
  · refine ⟨τ.b, τ.a, hb, ha, Or.inr ⟨rfl, rfl, ?_, h⟩⟩
    rw [← pow_left_inj₀ hc.le hb.le two_ne_zero]
    unfold Target.α Target.β at h; linarith
  · refine ⟨τ.b, τ.c, hb, hc, Or.inl ⟨?_, rfl, rfl, h⟩⟩
    rw [← pow_left_inj₀ ha.le hb.le two_ne_zero]
    unfold Target.γ Target.β at h; linarith

/-- If one pair of planes contributes nothing, four ordered pairs remain. -/
lemma sum_four_le (T : Fin 3 → Fin 3 → ℝ) (ω : Fin 3 → ℝ) (c K : ℝ) (hK : 0 ≤ K)
    (h : ∀ i j, i ≠ j → T i j ≤ if ω i + ω j = c then K else 0)
    (hp : ¬ (ω 0 + ω 1 = c ∧ ω 0 + ω 2 = c ∧ ω 1 + ω 2 = c)) :
    ∑ i, ∑ j, (if i ≠ j then T i j else 0) ≤ 4 * K := by
  have a1 := h 0 1 (by decide)
  have a2 := h 0 2 (by decide)
  have a3 := h 1 0 (by decide)
  have a4 := h 1 2 (by decide)
  have a5 := h 2 0 (by decide)
  have a6 := h 2 1 (by decide)
  rw [add_comm (ω 1) (ω 0)] at a3
  rw [add_comm (ω 2) (ω 0)] at a5
  rw [add_comm (ω 2) (ω 1)] at a6
  simp only [Fin.sum_univ_three]
  simp
  by_cases c1 : ω 0 + ω 1 = c <;> by_cases c2 : ω 0 + ω 2 = c <;>
    by_cases c3 : ω 1 + ω 2 = c <;> simp only [c1, c2, c3, ite_true, ite_false] at a1 a2 a3 a4 a5 a6
  · exact absurd ⟨c1, c2, c3⟩ hp
  all_goals linarith

/-- In the congruence problem an isosceles target that is not equilateral has too few triangles. -/
theorem congruence_three (h : Planar τ S P o δ) (hδ' : δ ≤ 1 / 10 ^ 8)
    (hS : 3000 ≤ #S) (hL : τ.L = {1}) {ω : Fin 3 → ℝ}
    (hω : ∀ i, ∀ x ∈ inP S o (P i), wgt o x = ω i)
    (hR : τ.R (ω 0) (ω 1) (ω 2)) (hiso : τ.α = τ.β ∨ τ.β = τ.γ) (hne : ¬ (τ.α = τ.β ∧ τ.β = τ.γ)) :
    (extra τ S P o : ℝ) ≤ 7 / 2 * (#S : ℝ) ^ 2 := by
  obtain ⟨g, f, hg, hf, hgf⟩ := τ.exists_legs hiso
  have hgfne : g ≠ f := by
    rintro rfl
    refine hne ?_
    unfold Target.α Target.β Target.γ
    rcases hgf with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ <;> rw [h1, h2, h3] <;> constructor <;> ring
  have hmem : ∀ q : ℝ × ℝ × ℝ, q ∈ τ.sides → q = (f, g, g) ∨ q = (g, f, g) ∨ q = (g, g, f) := by
    intro q
    rw [τ.mem_sides]
    rcases hgf with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ <;> rw [h1, h2, h3] <;> tauto
  have hm := h.card_le_third (hδ'.trans (by norm_num))
  have hn : (3000 : ℝ) ≤ #S := by exact_mod_cast hS
  set X : Fin 3 → Finset E := fun i => inP S o (P i) with hX
  have hdist : ∀ i, ∀ x ∈ X i, dist x o = √(ω i) := fun i x hx => by
    rw [← hω i x hx, wgt, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  have h1L : ∀ t ∈ τ.L, t = 1 := fun t ht => by rw [hL] at ht; exact ht
  -- a mixed triangle has base in the repeated plane
  have hmix : ∀ i j, i ≠ j → ∀ x ∈ X i, ∀ x' ∈ X i, ∀ y ∈ X j, τ.Q x x' y →
      dist x' x = f ∧ ω i + ω j = g ^ 2 := by
    intro i j hij x hx x' hx' y hy hq
    have e1 : dist x' y ^ 2 = ω i + ω j := by
      rw [dist_sq_ortho (frame_inner h.frame hij (mem_inP.1 hx').2 (mem_inP.1 hy).2)]
      exact congrArg₂ _ (hω i x' hx') (hω j y hy)
    have e2 : dist y x ^ 2 = ω i + ω j := by
      rw [dist_comm, dist_sq_ortho (frame_inner h.frame hij (mem_inP.1 hx).2 (mem_inP.1 hy).2)]
      exact congrArg₂ _ (hω i x hx) (hω j y hy)
    obtain ⟨q, hq, t, ht, a1, a2, a3⟩ := hq
    rw [h1L t ht] at a1 a2 a3
    rcases hmem q hq with rfl | rfl | rfl <;> simp only [one_mul] at a1 a2 a3
    · exact ⟨by rw [dist_comm]; exact a1, by rw [← e1, a2]⟩
    · rw [a2] at e1; rw [a3] at e2
      exact absurd ((pow_left_inj₀ hg.le hf.le two_ne_zero).1 (e2.trans e1.symm)) hgfne
    · rw [a2] at e1; rw [a3] at e2
      exact absurd ((pow_left_inj₀ hg.le hf.le two_ne_zero).1 (e1.trans e2.symm)) hgfne
  have hmixle : ∀ i j, i ≠ j → (tri τ.Q (X i) (X i) (X j) : ℝ) ≤
      if ω i + ω j = g ^ 2 then 2 * (334 / 1000 * (#S : ℝ)) ^ 2 else 0 := by
    intro i j hij
    split_ifs with hc
    · have h1 : tri τ.Q (X i) (X i) (X j) ≤ #(X i) * #(X j) * 2 := by
        have h2 : tri τ.Q (X i) (X i) (X j) ≤
            #{t ∈ X i ×ˢ X j ×ˢ X i | dist t.2.2 o = √(ω i) ∧ dist t.2.2 t.1 = f} := by
          refine card_le_card_of_injOn (fun t => (t.1, t.2.2, t.2.1)) ?_ ?_
          · intro t ht
            obtain ⟨⟨a1, a2, a3⟩, hq⟩ := tri_mem.1 ht
            simp only [mem_coe, mem_filter, mem_product]
            exact ⟨⟨a1, a3, a2⟩, hdist i _ a2, (hmix i j hij _ a1 _ a2 _ a3 hq).1⟩
          · rintro ⟨x, y, z⟩ _ ⟨x', y', z'⟩ _ he
            simp only [Prod.mk.injEq] at he ⊢; tauto
        refine h2.trans ?_
        have h3 := tri_le_mul (Q := fun x _ z => dist z o = √(ω i) ∧ dist z x = f) (X := X i)
          (Y := X j) (Z := X i) (c := 2) fun x hx y _ => by
            have := card_two_circles (h.frame.two i) (mem_inP.1 hx).2 (h.ne x (mem_inP.1 hx).1) (X i)
              (fun y hy => (mem_inP.1 hy).2) (√(ω i)) f
            convert this
        unfold tri at h3
        convert h3
      have h4 : (tri τ.Q (X i) (X i) (X j) : ℝ) ≤ #(X i) * #(X j) * 2 := by exact_mod_cast h1
      have h5 := mul_le_mul (hm i) (hm j) (Nat.cast_nonneg _) (by positivity)
      linarith
    · have h0 : tri τ.Q (X i) (X i) (X j) = 0 := ?_
      · rw [h0, Nat.cast_zero]
      rw [tri, card_eq_zero, filter_eq_empty_iff]
      intro t ht hq
      simp only [mem_product] at ht
      exact hc (hmix i j hij _ ht.1 _ ht.2.1 _ ht.2.2 hq).2
  -- one pair of planes contributes nothing
  have hpair : ¬ (ω 0 + ω 1 = g ^ 2 ∧ ω 0 + ω 2 = g ^ 2 ∧ ω 1 + ω 2 = g ^ 2) := by
    rintro ⟨e1, e2, e3⟩
    have e4 : ω 0 = ω 1 := by linarith
    have e5 : ω 1 = ω 2 := by linarith
    obtain ⟨t, ht, hp⟩ := hR
    rw [h1L t ht, ← e5, ← e4] at hp
    unfold Per at hp
    refine hne ?_
    rcases hp with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
      constructor <;> linarith
  have hinner : ∀ i, tri τ.Q (X i) (X i) (X i) ≤ 144 * #(X i) := by
    intro i
    have hP2 := h.frame.two i
    have hXP : ∀ x ∈ X i, x - o ∈ P i := fun x hx => (mem_inP.1 hx).2
    rw [tri_eq_sum]
    have h1 : ∀ x ∈ X i, ∑ y ∈ X i, #{z ∈ X i | τ.Q x y z} ≤ 144 := by
      intro x hx
      set N := {y ∈ X i | (dist y o = √(ω i) ∧ dist y x = f) ∨ (dist y o = √(ω i) ∧ dist y x = g)}
      have hN : #N ≤ 4 := by
        have c1 := card_two_circles hP2 (hXP x hx) (h.ne x (mem_inP.1 hx).1) (X i) hXP (√(ω i)) f
        have c2 := card_two_circles hP2 (hXP x hx) (h.ne x (mem_inP.1 hx).1) (X i) hXP (√(ω i)) g
        have : N ⊆ {y ∈ X i | dist y o = √(ω i) ∧ dist y x = f} ∪
            {y ∈ X i | dist y o = √(ω i) ∧ dist y x = g} := by
          intro y hy
          obtain ⟨a, b⟩ := mem_filter.1 hy
          rw [mem_union, mem_filter, mem_filter]; tauto
        have := (card_le_card this).trans (card_union_le _ _)
        omega
      have h2 : ∑ y ∈ X i, #{z ∈ X i | τ.Q x y z} = ∑ y ∈ N, #{z ∈ X i | τ.Q x y z} := by
        symm
        refine sum_subset (filter_subset _ _) fun y hy hyN => ?_
        rw [card_eq_zero, filter_eq_empty_iff]
        intro z _ hq
        obtain ⟨q, hq, t, ht, a1, -, -⟩ := hq
        rw [h1L t ht, one_mul, dist_comm] at a1
        refine hyN (mem_filter.2 ⟨hy, ?_⟩)
        rcases hmem q hq with rfl | rfl | rfl
        · exact Or.inl ⟨hdist i y hy, a1⟩
        · exact Or.inr ⟨hdist i y hy, a1⟩
        · exact Or.inr ⟨hdist i y hy, a1⟩
      rw [h2]
      refine (sum_le_card_nsmul N _ 12 fun y hy =>
        τ.card_complete hP2 (hXP x hx) (hXP y (mem_filter.1 hy).1) (X i) hXP).trans ?_
      rw [smul_eq_mul]; omega
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [smul_eq_mul]; omega
  have hin : ∑ i, (tri τ.Q (X i) (X i) (X i) : ℝ) ≤ 144 * (#S : ℝ) := by
    have h1 : ∑ i, tri τ.Q (X i) (X i) (X i) ≤ 144 * #S := by
      rw [← h.sum_card, mul_sum]; exact sum_le_sum fun i _ => hinner i
    exact_mod_cast h1
  have hsum : ∑ i, ∑ j, (if i ≠ j then (tri τ.Q (X i) (X i) (X j) : ℝ) else 0) ≤
      8 * (334 / 1000 * (#S : ℝ)) ^ 2 := by
    have h1 := sum_four_le (fun i j => (tri τ.Q (X i) (X i) (X j) : ℝ)) ω (g ^ 2)
      (2 * (334 / 1000 * (#S : ℝ)) ^ 2) (mul_nonneg zero_le_two (sq_nonneg _)) hmixle hpair
    linarith
  unfold extra
  push_cast
  nlinarith

end ErdosPurdyTriangleShapes
