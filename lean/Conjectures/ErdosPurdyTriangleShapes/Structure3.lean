import Conjectures.ErdosPurdyTriangleShapes.Structure

/-!
# Structure of maximizing sets in dimension six

Besides the equilateral case there remain isosceles similarity targets on two circles of one radius
and a third circle of another radius.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace Real

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {τ : Target} {S : Finset E} {o : E} {δ : ℝ}
  {P : Fin 3 → Submodule ℝ E}

lemma High.low (hh : High 3 τ S) (h : Planar τ S P o δ) : Low τ S P o := by
  set u : Fin 3 → ℕ := fun i => #(inP S o (P i)) with hu
  have h1 := hh u h.sum_card
  have h2 : 6 * τ.N S ≤ e3 u + extra τ S P o := by
    rw [← τ.ordCnt_eq_N, ordCnt_eq_tri]
    have h3 := tri_split τ.isSym (fun i => inP S o (P i)) fun i j hij => h.disj hij
    rw [h.biUnion_eq] at h3
    rw [h3, add_assoc]
    refine Nat.add_le_add_right ?_ _
    unfold e3
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    split_ifs
    · exact tri_le _ _ _ _
    · exact le_rfl
  unfold rigidScore at h1
  rw [e3_eq] at h2
  have h3 : 6 * ∑ i, orthogonalPairs (u i) * (#S - u i) ≤ extra τ S P o := by omega
  unfold Low
  refine le_trans ?_ (Nat.cast_le.2 h3)
  push_cast
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by norm_num)
  have h4 : u i ≤ #S := card_le_card (filter_subset _ _)
  rw [Nat.cast_sub h4]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Nat.cast_le.2 h4))
  have h5 : u i ≤ orthogonalPairs (u i) + 1 := by unfold orthogonalPairs; split_ifs <;> omega
  have h6 : (u i : ℝ) ≤ orthogonalPairs (u i) + 1 := by exact_mod_cast h5
  linarith

lemma Planar.reindex (h : Planar τ S P o δ) (e : Equiv.Perm (Fin 3)) :
    Planar τ S (fun i => P (e i)) o δ where
  frame := ⟨fun i => h.frame.two _, fun i j hij => h.frame.ortho _ _ (e.injective.ne hij)⟩
  ne := h.ne
  mem := fun x hx => by
    obtain ⟨i, hi⟩ := h.mem x hx
    exact ⟨e.symm i, by rw [Equiv.apply_symm_apply]; exact hi⟩
  size := fun i => h.size _
  bad := fun i x hx => by
    refine le_trans (Nat.cast_le.2 (card_le_card fun t ht => ?_)) (h.bad (e i) x hx)
    obtain ⟨h1, ⟨j, k, a1, a2, a3, a4, a5⟩, h3⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨h1, ⟨e j, e k, e.injective.ne a1, e.injective.ne a2, e.injective.ne a3,
      a4, a5⟩, h3⟩

/-- Two circles of radius `ρ` and one of radius `ρ'` in orthogonal planes of a six-dimensional
space, of nearly equal sizes, for the isosceles shape that all transversal triples have. -/
structure Uneven (τ : Target) (S : Finset E) (P : Fin 3 → Submodule ℝ E)
    (φ : Fin 3 → ℂ →ₗᵢ[ℝ] E) (o : E) (ρ ρ' : ℝ) (F : Fin 3 → Finset Real.Angle) : Prop where
  circ : Circles P φ ![ρ, ρ, ρ']
  eq : S = conf φ o ![ρ, ρ, ρ'] F
  ne : ρ ≠ ρ'
  legs : ∃ g f : ℝ, 0 < g ∧ 0 < f ∧ f ^ 2 / g ^ 2 = 2 * ρ ^ 2 / (ρ ^ 2 + ρ' ^ 2) ∧
    ((τ.a = g ∧ τ.b = g ∧ τ.c = f) ∨ (τ.a = f ∧ τ.b = g ∧ τ.c = g))
  low : ∀ i, 333 * #S ≤ 1000 * #(F i)
  high : ∀ i, 1000 * #(F i) ≤ 334 * #S

lemma exists_odd_index {a b c u v w : ℝ} (h : Per a b c u v w) (h' : a = b ∨ b = c)
    (hne : ¬ (a = b ∧ b = c)) : ∃ (i : Fin 3) (x y : ℝ), ((a = b ∧ x = a ∧ y = c) ∨
      (b = c ∧ x = b ∧ y = a)) ∧ x ≠ y ∧ ∀ j, ![u, v, w] j = if j = i then y else x := by
  unfold Per at h
  rcases h' with rfl | rfl
  · have hac : a ≠ c := fun h => hne ⟨rfl, h⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨2, a, c, Or.inl ⟨rfl, rfl, rfl⟩, hac, fun j => by fin_cases j <;> simp [h1, h2, h3]⟩
    · exact ⟨1, a, c, Or.inl ⟨rfl, rfl, rfl⟩, hac, fun j => by fin_cases j <;> simp [h1, h2, h3]⟩
    · exact ⟨0, a, c, Or.inl ⟨rfl, rfl, rfl⟩, hac, fun j => by fin_cases j <;> simp [h1, h2, h3]⟩
    · exact ⟨1, a, c, Or.inl ⟨rfl, rfl, rfl⟩, hac, fun j => by fin_cases j <;> simp [h1, h2, h3]⟩
    · exact ⟨0, a, c, Or.inl ⟨rfl, rfl, rfl⟩, hac, fun j => by fin_cases j <;> simp [h1, h2, h3]⟩
    · exact ⟨2, a, c, Or.inl ⟨rfl, rfl, rfl⟩, hac, fun j => by fin_cases j <;> simp [h1, h2, h3]⟩
  · have hac : b ≠ a := fun h => hne ⟨h.symm, rfl⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨0, b, a, Or.inr ⟨rfl, rfl, rfl⟩, hac, fun j => by fin_cases j <;> simp [h1, h2, h3]⟩
    · exact ⟨2, b, a, Or.inr ⟨rfl, rfl, rfl⟩, hac, fun j => by fin_cases j <;> simp [h1, h2, h3]⟩
    · exact ⟨1, b, a, Or.inr ⟨rfl, rfl, rfl⟩, hac, fun j => by fin_cases j <;> simp [h1, h2, h3]⟩
    · exact ⟨0, b, a, Or.inr ⟨rfl, rfl, rfl⟩, hac, fun j => by fin_cases j <;> simp [h1, h2, h3]⟩
    · exact ⟨2, b, a, Or.inr ⟨rfl, rfl, rfl⟩, hac, fun j => by fin_cases j <;> simp [h1, h2, h3]⟩
    · exact ⟨1, b, a, Or.inr ⟨rfl, rfl, rfl⟩, hac, fun j => by fin_cases j <;> simp [h1, h2, h3]⟩

theorem structure_three (hE : Module.finrank ℝ E = 6) :
    ∃ N : ℕ, ∀ (τ : Target) (S : Finset E), N ≤ #S → τ.Ext S → High 3 τ S →
      (τ.Equi ∧ ∃ ω, OnCircles 3 S ω ∧ (τ.L = {1} → τ.a ^ 2 = 2 * ω ^ 2)) ∨
      (¬ τ.Equi ∧ τ.L ≠ {1} ∧ ∃ P φ o ρ ρ' F, Uneven τ S P φ o ρ ρ' F) := by
  have hδ' : (1 / 10 ^ 8 : ℝ) ≤ 1 / 10 ^ 8 := le_rfl
  have hδ : (0 : ℝ) < 1 / 10 ^ 8 := by positivity
  have hs : Planar.Small 3 (1 / 10 ^ 8) := ⟨hδ.le, by norm_num⟩
  obtain ⟨N, hN⟩ := exists_planar (E := E) le_rfl hE hδ
  refine ⟨max N 3000, fun τ S hS hext hh => ?_⟩
  have hS3 := le_of_max_le_right hS
  obtain ⟨P, o, h⟩ := hN τ S (le_of_max_le_left hS) hext hh
  by_cases he : τ.Equi
  · exact Or.inl ⟨he, h.onCircles le_rfl hs (by omega) he⟩
  right
  have hl := hh.low h
  obtain ⟨⟨ω, hω0, hω, hR⟩, hiso⟩ := weights_three h hδ.le hδ' (by omega) hl
  have hne : ¬ (τ.α = τ.β ∧ τ.β = τ.γ) := fun h => he (τ.equi_iff.2 h)
  refine ⟨he, fun hL => ?_, ?_⟩
  · exact hl.not_small h (by norm_num) (by omega) (congruence_three h hδ' hS3 hL hω hR hiso hne)
  obtain ⟨t, ht, hper⟩ := hR
  have ht0 : 0 < t ^ 2 := by have := τ.hL t ht; positivity
  obtain ⟨i, x, y, hxy, hxyne, hj⟩ := exists_odd_index hper
    (hiso.imp (fun h => by rw [h]) fun h => by rw [h]) fun h => hne
      ⟨mul_left_cancel₀ ht0.ne' h.1, mul_left_cancel₀ ht0.ne' h.2⟩
  have hωj : ∀ j, ω j = if j = i then y else x := by
    intro j; rw [← hj j]; fin_cases j <;> rfl
  set e : Equiv.Perm (Fin 3) := Equiv.swap i 2 with hedef
  have he2 : e 2 = i := Equiv.swap_apply_right _ _
  have he0 : e 0 ≠ i := fun h => absurd (e.injective (h.trans he2.symm)) (by decide)
  have he1 : e 1 ≠ i := fun h => absurd (e.injective (h.trans he2.symm)) (by decide)
  have hx0 : 0 < x := by have := hω0 (e 0); rw [hωj, ite_eq_right he0] at this; exact this
  have hy0 : 0 < y := by have := hω0 i; rw [hωj, ite_eq_left rfl] at this; exact this
  have h' := h.reindex e
  have hw : ∀ j, ∀ z ∈ inP S o (P (e j)), ‖z - o‖ = ![√x, √x, √y] j := by
    intro j z hz
    have h1 := hω (e j) z hz
    rw [hωj] at h1
    have h2 : ‖z - o‖ = √(if e j = i then y else x) := by
      rw [← h1, wgt, Real.sqrt_sq (norm_nonneg _)]
    rw [h2]
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; rw [ite_eq_right he0]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [ite_eq_right he1]
    · simp only [Fin.reduceFinMk, Matrix.cons_val]; rw [ite_eq_left he2]
  obtain ⟨φ, F, c1, c2, c3⟩ := h'.exists_conf (ρ := ![√x, √x, √y]) (by
    intro j; fin_cases j <;> simp [hx0, hy0]) hw
  have hsz : ∀ j, 333 * #S ≤ 1000 * #(F j) := by
    intro j
    rw [c3]
    have h1 := h'.size j
    have h2 : (333 : ℝ) * #S ≤ 1000 * #(inP S o (P (e j))) := by
      have : 333 / 1000 * (#S : ℝ) ≤ (1 / ((3 : ℕ) : ℝ) - 1 / 10 ^ 8) * #S :=
        mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
      linarith
    exact_mod_cast h2
  refine ⟨fun j => P (e j), φ, o, √x, √y, F, c1, c2, fun h => hxyne
    ((Real.sqrt_inj hx0.le hy0.le).1 h), ?_, hsz, fun j => ?_⟩
  · rw [Real.sq_sqrt hx0.le, Real.sq_sqrt hy0.le]
    obtain ⟨g, f, hg, hf, hgf⟩ := τ.exists_legs hiso
    have hα : τ.α ≠ τ.γ ∨ τ.α = τ.γ := (eq_or_ne _ _).symm
    have hcan : ∀ {a b : ℝ}, t ^ 2 * a = t ^ 2 * b → a = b := fun h => mul_left_cancel₀ ht0.ne' h
    refine ⟨g, f, hg, hf, ?_, hgf.imp (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) fun h => ⟨h.1, h.2.1, h.2.2.1⟩⟩
    have hg2 : 0 < g ^ 2 := by positivity
    rw [div_eq_div_iff hg2.ne' (by linarith)]
    rcases hgf with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
    · rcases hxy with ⟨b1, -, -⟩ | ⟨-, b2, b3⟩
      · exact absurd ⟨hcan b1, a4⟩ hne
      · rw [b2, b3]
        have e1 : g ^ 2 = τ.α + τ.β := by rw [← a1]; unfold Target.α Target.β; ring
        have e2 : f ^ 2 = τ.β + τ.γ := by rw [← a3]; unfold Target.γ Target.β; ring
        rw [e1, e2, ← a4]; ring
    · rcases hxy with ⟨-, b2, b3⟩ | ⟨b1, -, -⟩
      · rw [b2, b3]
        have e1 : g ^ 2 = τ.β + τ.γ := by rw [← a3]; unfold Target.γ Target.β; ring
        have e2 : f ^ 2 = τ.α + τ.β := by rw [← a1]; unfold Target.α Target.β; ring
        rw [e1, e2, ← a4]; ring
      · exact absurd ⟨a4, hcan b1⟩ hne
  · rw [c3]
    have h2 : (1000 : ℝ) * #(inP S o (P (e j))) ≤ 334 * #S := by
      have h1 := h.card_le_third (by norm_num) (e j)
      linarith
    exact_mod_cast h2

end ErdosPurdyTriangleShapes
