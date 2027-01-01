import Conjectures.ErdosPurdyTriangleShapes.Angles

/-!
# Isosceles triangles inscribed in one circle
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace Real

set_option linter.unusedSectionVars false

section Group

variable {G : Type*} [AddCommGroup G]

/-- `c` is the apex and `a`, `b` are its two translates. -/
def Apx (δ a b c : G) : Prop := (a - c = δ ∧ b - c = -δ) ∨ (a - c = -δ ∧ b - c = δ)

lemma card_apx {δ : G} (h2 : 2 • δ ≠ 0) (F : Finset G) :
    #{t ∈ F ×ˢ F ×ˢ F | Apx δ t.1 t.2.1 t.2.2} = 2 * ctr δ F := by
  have hne : δ ≠ -δ := fun h => h2 (by rw [two_nsmul, ← eq_neg_iff_add_eq_zero]; exact h)
  have hU : {t ∈ F ×ˢ F ×ˢ F | Apx δ t.1 t.2.1 t.2.2} =
      {t ∈ F ×ˢ F ×ˢ F | t.1 - t.2.2 = δ ∧ t.2.1 - t.2.2 = -δ} ∪
      {t ∈ F ×ˢ F ×ˢ F | t.1 - t.2.2 = -δ ∧ t.2.1 - t.2.2 = δ} := by
    ext t
    rw [mem_union, mem_filter, mem_filter, mem_filter, ← and_or_left]
    rfl
  rw [hU, card_union_of_disjoint]
  · have key : ∀ e : G, (e = δ ∨ e = -δ) →
        #{t ∈ F ×ˢ F ×ˢ F | t.1 - t.2.2 = e ∧ t.2.1 - t.2.2 = -e} = ctr δ F := by
      intro e he
      unfold ctr
      refine card_bij (fun t _ => t.2.2) ?_ ?_ ?_
      · rintro ⟨a, b, c⟩ h
        simp only [mem_filter, mem_product] at h ⊢
        obtain ⟨⟨ha, hb, hc⟩, e1, e2⟩ := h
        have e1' : c + e = a := by rw [← e1]; abel
        have e2' : c - e = b := by rw [sub_eq_add_neg, ← e2]; abel
        refine ⟨hc, ?_⟩
        rcases he with rfl | rfl
        · rw [e1', e2']; exact ⟨ha, hb⟩
        · rw [sub_neg_eq_add] at e2'
          rw [← sub_eq_add_neg] at e1'
          rw [e1', e2']; exact ⟨hb, ha⟩
      · rintro ⟨a, b, c⟩ h ⟨a', b', c'⟩ h' hc
        simp only [mem_filter, mem_product] at h h' hc
        subst hc
        have e1 := sub_left_injective (h.2.1.trans h'.2.1.symm)
        have e2 := sub_left_injective (h.2.2.trans h'.2.2.symm)
        rw [e1, e2]
      · intro c hc
        obtain ⟨hc, h1, h2⟩ := mem_filter.1 hc
        refine ⟨(c + e, c - e, c), ?_, rfl⟩
        simp only [mem_filter, mem_product]
        refine ⟨⟨?_, ?_, hc⟩, by abel, by abel⟩
        · rcases he with rfl | rfl
          · exact h1
          · rw [← sub_eq_add_neg]; exact h2
        · rcases he with rfl | rfl
          · exact h2
          · rw [sub_neg_eq_add]; exact h1
    rw [key δ (Or.inl rfl)]
    have := key (-δ) (Or.inr rfl)
    rw [neg_neg] at this
    rw [this, two_mul]
  · rw [Finset.disjoint_left]
    intro t h h'
    exact hne ((mem_filter.1 h).2.1.symm.trans (mem_filter.1 h').2.1)

lemma card_rotate (F : Finset G) (p : G → G → G → Prop) :
    #{t ∈ F ×ˢ F ×ˢ F | p t.2.1 t.2.2 t.1} = #{t ∈ F ×ˢ F ×ˢ F | p t.1 t.2.1 t.2.2} := by
  refine card_bij (fun t _ => (t.2.1, t.2.2, t.1)) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ h
    simp only [mem_filter, mem_product] at h ⊢; tauto
  · rintro ⟨x, y, z⟩ _ ⟨x', y', z'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢; tauto
  · rintro ⟨y, z, x⟩ h
    simp only [mem_filter, mem_product] at h
    exact ⟨(x, y, z), by simp only [mem_filter, mem_product]; tauto, rfl⟩

lemma apx_rot {δ a b c : G} (h3 : 3 • δ = 0) (h : Apx δ a b c) : Apx δ b c a := by
  have h3' : δ + δ = -δ := eq_neg_of_add_eq_zero_left (by rw [← h3]; abel)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    constructor
    · have : b - a = (b - c) - (a - c) := by abel
      rw [this, h1, h2, ← neg_add', h3', neg_neg]
    · rw [← neg_sub, h1]
  · right
    constructor
    · have : b - a = (b - c) - (a - c) := by abel
      rw [this, h1, h2, sub_neg_eq_add, h3']
    · rw [← neg_sub, h1, neg_neg]

lemma apx_rot_absurd {δ a b c : G} (h3 : 3 • δ ≠ 0) (h : Apx δ a b c) : ¬ Apx δ b c a := by
  intro h'
  have hba : b - a = (b - c) - (a - c) := by abel
  have hca : c - a = -(a - c) := (neg_sub _ _).symm
  have h3' : ∀ x : G, x = δ + δ + δ → x ≠ 0 := by
    rintro x rfl h; exact h3 (by rw [← h]; abel)
  have hodd : δ ≠ -δ → True := fun _ => trivial
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
    rw [hba, h1, h2] at h4 <;> rw [hca, h1] at h5
  · exact h3' _ rfl (by rw [← sub_eq_zero.2 h4.symm]; abel)
  · have h6 : δ + δ = 0 := by rw [← sub_eq_zero.2 h5.symm]; abel
    have h7 : δ = 0 := by
      have : -δ - δ = -(δ + δ) := by abel
      rw [this, h6, neg_zero] at h4
      exact neg_eq_zero.1 h4.symm
    exact h3' _ rfl (by rw [h7]; simp)
  · have h6 : δ + δ = 0 := by rw [← sub_eq_zero.2 h5]; abel
    have h7 : δ = 0 := by rw [← h4, sub_neg_eq_add, h6]
    exact h3' _ rfl (by rw [h7]; simp)
  · exact h3' _ rfl (by rw [← sub_eq_zero.2 h4]; abel)

end Group

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma apx_iff {κ : ℝ} {δ a b c : Real.Angle} (hκ : 0 < κ) (hδ : δ.cos = κ / 2 - 1) (h2 : 2 • δ ≠ 0) :
    Apx δ a b c ↔ ¬ (a = c ∧ b = c) ∧ (b - c).cos = (c - a).cos ∧
      1 - (a - b).cos = κ * (1 - (b - c).cos) := by
  have hc2 : ∀ e : Real.Angle, (e + e).cos = 2 * e.cos ^ 2 - 1 := fun e => by
    rw [Real.Angle.cos_add]
    have := e.cos_sq_add_sin_sq
    linear_combination -this
  have hδ0 : δ ≠ 0 := fun h => h2 (by rw [h, smul_zero])
  constructor
  · rintro (⟨h1, h2'⟩ | ⟨h1, h2'⟩)
    · have h3 : a - b = δ + δ := by
        have : a - b = (a - c) - (b - c) := by abel
        rw [this, h1, h2', sub_neg_eq_add]
      refine ⟨fun h => hδ0 (by rw [← h1, h.1, sub_self]), ?_, ?_⟩
      · rw [h2', ← neg_sub a c, h1]
      · rw [h3, hc2, h2', Real.Angle.cos_neg, hδ]; ring
    · have h3 : a - b = -(δ + δ) := by
        have : a - b = (a - c) - (b - c) := by abel
        rw [this, h1, h2']; abel
      refine ⟨fun h => hδ0 (by rw [← h2', h.2, sub_self]), ?_, ?_⟩
      · rw [h2', ← neg_sub a c, h1, neg_neg]
      · rw [h3, Real.Angle.cos_neg, hc2, h2', hδ]; ring
  · rintro ⟨hne, h1, h3⟩
    rw [← neg_sub a c, Real.Angle.cos_neg, Real.Angle.cos_eq_iff_eq_or_eq_neg] at h1
    rcases h1 with h1 | h1
    · have hab : b = a := sub_left_injective h1
      subst hab
      rw [sub_self, Real.Angle.cos_zero, sub_self, eq_comm, mul_eq_zero, or_iff_right hκ.ne',
        sub_eq_zero, eq_comm, ← Real.Angle.cos_zero, Real.Angle.cos_eq_iff_eq_or_eq_neg] at h3
      have : b - c = 0 := by rcases h3 with h3 | h3 <;> simpa using h3
      exact absurd ⟨sub_eq_zero.1 this, sub_eq_zero.1 this⟩ hne
    · have h4 : a - b = (a - c) + (a - c) := by
        have : a - b = (a - c) - (b - c) := by abel
        rw [this, h1, sub_neg_eq_add]
      rw [h4, hc2, h1, Real.Angle.cos_neg] at h3
      have h5 : (1 - (a - c).cos) * ((a - c).cos - δ.cos) = 0 := by rw [hδ]; linear_combination h3 / 2
      rcases mul_eq_zero.1 h5 with h6 | h6
      · rw [sub_eq_zero, eq_comm, ← Real.Angle.cos_zero, Real.Angle.cos_eq_iff_eq_or_eq_neg] at h6
        have h7 : a - c = 0 := by rcases h6 with h6 | h6 <;> simpa using h6
        rw [h7, neg_zero] at h1
        exact absurd ⟨sub_eq_zero.1 h7, sub_eq_zero.1 h1⟩ hne
      · rcases (Real.Angle.cos_eq_iff_eq_or_eq_neg).1 (sub_eq_zero.1 h6) with h7 | h7
        · exact Or.inl ⟨h7, by rw [h1, h7]⟩
        · exact Or.inr ⟨h7, by rw [h1, h7, neg_neg]⟩

lemma IsoClass.inner {Q : E → E → E → Prop} {κ : ℝ} (hQ : IsoClass Q κ) (hκ : 0 < κ)
    (φ : ℂ →ₗᵢ[ℝ] E) (o : E) {ρ : ℝ} (hρ : 0 < ρ) {δ : Real.Angle} (hδ : δ.cos = κ / 2 - 1)
    (h2 : 2 • δ ≠ 0) (a b c : Real.Angle) :
    Q (ept φ o ρ a) (ept φ o ρ b) (ept φ o ρ c) ↔ Apx δ a b c ∨ Apx δ b c a ∨ Apx δ c a b := by
  have hρ2 : 0 < 2 * ρ ^ 2 := by positivity
  rw [hQ, apx_iff hκ hδ h2, apx_iff hκ hδ h2, apx_iff hκ hδ h2, dist_ept φ o hρ, dist_ept φ o hρ,
    dist_ept φ o hρ, mul_left_cancel_iff_of_pos hρ2, mul_left_cancel_iff_of_pos hρ2,
    mul_left_cancel_iff_of_pos hρ2, mul_left_comm, mul_left_cancel_iff_of_pos hρ2, mul_left_comm,
    mul_left_cancel_iff_of_pos hρ2, mul_left_comm, mul_left_cancel_iff_of_pos hρ2, sub_right_inj,
    sub_right_inj, sub_right_inj, (ept_injective φ o hρ).ne_iff]
  have h0 : ∀ e : Real.Angle, 0 = κ * (1 - e.cos) → e = 0 := by
    intro e he
    rw [eq_comm, mul_eq_zero, or_iff_right hκ.ne', sub_eq_zero, eq_comm, ← Real.Angle.cos_zero,
      Real.Angle.cos_eq_iff_eq_or_eq_neg] at he
    rcases he with he | he <;> simpa using he
  constructor
  · rintro ⟨hab, h | h | h⟩
    · exact Or.inl ⟨fun h' => hab (h'.1.trans h'.2.symm), h⟩
    · exact Or.inr (Or.inl ⟨fun h' => hab h'.1.symm, h⟩)
    · exact Or.inr (Or.inr ⟨fun h' => hab h'.2, h⟩)
  · rintro (⟨h', h⟩ | ⟨h', h⟩ | ⟨h', h⟩)
    · refine ⟨fun hab => ?_, Or.inl h⟩
      subst hab
      rw [sub_self, Real.Angle.cos_zero, sub_self] at h
      have := sub_eq_zero.1 (h0 _ h.2)
      exact h' ⟨this, this⟩
    · refine ⟨fun hab => ?_, Or.inr (Or.inl h)⟩
      subst hab
      have h3 := h.1
      rw [sub_self, Real.Angle.cos_zero, eq_comm] at h3
      have h4 := h0 (a - c)
      have h5 := h.2
      rw [← h3] at h
      have : a - c = 0 := by
        have h6 : (c - a).cos = 1 := by linarith
        rw [← Real.Angle.cos_zero, Real.Angle.cos_eq_iff_eq_or_eq_neg, neg_zero, or_self] at h6
        rw [← neg_sub, h6, neg_zero]
      exact h' ⟨rfl, (sub_eq_zero.1 this).symm⟩
    · refine ⟨fun hab => ?_, Or.inr (Or.inr h)⟩
      subst hab
      have h3 := h.1
      rw [sub_self, Real.Angle.cos_zero, eq_comm] at h3
      rw [← Real.Angle.cos_zero, Real.Angle.cos_eq_iff_eq_or_eq_neg, neg_zero, or_self] at h3
      exact h' ⟨(sub_eq_zero.1 h3).symm, rfl⟩

lemma tri_inner {Q : E → E → E → Prop} {κ : ℝ} (hQ : IsoClass Q κ) (hκ : 0 < κ)
    (φ : ℂ →ₗᵢ[ℝ] E) (o : E) {ρ : ℝ} (hρ : 0 < ρ) {δ : Real.Angle} (hδ : δ.cos = κ / 2 - 1)
    (h2 : 2 • δ ≠ 0) (F : Finset Real.Angle) :
    tri Q (arc φ o ρ F) (arc φ o ρ F) (arc φ o ρ F) =
      if 3 • δ = 0 then 2 * ctr δ F else 6 * ctr δ F := by
  have hi := ept_injective φ o hρ
  unfold arc
  rw [tri_image hi hi hi]
  have e : ∀ t : Real.Angle × Real.Angle × Real.Angle,
      Q (ept φ o ρ t.1) (ept φ o ρ t.2.1) (ept φ o ρ t.2.2) ↔
      Apx δ t.1 t.2.1 t.2.2 ∨ Apx δ t.2.1 t.2.2 t.1 ∨ Apx δ t.2.2 t.1 t.2.1 :=
    fun t => hQ.inner hκ φ o hρ hδ h2 _ _ _
  rw [filter_congr fun t _ => e t]
  split_ifs with h3
  · rw [← card_apx h2]
    refine congrArg card (filter_congr fun t _ => ?_)
    constructor
    · rintro (h | h | h)
      · exact h
      · exact apx_rot h3 (apx_rot h3 h)
      · exact apx_rot h3 h
    · exact Or.inl
  · have c1 := card_apx h2 F
    have c2 := card_rotate F (Apx δ)
    have c3 := card_rotate F (fun a b c => Apx δ b c a)
    rw [filter_or, filter_or, card_union_of_disjoint, card_union_of_disjoint]
    · omega
    · rw [Finset.disjoint_left]
      intro t h h'
      exact apx_rot_absurd h3 (mem_filter.1 h).2 (mem_filter.1 h').2
    · rw [Finset.disjoint_left]
      intro t h h'
      rcases mem_union.1 h' with h' | h'
      · exact apx_rot_absurd h3 (mem_filter.1 h).2 (mem_filter.1 h').2
      · exact apx_rot_absurd h3 (mem_filter.1 h').2 (mem_filter.1 h).2

end ErdosPurdyTriangleShapes
