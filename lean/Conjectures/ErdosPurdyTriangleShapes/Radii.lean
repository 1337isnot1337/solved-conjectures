import Conjectures.ErdosPurdyTriangleShapes.Planar

/-!
# The radii of transversal triangles

For three points in mutually orthogonal planes the target prescribes the squared distances from the
center up to order and scale.  Two of them determine the third, except that the weights
`1, t, t²` allow two completions of one pair.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The triple `(u, v, w)` is a permutation of `(a, b, c)`. -/
def Per (a b c u v w : ℝ) : Prop :=
  (u = a ∧ v = b ∧ w = c) ∨ (u = b ∧ v = c ∧ w = a) ∨ (u = c ∧ v = a ∧ w = b) ∨
    (u = a ∧ v = c ∧ w = b) ∨ (u = c ∧ v = b ∧ w = a) ∨ (u = b ∧ v = a ∧ w = c)

namespace Target

variable (τ : Target)

/-- The smallest weight of the target. -/
noncomputable def α : ℝ := (τ.a ^ 2 + τ.b ^ 2 - τ.c ^ 2) / 2
/-- The middle weight of the target. -/
noncomputable def β : ℝ := (τ.a ^ 2 + τ.c ^ 2 - τ.b ^ 2) / 2
/-- The largest weight of the target. -/
noncomputable def γ : ℝ := (τ.b ^ 2 + τ.c ^ 2 - τ.a ^ 2) / 2

lemma αβ : τ.α ≤ τ.β := by unfold α β; linarith [τ.sq_le.2.1]
lemma βγ : τ.β ≤ τ.γ := by unfold γ β; linarith [τ.sq_le.1]

/-- The weights `u, v, w` are those of the target up to order and an allowed scale. -/
def R (u v w : ℝ) : Prop := ∃ t ∈ τ.L, Per (t ^ 2 * τ.α) (t ^ 2 * τ.β) (t ^ 2 * τ.γ) u v w

lemma Q_iff_R {o x y z : E} (h1 : ⟪x - o, y - o⟫ = 0) (h2 : ⟪y - o, z - o⟫ = 0)
    (h3 : ⟪z - o, x - o⟫ = 0) :
    τ.Q x y z ↔ τ.R (‖x - o‖ ^ 2) (‖y - o‖ ^ 2) (‖z - o‖ ^ 2) := by
  constructor
  · intro hq
    obtain ⟨t, ht, q, hq, e1, e2, e3⟩ := τ.Q_sq h1 h2 h3 hq
    refine ⟨t, ht, ?_⟩
    unfold Per α β γ
    rcases τ.mem_sides.1 hq with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at e1 e2 e3 <;>
      first
      | (left; refine ⟨?_, ?_, ?_⟩ <;> linarith)
      | (right; left; refine ⟨?_, ?_, ?_⟩ <;> linarith)
      | (right; right; left; refine ⟨?_, ?_, ?_⟩ <;> linarith)
      | (right; right; right; left; refine ⟨?_, ?_, ?_⟩ <;> linarith)
      | (right; right; right; right; left; refine ⟨?_, ?_, ?_⟩ <;> linarith)
      | (right; right; right; right; right; refine ⟨?_, ?_, ?_⟩ <;> linarith)
  · rintro ⟨t, ht, h⟩
    have ht0 := τ.hL t ht
    have ha := τ.pos
    have hb := ha.trans_le τ.hab
    have hc := hb.trans_le τ.hbc
    have key : ∀ (u v : E) (s : ℝ), ⟪u - o, v - o⟫ = 0 → 0 < s →
        ‖u - o‖ ^ 2 + ‖v - o‖ ^ 2 = t ^ 2 * s ^ 2 → dist u v = t * s := by
      intro u v s huv hs he
      rw [← dist_sq_ortho huv, ← mul_pow] at he
      exact (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 he
    unfold Per α β γ at h
    rcases h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
      ⟨e1, e2, e3⟩
    · exact ⟨(τ.a, τ.c, τ.b), by simp [mem_sides], t, ht,
        key x y _ h1 ha (by rw [e1, e2]; ring), key y z _ h2 hc (by rw [e2, e3]; ring),
        key z x _ h3 hb (by rw [e3, e1]; ring)⟩
    · exact ⟨(τ.c, τ.b, τ.a), by simp [mem_sides], t, ht,
        key x y _ h1 hc (by rw [e1, e2]; ring), key y z _ h2 hb (by rw [e2, e3]; ring),
        key z x _ h3 ha (by rw [e3, e1]; ring)⟩
    · exact ⟨(τ.b, τ.a, τ.c), by simp [mem_sides], t, ht,
        key x y _ h1 hb (by rw [e1, e2]; ring), key y z _ h2 ha (by rw [e2, e3]; ring),
        key z x _ h3 hc (by rw [e3, e1]; ring)⟩
    · exact ⟨(τ.b, τ.c, τ.a), by simp [mem_sides], t, ht,
        key x y _ h1 hb (by rw [e1, e2]; ring), key y z _ h2 hc (by rw [e2, e3]; ring),
        key z x _ h3 ha (by rw [e3, e1]; ring)⟩
    · exact ⟨(τ.c, τ.a, τ.b), by simp [mem_sides], t, ht,
        key x y _ h1 hc (by rw [e1, e2]; ring), key y z _ h2 ha (by rw [e2, e3]; ring),
        key z x _ h3 hb (by rw [e3, e1]; ring)⟩
    · exact ⟨(τ.a, τ.b, τ.c), by simp [mem_sides], t, ht,
        key x y _ h1 ha (by rw [e1, e2]; ring), key y z _ h2 hb (by rw [e2, e3]; ring),
        key z x _ h3 hc (by rw [e3, e1]; ring)⟩

variable {τ}

lemma R.rot {u v w : ℝ} (h : τ.R u v w) : τ.R v w u := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨t, ht, ?_⟩
  unfold Per at h ⊢
  tauto

lemma R.swap {u v w : ℝ} (h : τ.R u v w) : τ.R v u w := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨t, ht, ?_⟩
  unfold Per at h ⊢
  tauto

lemma R.sorted {u v w : ℝ} (h : τ.R u v w) (huv : u ≤ v) (hvw : v ≤ w) :
    ∃ s, 0 < s ∧ u = s * τ.α ∧ v = s * τ.β ∧ w = s * τ.γ := by
  obtain ⟨t, ht, h⟩ := h
  have ht' : 0 < t ^ 2 := by have := τ.hL t ht; positivity
  have h1 := mul_le_mul_of_nonneg_left τ.αβ ht'.le
  have h2 := mul_le_mul_of_nonneg_left τ.βγ ht'.le
  refine ⟨t ^ 2, ht', ?_⟩
  rcases h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
      ⟨e1, e2, e3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma R.α_pos {u v w : ℝ} (h : τ.R u v w) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) : 0 < τ.α := by
  obtain ⟨t, ht, h⟩ := h
  have ht' : 0 < t ^ 2 := by have := τ.hL t ht; positivity
  refine pos_of_mul_pos_right (a := t ^ 2) ?_ ht'.le
  rcases h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
      ⟨e1, e2, e3⟩ <;> linarith

/-- If all four triples among four positive weights qualify, the target is equilateral. -/
lemma equilateral_of_four (hα : 0 < τ.α) {p q r s : ℝ} (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (h1 : τ.R p q r) (h2 : τ.R p q s) (h3 : τ.R p r s) (h4 : τ.R q r s) :
    τ.α = τ.β ∧ τ.β = τ.γ := by
  obtain ⟨s1, p1, a1, a2, a3⟩ := h1.sorted hpq hqr
  obtain ⟨s2, p2, b1, b2, b3⟩ := h2.sorted hpq (hqr.trans hrs)
  obtain ⟨s3, p3, c1, c2, c3⟩ := h3.sorted (hpq.trans hqr) hrs
  obtain ⟨s4, p4, d1, d2, d3⟩ := h4.sorted hqr hrs
  have e : s1 = s3 := mul_right_cancel₀ hα.ne' (a1.symm.trans c1)
  subst e
  have h5 : τ.β = τ.γ := mul_left_cancel₀ p1.ne' (c2.symm.trans a3)
  refine ⟨mul_left_cancel₀ p4.ne' ?_, h5⟩
  rw [← d1, ← d2, a2, a3, h5]

/-- Two different completions of one pair force weights in geometric progression. -/
lemma two_completions_sorted (hα : 0 < τ.α) {u u' v w : ℝ} (hvw : v ≤ w) (h : τ.R u v w)
    (h' : τ.R u' v w) (hu : u < u') : ∃ l : ℝ, 1 < l ∧ τ.β = l * τ.α ∧ τ.γ = l ^ 2 * τ.α ∧
      u' = l ^ 3 * u ∧ v = l * u ∧ w = l ^ 2 * u ∧ ∃ s, 0 < s ∧ u = s * τ.α := by
  have hab := τ.αβ
  have hbc := τ.βγ
  have hβ : 0 < τ.β := hα.trans_le hab
  have hγ : 0 < τ.γ := hβ.trans_le hbc
  have key : ∀ x, τ.R x v w → ∃ s, 0 < s ∧ ((x = s * τ.α ∧ v = s * τ.β ∧ w = s * τ.γ) ∨
      (x = s * τ.β ∧ v = s * τ.α ∧ w = s * τ.γ) ∨ (x = s * τ.γ ∧ v = s * τ.α ∧ w = s * τ.β)) := by
    intro x hx
    rcases le_total x v with h1 | h1
    · obtain ⟨s, hs, e1, e2, e3⟩ := hx.sorted h1 hvw
      exact ⟨s, hs, Or.inl ⟨e1, e2, e3⟩⟩
    · rcases le_total x w with h2 | h2
      · obtain ⟨s, hs, e1, e2, e3⟩ := hx.swap.sorted h1 h2
        exact ⟨s, hs, Or.inr (Or.inl ⟨e2, e1, e3⟩)⟩
      · obtain ⟨s, hs, e1, e2, e3⟩ := hx.rot.sorted hvw h2
        exact ⟨s, hs, Or.inr (Or.inr ⟨e3, e1, e2⟩)⟩
  obtain ⟨s, hs, c⟩ := key u h
  obtain ⟨s', hs', c'⟩ := key u' h'
  have can : ∀ {x y z : ℝ}, 0 < z → x * z = y * z → x = y := fun hz he =>
    mul_right_cancel₀ hz.ne' he
  rcases c with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases c' with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
  · exact absurd hu (by rw [a1, b1, can hβ (a2.symm.trans b2)]; exact lt_irrefl _)
  · have e := can hγ (a3.symm.trans b3)
    subst e
    exact absurd hu (by rw [a1, b1, ← a2, ← b2]; exact lt_irrefl _)
  · have e1 : s * τ.β = s' * τ.α := a2.symm.trans b2
    have e2 : s * τ.γ = s' * τ.β := a3.symm.trans b3
    have hl : τ.β = s' / s * τ.α := by field_simp; linarith
    have hl2 : τ.γ = s' / s * τ.β := by field_simp; linarith
    have hne : 1 < s' / s := by
      by_contra hle
      push Not at hle
      have h3 : τ.β ≤ τ.α := by rw [hl]; exact mul_le_of_le_one_left hα.le hle
      have h4 : τ.γ ≤ τ.β := by rw [hl2]; exact mul_le_of_le_one_left hβ.le hle
      have h5 : s' ≤ s := (div_le_one hs).1 hle
      have : s' * τ.γ ≤ s * τ.α := mul_le_mul h5 (h4.trans h3) hγ.le hs.le
      linarith
    refine ⟨s' / s, hne, hl, by rw [hl2, hl]; ring, ?_, ?_, ?_, s, hs, a1⟩
    · rw [b1, a1, hl2, hl]; field_simp
    · rw [a2, a1, hl]; ring
    · rw [a3, a1, hl2, hl]; ring
  · have e := can hγ (a3.symm.trans b3)
    subst e
    exact absurd hu (by rw [a1, b1, ← a2, ← b2]; exact lt_irrefl _)
  · exact absurd hu (by rw [a1, b1, can hα (a2.symm.trans b2)]; exact lt_irrefl _)
  · have e := can hα (a2.symm.trans b2)
    subst e
    exact absurd hu (by rw [a1, b1, ← a3, ← b3]; exact lt_irrefl _)
  · exfalso
    have e1 : s * τ.α = s' * τ.β := a2.symm.trans b2
    have h5 : s' ≤ s := by
      by_contra hlt
      push Not at hlt
      have := mul_lt_mul_of_pos_right hlt hα
      have := mul_le_mul_of_nonneg_left hab hs'.le
      linarith
    have : s' * τ.α ≤ s * τ.γ := mul_le_mul h5 (hab.trans hbc) hα.le hs.le
    linarith
  · have e := can hα (a2.symm.trans b2)
    subst e
    exact absurd hu (by rw [a1, b1, ← a3, ← b3]; exact lt_irrefl _)
  · exact absurd hu (by rw [a1, b1, can hα (a2.symm.trans b2)]; exact lt_irrefl _)

lemma two_completions (hα : 0 < τ.α) {u u' v w : ℝ} (h : τ.R u v w)
    (h' : τ.R u' v w) (hu : u < u') : ∃ l : ℝ, 1 < l ∧ τ.β = l * τ.α ∧ τ.γ = l ^ 2 * τ.α ∧
      u' = l ^ 3 * u ∧ ((v = l * u ∧ w = l ^ 2 * u) ∨ (v = l ^ 2 * u ∧ w = l * u)) := by
  rcases le_total v w with hvw | hvw
  · obtain ⟨l, h1, h2, h3, h4, h5, h6, _⟩ := two_completions_sorted hα hvw h h' hu
    exact ⟨l, h1, h2, h3, h4, Or.inl ⟨h5, h6⟩⟩
  · obtain ⟨l, h1, h2, h3, h4, h5, h6, _⟩ :=
      two_completions_sorted hα hvw h.swap.rot h'.swap.rot hu
    exact ⟨l, h1, h2, h3, h4, Or.inr ⟨h6, h5⟩⟩

end Target

end ErdosPurdyTriangleShapes
