import Conjectures.ErdosPurdyTriangleShapes.Config

/-!
# Scalene targets and congruence in dimension six

Both are excluded by counting: their triangles with two or three vertices in one plane are too few
to reach the count of an equilateral configuration with the same circle sizes.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {τ : Target} {S : Finset E} {o : E} {δ : ℝ}

/-- Ordered triangles that are not transversal. -/
noncomputable def extra {r : ℕ} (τ : Target) (S : Finset E) (P : Fin r → Submodule ℝ E) (o : E) : ℕ :=
  3 * ∑ i, ∑ j, (if i ≠ j then tri τ.Q (inP S o (P i)) (inP S o (P i)) (inP S o (P j)) else 0) +
    ∑ i, tri τ.Q (inP S o (P i)) (inP S o (P i)) (inP S o (P i))

lemma tri_le_mul {Q : E → E → E → Prop} {X Y Z : Finset E} {c : ℕ}
    (h : ∀ x ∈ X, ∀ y ∈ Y, #{z ∈ Z | Q x y z} ≤ c) : tri Q X Y Z ≤ #X * #Y * c := by
  rw [tri_eq_sum, mul_assoc, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x hx => ?_
  rw [← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun y hy => h x hx y hy

lemma tri_mem {Q : E → E → E → Prop} {X Y Z : Finset E} {t : E × E × E} :
    t ∈ (X ×ˢ Y ×ˢ Z).filter (fun t => Q t.1 t.2.1 t.2.2) ↔
      (t.1 ∈ X ∧ t.2.1 ∈ Y ∧ t.2.2 ∈ Z) ∧ Q t.1 t.2.1 t.2.2 := by
  simp [mem_filter, mem_product]

lemma tri_in_le (τ : Target) {P : Submodule ℝ E} (hP : Module.finrank ℝ P = 2) (X : Finset E)
    (hX : ∀ x ∈ X, x - o ∈ P) : tri τ.Q X X X ≤ 12 * #X ^ 2 := by
  refine (tri_le_mul fun x hx y hy => τ.card_complete hP (hX x hx) (hX y hy) X hX).trans ?_
  rw [sq]; exact (mul_comm _ _).le

/-- Triangles inscribed in one circle. -/
lemma tri_circle_le (τ : Target) {P : Submodule ℝ E} (hP : Module.finrank ℝ P = 2) (X : Finset E)
    (hX : ∀ x ∈ X, x - o ∈ P) (ho : ∀ x ∈ X, x ≠ o) {ρ : ℝ} (hρ : ∀ x ∈ X, ‖x - o‖ = ρ) :
    tri τ.Q X X X ≤ 6 * #X ^ 2 + 12 * #X := by
  rw [tri_eq_sum]
  have h1 : ∀ x ∈ X, ∑ y ∈ X, #{z ∈ X | τ.Q x y z} ≤ 6 * #X + 12 := by
    intro x hx
    have h2 : ∀ y ∈ X, #{z ∈ X | τ.Q x y z} ≤ 6 + if y = o - (x - o) then 12 else 0 := by
      intro y hy
      split_ifs with hyx
      · exact (τ.card_complete hP (hX x hx) (hX y hy) X hX).trans (by norm_num)
      · refine τ.card_complete_circle hP (hX x hx) (hX y hy) (ho x hx) (fun h => hyx ?_)
          ((hρ x hx).trans (hρ y hy).symm) X fun z hz => ⟨hX z hz, (hρ z hz).trans (hρ x hx).symm⟩
        rw [sub_eq_add_neg o, ← h]; abel
    refine (sum_le_sum h2).trans ?_
    rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq']
    split_ifs <;> omega
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, smul_eq_mul]; exact le_of_eq (by ring)

variable {P : Fin 3 → Submodule ℝ E}

lemma extra_three (τ : Target) (S : Finset E) (P : Fin 3 → Submodule ℝ E) (o : E) {C D : ℝ}
    (h1 : ∀ i j, i ≠ j →
      (tri τ.Q (inP S o (P i)) (inP S o (P i)) (inP S o (P j)) : ℝ) ≤ C)
    (h2 : ∑ i, (tri τ.Q (inP S o (P i)) (inP S o (P i)) (inP S o (P i)) : ℝ) ≤ D) :
    (extra τ S P o : ℝ) ≤ 18 * C + D := by
  unfold extra
  push_cast
  have h3 : ∑ i, ∑ j, (if i ≠ j then
      (tri τ.Q (inP S o (P i)) (inP S o (P i)) (inP S o (P j)) : ℝ) else 0) ≤ 6 * C := by
    have a1 := h1 0 1 (by decide)
    have a2 := h1 0 2 (by decide)
    have a3 := h1 1 0 (by decide)
    have a4 := h1 1 2 (by decide)
    have a5 := h1 2 0 (by decide)
    have a6 := h1 2 1 (by decide)
    simp [Fin.sum_univ_three]
    linarith
  linarith

/-- The lower bound supplied by an equilateral configuration with the same circle sizes. -/
def Low (τ : Target) (S : Finset E) (P : Fin 3 → Submodule ℝ E) (o : E) : Prop :=
  6 * ∑ i, ((#(inP S o (P i)) : ℝ) - 1) * (#S - #(inP S o (P i))) ≤ extra τ S P o

lemma Low.not_small (hl : Low τ S P o) (h : Planar τ S P o δ) (hδ' : δ ≤ 1 / 10 ^ 7)
    (hS : 100 ≤ #S) : ¬ (extra τ S P o : ℝ) ≤ 7 / 2 * (#S : ℝ) ^ 2 := by
  intro hx
  have hn : (100 : ℝ) ≤ #S := by exact_mod_cast hS
  have hsz : ∀ i, 333 / 1000 * (#S : ℝ) ≤ #(inP S o (P i)) := fun i => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (h.size i)
    push_cast; linarith
  have hsum : (#(inP S o (P 0)) : ℝ) + #(inP S o (P 1)) + #(inP S o (P 2)) = #S := by
    have := h.sum_card
    rw [Fin.sum_univ_three] at this
    exact_mod_cast this
  have h0 := hsz 0
  have h1 := hsz 1
  have h2 := hsz 2
  unfold Low at hl
  rw [Fin.sum_univ_three] at hl
  have key : ∀ m : ℝ, 333 / 1000 * (#S : ℝ) ≤ m → 666 / 1000 * (#S : ℝ) ≤ #S - m →
      (333 / 1000 * (#S : ℝ) - 1) * (666 / 1000 * #S) ≤ (m - 1) * (#S - m) := fun m a b =>
    mul_le_mul (by linarith) b (by positivity) (by linarith)
  have k0 := key _ h0 (by linarith)
  have k1 := key _ h1 (by linarith)
  have k2 := key _ h2 (by linarith)
  nlinarith

lemma Planar.card_le_third (h : Planar τ S P o δ) (hδ' : δ ≤ 1 / 10 ^ 7) (i : Fin 3) :
    (#(inP S o (P i)) : ℝ) ≤ 334 / 1000 * #S := by
  refine (h.card_le i).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  push_cast; linarith

/-! ### Scalene targets -/

namespace Target

lemma Q_sides {x y z : E} (h : τ.Q x y z) : ∃ t, 0 < t ∧ ∃ q ∈ τ.sides,
    dist x y = t * q.1 ∧ dist y z = t * q.2.1 ∧ dist z x = t * q.2.2 := by
  obtain ⟨q, hq, t, ht, e⟩ := h
  exact ⟨t, τ.hL t ht, q, hq, e⟩

lemma lt_of_weights (h : τ.α < τ.β) (h' : τ.β < τ.γ) : τ.a < τ.b ∧ τ.b < τ.c := by
  have ha := τ.pos
  have hb := ha.trans_le τ.hab
  have hc := hb.trans_le τ.hbc
  unfold α β γ at *
  constructor
  · exact lt_of_pow_lt_pow_left₀ 2 hb.le (by linarith)
  · exact lt_of_pow_lt_pow_left₀ 2 hc.le (by linarith)

/-- A scalene target has no two equal sides. -/
lemma scalene_ne (h : τ.α < τ.β) (h' : τ.β < τ.γ) {x y z : E} (hq : τ.Q x y z) :
    dist y z ≠ dist z x := by
  obtain ⟨h1, h2⟩ := lt_of_weights h h'
  have h3 := h1.trans h2
  obtain ⟨t, ht, q, hq, -, e2, e3⟩ := Q_sides hq
  rw [e2, e3]
  intro he
  have he := mul_left_cancel₀ ht.ne' he
  rcases τ.mem_sides.1 hq with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at he <;> linarith

lemma side_ratio {x y z : E} (hq : τ.Q x y z) :
    dist y z ^ 2 * τ.a ^ 2 ≤ dist z x ^ 2 * τ.c ^ 2 := by
  obtain ⟨t, ht, q, hq, -, e2, e3⟩ := Q_sides hq
  have h0 := τ.pos.le
  have h1 : q.2.1 ≤ τ.c ∧ τ.a ≤ q.2.2 := by
    have h1 := τ.hab
    have h2 := τ.hbc
    rcases τ.mem_sides.1 hq with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
      constructor <;> linarith
  have h2 := (τ.sides_pos hq).2.1.le
  rw [e2, e3, mul_pow, mul_pow]
  have := mul_le_mul (pow_le_pow_left₀ h2 h1.1 2) (pow_le_pow_left₀ h0 h1.2 2) (by positivity)
    (by positivity)
  have := mul_le_mul_of_nonneg_left this (sq_nonneg t)
  linarith

end Target

/-- Scalene targets are excluded as soon as most weights in two planes are constant. -/
lemma scalene_small (h : Planar τ S P o δ) (hδ' : δ ≤ 1 / 10 ^ 7)
    (hS : 100 ≤ #S) (h1 : τ.α < τ.β) (h2 : τ.β < τ.γ) (i : Fin 3) (p : Fin 3 → ℝ)
    (hbad : ∀ j ≠ i, (#{y ∈ inP S o (P j) | wgt o y ≠ p j} : ℝ) ≤ 1 / 1000 * #S)
    (hno : ∀ j ≠ i, ∀ x ∈ inP S o (P i), ∀ x' ∈ inP S o (P i), ∀ y ∈ inP S o (P j),
      wgt o y = p j → ¬ τ.Q x x' y) : (extra τ S P o : ℝ) ≤ 7 / 2 * (#S : ℝ) ^ 2 := by
  set X : Fin 3 → Finset E := fun i => inP S o (P i) with hX
  set B : Fin 3 → Finset E := fun j => {y ∈ X j | wgt o y ≠ p j} with hB
  have hn : (100 : ℝ) ≤ #S := by exact_mod_cast hS
  have hm := h.card_le_third hδ'
  have hXP : ∀ j, ∀ x ∈ X j, x - o ∈ P j := fun j x hx => (mem_inP.1 hx).2
  have hXo : ∀ j, ∀ x ∈ X j, x ≠ o := fun j x hx => h.ne x (mem_inP.1 hx).1
  have hBX : ∀ j, B j ⊆ X j := fun j => filter_subset _ _
  have hwne : ∀ a b, a ≠ b → ∀ x ∈ X a, ∀ x' ∈ X a, ∀ y ∈ X b, τ.Q x x' y → wgt o x ≠ wgt o x' := by
    intro a b hab x hx x' hx' y hy hq hw
    refine Target.scalene_ne h1 h2 hq ?_
    rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero,
      dist_sq_ortho (frame_inner h.frame hab (hXP a x' hx') (hXP b y hy)),
      dist_sq_ortho (frame_inner h.frame hab.symm (hXP b y hy) (hXP a x hx))]
    unfold wgt at hw; linarith
  have hmix : ∀ a b, a ≠ b → ∀ Y ⊆ X a, ∀ Z ⊆ X b, tri τ.Q Y Z (X a) ≤ #Y * #Z * 12 :=
    fun a b hab Y hY Z hZ => tri_le_mul fun x hx y hy =>
      τ.card_complete_mixed (h.frame.two a) (h.frame.ortho a b hab) (hXP a x (hY hx))
        (hXo a x (hY hx)) (hXP b y (hZ hy)) (X a) (hXP a)
  have e1 : ∀ a b, a ≠ b → (tri τ.Q (X a) (X a) (X b) : ℝ) ≤ 24 / 1000 * (334 / 1000) * (#S : ℝ) ^ 2 := by
    intro a b hab
    by_cases ha : a = i
    · subst ha
      have h3 : tri τ.Q (X a) (X a) (X b) ≤ #(X a) * #(B b) * 12 := by
        refine le_trans ?_ (hmix a b hab (X a) subset_rfl (B b) (hBX b))
        rw [tri_rot τ.isSym (X a) (B b), tri_rot τ.isSym (B b), ]
        refine card_le_card fun t ht => ?_
        obtain ⟨⟨a1, a2, a3⟩, hq⟩ := tri_mem.1 ht
        exact tri_mem.2 ⟨⟨a1, a2, mem_filter.2 ⟨a3, fun hw =>
          hno b hab.symm _ a1 _ a2 _ a3 hw hq⟩⟩, hq⟩
      have h4 := mul_le_mul (hm a) (hbad b hab.symm) (Nat.cast_nonneg _) (by positivity)
      have h5 : (tri τ.Q (X a) (X a) (X b) : ℝ) ≤ #(X a) * #(B b) * 12 := by exact_mod_cast h3
      nlinarith
    · have h3 : tri τ.Q (X a) (X a) (X b) ≤ 2 * (#(B a) * #(X b) * 12) := by
        have h4 : tri τ.Q (X a) (X a) (X b) ≤ tri τ.Q (B a) (X a) (X b) + tri τ.Q (X a) (B a) (X b) := by
          refine le_trans (card_le_card fun t ht => ?_) (card_union_le _ _)
          obtain ⟨⟨a1, a2, a3⟩, hq⟩ := tri_mem.1 ht
          have hw := hwne a b hab _ a1 _ a2 _ a3 hq
          rw [mem_union, tri_mem, tri_mem]
          by_cases hw1 : wgt o t.1 = p a
          · exact Or.inr ⟨⟨a1, mem_filter.2 ⟨a2, fun hw2 => hw (hw1.trans hw2.symm)⟩, a3⟩, hq⟩
          · exact Or.inl ⟨⟨mem_filter.2 ⟨a1, hw1⟩, a2, a3⟩, hq⟩
        have h5 := hmix a b hab (B a) (hBX a) (X b) subset_rfl
        have h6 : tri τ.Q (B a) (X a) (X b) = tri τ.Q (B a) (X b) (X a) := by
          unfold tri
          refine card_bij (fun t _ => (t.1, t.2.2, t.2.1)) ?_ ?_ ?_
          · rintro t ht
            obtain ⟨⟨a1, a2, a3⟩, hq⟩ := tri_mem.1 ht
            exact tri_mem.2 ⟨⟨a1, a3, a2⟩, τ.isSym.rot (τ.isSym.swap hq)⟩
          · rintro ⟨x, y, z⟩ _ ⟨x', y', z'⟩ _ he
            simp only [Prod.mk.injEq] at he ⊢; tauto
          · rintro ⟨x, y, z⟩ ht
            obtain ⟨⟨a1, a2, a3⟩, hq⟩ := tri_mem.1 ht
            exact ⟨(x, z, y), tri_mem.2 ⟨⟨a1, a3, a2⟩, τ.isSym.rot (τ.isSym.swap hq)⟩, rfl⟩
        have h7 : tri τ.Q (X a) (B a) (X b) = tri τ.Q (B a) (X b) (X a) := tri_rot τ.isSym _ _ _
        omega
      have h4 := mul_le_mul (hbad a ha) (hm b) (Nat.cast_nonneg _) (by positivity)
      have h5 : (tri τ.Q (X a) (X a) (X b) : ℝ) ≤ 2 * (#(B a) * #(X b) * 12) := by exact_mod_cast h3
      nlinarith
  have e2 : ∀ a, (tri τ.Q (X a) (X a) (X a) : ℝ) ≤ (if a = i then 12 else 7) * (334 / 1000 * #S) ^ 2 := by
    intro a
    have hm2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hm a) 2
    split_ifs with ha
    · have h3 : (tri τ.Q (X a) (X a) (X a) : ℝ) ≤ 12 * (#(X a) : ℝ) ^ 2 := by
        exact_mod_cast tri_in_le τ (h.frame.two a) (X a) (hXP a)
      linarith
    · set T := {y ∈ X a | wgt o y = p a} with hT
      have hTX : T ⊆ X a := filter_subset _ _
      have h3 : tri τ.Q (X a) (X a) (X a) ≤ tri τ.Q T T T + (tri τ.Q (B a) (X a) (X a) +
          (tri τ.Q (X a) (B a) (X a) + tri τ.Q (X a) (X a) (B a))) := by
        refine le_trans (card_le_card fun t ht => ?_) ((card_union_le _ _).trans
          (Nat.add_le_add_left ((card_union_le _ _).trans
            (Nat.add_le_add_left (card_union_le _ _) _)) _))
        obtain ⟨⟨a1, a2, a3⟩, hq⟩ := tri_mem.1 ht
        rw [mem_union, mem_union, mem_union, tri_mem, tri_mem, tri_mem, tri_mem]
        by_cases w1 : wgt o t.1 = p a
        · by_cases w2 : wgt o t.2.1 = p a
          · by_cases w3 : wgt o t.2.2 = p a
            · exact Or.inl ⟨⟨mem_filter.2 ⟨a1, w1⟩, mem_filter.2 ⟨a2, w2⟩, mem_filter.2 ⟨a3, w3⟩⟩, hq⟩
            · exact Or.inr (Or.inr (Or.inr ⟨⟨a1, a2, mem_filter.2 ⟨a3, w3⟩⟩, hq⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨⟨a1, mem_filter.2 ⟨a2, w2⟩, a3⟩, hq⟩))
        · exact Or.inr (Or.inl ⟨⟨mem_filter.2 ⟨a1, w1⟩, a2, a3⟩, hq⟩)
      have h4 := tri_circle_le τ (h.frame.two a) T (fun x hx => hXP a x (hTX hx))
        (fun x hx => hXo a x (hTX hx)) (ρ := √(p a)) (fun x hx => by
          rw [← (mem_filter.1 hx).2, wgt, Real.sqrt_sq (norm_nonneg _)])
      have h5 : tri τ.Q (B a) (X a) (X a) ≤ #(B a) * #(X a) * 12 := tri_le_mul fun x hx y hy =>
        τ.card_complete (h.frame.two a) (hXP a x (hBX a hx)) (hXP a y hy) (X a) (hXP a)
      have h6 : tri τ.Q (X a) (B a) (X a) = tri τ.Q (B a) (X a) (X a) := tri_rot τ.isSym _ _ _
      have h7 : tri τ.Q (X a) (X a) (B a) = tri τ.Q (X a) (B a) (X a) := tri_rot τ.isSym _ _ _
      have h8 : #T ≤ #(X a) := card_le_card hTX
      have h9 : tri τ.Q (X a) (X a) (X a) ≤ 6 * #(X a) ^ 2 + 12 * #(X a) + 36 * (#(B a) * #(X a)) := by
        have := Nat.pow_le_pow_left h8 2
        omega
      have h10 : (tri τ.Q (X a) (X a) (X a) : ℝ) ≤ 6 * (#(X a) : ℝ) ^ 2 + 12 * #(X a) +
        36 * (#(B a) * #(X a)) := by exact_mod_cast h9
      have h11 := mul_le_mul (hbad a ha) (hm a) (Nat.cast_nonneg _) (by positivity)
      have h12 := hm a
      nlinarith
  have e3 : ∑ a, (tri τ.Q (X a) (X a) (X a) : ℝ) ≤ 26 * (334 / 1000 * #S) ^ 2 := by
    refine (sum_le_sum fun a _ => e2 a).trans ?_
    rw [← sum_mul]
    have : ∑ a : Fin 3, (if a = i then (12 : ℝ) else 7) = 26 := by
      fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num
    rw [this]
  have e4 := extra_three τ S P o e1 e3
  nlinarith

/-- In a geometric progression of weights two different weights and the matching third weight do
not complete each other. -/
lemma gp_no_mixed {l u u' v : ℝ} (hα : 0 < τ.α) (hl : 1 < l) (hb : τ.β = l * τ.α)
    (hc : τ.γ = l ^ 2 * τ.α) (hu : 0 < u) (hu' : u' = l ^ 3 * u) (hv : v = l * u ∨ v = l ^ 2 * u)
    (hr : (u' + v) * τ.a ^ 2 ≤ (u + v) * τ.c ^ 2) : False := by
  have ha2 : τ.a ^ 2 = τ.α * (1 + l) := by
    have : τ.a ^ 2 = τ.α + τ.β := by unfold Target.α Target.β; ring
    rw [this, hb]; ring
  have hc2 : τ.c ^ 2 = τ.α * (l * (1 + l)) := by
    have : τ.c ^ 2 = τ.β + τ.γ := by unfold Target.γ Target.β; ring
    rw [this, hb, hc]; ring
  rw [ha2, hc2, hu'] at hr
  have hl0 : 0 < l := by linarith
  have hk : 0 < τ.α * u * (1 + l) * l := by positivity
  rcases hv with rfl | rfl
  · have : τ.α * u * (1 + l) * l * (l ^ 2 + 1) ≤ τ.α * u * (1 + l) * l * (1 + l) := by linarith
    have := le_of_mul_le_mul_left this hk
    nlinarith
  · have : τ.α * u * (1 + l) * l * (l * (l + 1)) ≤ τ.α * u * (1 + l) * l * (1 + l ^ 2) := by linarith
    have := le_of_mul_le_mul_left this hk
    nlinarith

end ErdosPurdyTriangleShapes
