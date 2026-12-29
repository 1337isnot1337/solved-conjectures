import Conjectures.ErdosBalogDistinctCircumradii.Growth
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Growth for two different quadratics on a line

Let `f t = (t - a) ^ 2 + h ^ 2` and `g t = (t - b) ^ 2 + k ^ 2` be different, with `h, k ≠ 0`.
The products `f u * f t` and `g u * g t` over distinct `u, t` in a set of `s` reals cannot both
have fewer than a constant times `s ^ (5 / 4)` values.
-/

namespace ErdosBalogDistinctCircumradii

open Finset

noncomputable section

/-- Squared distance from `(t, 0)` to `(a, h)`. -/
def quad (a h t : ℝ) : ℝ := (t - a) ^ 2 + h ^ 2

theorem quad_pos {a h : ℝ} (hh : h ≠ 0) (t : ℝ) : 0 < quad a h t := by
  have := sq_pos_of_ne_zero hh
  unfold quad; positivity

theorem quad_continuous (a h : ℝ) : Continuous (quad a h) := by unfold quad; fun_prop

theorem quad_eq_iff {a h x y : ℝ} : quad a h x = quad a h y ↔ x = y ∨ x + y = 2 * a := by
  unfold quad
  constructor
  · intro H
    have : (x - y) * (x + y - 2 * a) = 0 := by linear_combination H
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | h)
    · rfl
    · have : x = 2 * a - y := by linarith
      subst this; ring

theorem quad_mul_twoValued {a h : ℝ} {c : ℝ} (hc : c ≠ 0) :
    TwoValued Set.univ fun t => c * quad a h t := by
  rintro x - y - z - hxy hxz hyz ⟨h1, h2⟩
  have h1 := (quad_eq_iff.mp (mul_left_cancel₀ hc h1)).resolve_left hxy
  have h2 := (quad_eq_iff.mp (mul_left_cancel₀ hc h2)).resolve_left hyz
  exact hxz (by linarith)

theorem mem_two_roots {a x w : ℝ} (h : (x - a) ^ 2 = w) :
    x ∈ ({a + √w, a - √w} : Finset ℝ) := by
  have hw : √w = |x - a| := by rw [← h, Real.sqrt_sq_eq_abs]
  rcases abs_choice (x - a) with h | h <;> rw [hw, h] <;> simp

/-- The ratios of `f` and of `g` between two points determine the two points up to four choices. -/
theorem ratio_pairs {a b h k : ℝ} (hne : a ≠ b ∨ h ^ 2 ≠ k ^ 2) {p q : ℝ} (hp0 : p ≠ 0)
    (hp : p ≠ 1) :
    ∃ Z : Finset (ℝ × ℝ), Z.card ≤ 4 ∧ ∀ x y, quad a h y = p * quad a h x →
      quad b k y = q * quad b k x → (x, y) ∈ Z := by
  classical
  by_cases hab : a = b
  · subst hab
    have hhk := hne.resolve_left (fun h => h rfl)
    by_cases hpq : p = q
    · subst hpq
      refine ⟨∅, by simp, fun x y h1 h2 => ?_⟩
      unfold quad at h1 h2
      have : (h ^ 2 - k ^ 2) * (1 - p) = 0 := by linear_combination h1 - h2
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (by linarith) hhk
      · exact absurd (by linarith) hp
    · have hd : p - q ≠ 0 := sub_ne_zero.mpr hpq
      set w := (h ^ 2 - k ^ 2 - p * h ^ 2 + q * k ^ 2) / (p - q) with hw
      set w' := p * (w + h ^ 2) - h ^ 2 with hw'
      refine ⟨({a + √w, a - √w} : Finset ℝ) ×ˢ ({a + √w', a - √w'} : Finset ℝ), ?_, ?_⟩
      · rw [card_product]; exact Nat.mul_le_mul card_le_two card_le_two
      · intro x y h1 h2
        unfold quad at h1 h2
        have e1 : (x - a) ^ 2 = w := by
          rw [hw, eq_div_iff hd]; linear_combination h2 - h1
        have e2 : (y - a) ^ 2 = w' := by rw [hw', ← e1]; linear_combination h1
        exact mem_product.mpr ⟨mem_two_roots e1, mem_two_roots e2⟩
  · have hd : 2 * (b - a) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr (Ne.symm hab))
    set c2 := (p - q) / (2 * (b - a)) with hc2
    set c1 := (2 * b * q - 2 * a * p) / (2 * (b - a)) with hc1
    set c0 := (p * (a ^ 2 + h ^ 2) - q * (b ^ 2 + k ^ 2) - (a ^ 2 - b ^ 2 + h ^ 2 - k ^ 2)) /
      (2 * (b - a)) with hc0
    let Y : ℝ → ℝ := fun x => c2 * x ^ 2 + c1 * x + c0
    let F : Polynomial ℝ := (.C c2 * .X ^ 2 + .C c1 * .X + .C (c0 - a)) ^ 2 + .C (h ^ 2) -
      .C p * ((.X - .C a) ^ 2 + .C (h ^ 2))
    have hF : ∀ x, F.eval x = quad a h (Y x) - p * quad a h x := by
      intro x; simp only [F, Y, quad, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; ring
    have hdeg : F.natDegree ≤ 4 := by
      simp only [F]; compute_degree
    have hF0 : F ≠ 0 := by
      intro h0
      have hv : ∀ x, quad a h (Y x) - p * quad a h x = 0 := by
        intro x; rw [← hF, h0, Polynomial.eval_zero]
      have v0 := hv 0; have v1 := hv 1; have v2 := hv 2; have w1 := hv (-1); have w2 := hv (-2)
      simp only [quad, Y] at v0 v1 v2 w1 w2
      have e : c2 ^ 2 = 0 := by
        linear_combination (1 / 24) * v2 - (1 / 6) * v1 + (1 / 4) * v0 - (1 / 6) * w1 + (1 / 24) * w2
      have e' : c2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp e
      have hpq : p = q := by
        rw [hc2, div_eq_zero_iff] at e'
        linarith [e'.resolve_right hd]
      have hc1' : c1 = p := by
        rw [hc1, ← hpq, div_eq_iff hd]; ring
      rw [e', hc1'] at v0 v1 w1
      have : p * (p - 1) = 0 := by
        linear_combination (1 / 2) * v1 - v0 + (1 / 2) * w1
      rcases mul_eq_zero.mp this with h | h
      · exact hp0 h
      · exact hp (by linarith)
    refine ⟨F.roots.toFinset.image fun x => (x, Y x), ?_, ?_⟩
    · exact card_image_le.trans ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' F).trans hdeg))
    · intro x y h1 h2
      have hy : y = Y x := by
        have h3 : 2 * (b - a) * y = 2 * (b - a) * Y x := by
          have : 2 * (b - a) * Y x = (p - q) * x ^ 2 + (2 * b * q - 2 * a * p) * x +
              (p * (a ^ 2 + h ^ 2) - q * (b ^ 2 + k ^ 2) - (a ^ 2 - b ^ 2 + h ^ 2 - k ^ 2)) := by
            simp only [Y, hc2, hc1, hc0]; field_simp
          rw [this]; unfold quad at h1 h2; linear_combination h1 - h2
        exact mul_left_cancel₀ hd h3
      refine mem_image.mpr ⟨x, ?_, by rw [hy]⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hF0, Polynomial.IsRoot.def, hF, ← hy, h1,
        sub_self]

theorem consec_sum_unique {T : Finset ℝ} {p q : ℝ × ℝ} (hp : p ∈ consec T) (hq : q ∈ consec T)
    (h : p.1 + p.2 = q.1 + q.2) : p = q := by
  obtain ⟨p1, p2, p3, p4⟩ := mem_consec.mp hp
  obtain ⟨q1, q2, q3, q4⟩ := mem_consec.mp hq
  rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
  · linarith [p4 _ q1 h1]
  · exact consec_left_unique hp hq h1
  · linarith [q4 _ p1 h1]

/-- The growth estimate used for a set with many points on a line. -/
theorem product_growth {a b h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) (hne : a ≠ b ∨ h ^ 2 ≠ k ^ 2)
    {T X Y : Finset ℝ} {K : ℕ} (hXK : X.card ≤ K) (hYK : Y.card ≤ K)
    (hX : ∀ u ∈ T, ∀ t ∈ T, t ≠ u → quad a h u * quad a h t ∈ X)
    (hY : ∀ u ∈ T, ∀ t ∈ T, t ≠ u → quad b k u * quad b k t ∈ Y)
    (hs : 40 ≤ T.card) (hsK : T.card ≤ 4 * K) :
    T.card ^ 5 ≤ 557568 * K ^ 4 := by
  classical
  let E := (consec T).filter fun p => p.1 + p.2 ≠ 2 * a ∧ p.1 + p.2 ≠ 2 * b
  have hE : T.card ≤ E.card + 3 := by
    let A := (consec T).filter fun p => p.1 + p.2 = 2 * a
    let B := (consec T).filter fun p => p.1 + p.2 = 2 * b
    have hA : A.card ≤ 1 := card_le_one.mpr fun p hp q hq =>
      consec_sum_unique (mem_filter.mp hp).1 (mem_filter.mp hq).1
        ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    have hB : B.card ≤ 1 := card_le_one.mpr fun p hp q hq =>
      consec_sum_unique (mem_filter.mp hp).1 (mem_filter.mp hq).1
        ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    have hsub : consec T ⊆ E ∪ (A ∪ B) := by
      intro p hp
      simp only [E, A, B, mem_union, mem_filter, hp, true_and]
      tauto
    have h1 := card_le_card hsub
    have h2 := card_union_le E (A ∪ B)
    have h3 := card_union_le A B
    have h4 := card_le_consec T
    omega
  let Φ : ℝ × ℝ → Fin 2 → ℝ → ℝ := fun u j t =>
    if j = 0 then quad a h u.1 * quad a h t else quad b k u.2 * quad b k t
  have h := growth (k := 2) (by norm_num) (I := Set.univ) (fun x _ => Set.mem_univ x) (T ×ˢ T) E
    (filter_subset _ _) Φ ?_ ?_ (fun u j => if j = 0 then u.1 else u.2)
    (fun j => if j = 0 then X else Y) K ?_ ?_ 16 ?_ hE hs hsK
  · rw [card_product] at h
    calc T.card ^ 5 = T.card * T.card * T.card ^ (2 + 1) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  · intro u j
    by_cases hj : j = 0
    · simp only [Φ, hj, ite_true]; exact continuous_const.mul (quad_continuous a h)
    · simp only [Φ, hj, ite_false]; exact continuous_const.mul (quad_continuous b k)
  · intro u _ j
    by_cases hj : j = 0
    · simp only [Φ, hj, ite_true]; exact quad_mul_twoValued (quad_pos hh _).ne'
    · simp only [Φ, hj, ite_false]; exact quad_mul_twoValued (quad_pos hk _).ne'
  · intro j; split_ifs <;> assumption
  · intro u hu j x hx hxe
    obtain ⟨u1, u2⟩ := mem_product.mp hu
    by_cases hj : j = 0
    · simp only [Φ, hj, ite_true] at hxe ⊢; exact hX _ u1 _ hx hxe
    · simp only [Φ, hj, ite_false] at hxe ⊢; exact hY _ u2 _ hx hxe
  · intro S hS hval
    rcases S.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
    · simp
    have v1 : ∀ s ∈ S, ∀ s' ∈ S, quad a h s.1.1 * quad a h s.2.1 =
        quad a h s'.1.1 * quad a h s'.2.1 ∧ quad a h s.1.1 * quad a h s.2.2 =
        quad a h s'.1.1 * quad a h s'.2.2 := by
      intro s hs s' hs'
      simpa [Φ] using hval s hs s' hs' 0
    have v2 : ∀ s ∈ S, ∀ s' ∈ S, quad b k s.1.2 * quad b k s.2.1 =
        quad b k s'.1.2 * quad b k s'.2.1 ∧ quad b k s.1.2 * quad b k s.2.2 =
        quad b k s'.1.2 * quad b k s'.2.2 := by
      intro s hs s' hs'
      simpa [Φ] using hval s hs s' hs' 1
    have pa := fun t => quad_pos (a := a) hh t
    have pb := fun t => quad_pos (a := b) hk t
    have hp : quad a h s0.2.2 / quad a h s0.2.1 ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq (pa _).ne', quad_eq_iff]
      obtain ⟨h1, h2, -⟩ := mem_filter.mp (mem_product.mp (hS hs0)).2
      rintro (h | h)
      · exact (mem_consec.mp h1).2.2.1.ne' h
      · exact h2 (by linarith)
    obtain ⟨Z, hZ, hZmem⟩ := ratio_pairs (q := quad b k s0.2.2 / quad b k s0.2.1) hne
      (div_pos (pa _) (pa _)).ne' hp
    have hmem : ∀ s ∈ S, s.2 ∈ Z := by
      intro s hs
      refine hZmem s.2.1 s.2.2 ?_ ?_
      · obtain ⟨e1, e2⟩ := v1 s hs s0 hs0
        have q1 := pa s.1.1; have q2 := pa s0.1.1; have q3 := pa s0.2.1
        rw [div_mul_eq_mul_div, eq_div_iff q3.ne']
        refine mul_left_cancel₀ (mul_pos q1 q2).ne' ?_
        linear_combination quad a h s0.2.1 * quad a h s0.1.1 * e2 -
          quad a h s0.2.2 * quad a h s0.1.1 * e1
      · obtain ⟨e1, e2⟩ := v2 s hs s0 hs0
        have q1 := pb s.1.2; have q2 := pb s0.1.2; have q3 := pb s0.2.1
        rw [div_mul_eq_mul_div, eq_div_iff q3.ne']
        refine mul_left_cancel₀ (mul_pos q1 q2).ne' ?_
        linear_combination quad b k s0.2.1 * quad b k s0.1.2 * e2 -
          quad b k s0.2.2 * quad b k s0.1.2 * e1
    calc S.card ≤ (Z ×ˢ (univ : Finset (Bool × Bool))).card := by
          refine card_le_card_of_injOn
            (fun s => (s.2, decide (a ≤ s.1.1), decide (b ≤ s.1.2))) ?_ ?_
          · intro s hs; exact mem_product.mpr ⟨hmem s hs, mem_univ _⟩
          · intro s hs s' hs' hss
            simp only [Prod.mk.injEq, decide_eq_decide] at hss
            obtain ⟨h1, h2, h3⟩ := hss
            have e1 := (v1 s hs s' hs').1
            have e2 := (v2 s hs s' hs').1
            rw [← h1] at e1 e2
            have e1 := quad_eq_iff.mp (mul_right_cancel₀ (pa _).ne' e1)
            have e2 := quad_eq_iff.mp (mul_right_cancel₀ (pb _).ne' e2)
            refine Prod.ext (Prod.ext ?_ ?_) h1
            · rcases e1 with e | e
              · exact e
              · rcases le_or_gt a s.1.1 with g | g
                · have := h2.mp g; linarith
                · have := (not_congr h2).mp (not_le.mpr g); linarith [not_le.mp this]
            · rcases e2 with e | e
              · exact e
              · rcases le_or_gt b s.1.2 with g | g
                · have := h3.mp g; linarith
                · have := (not_congr h3).mp (not_le.mpr g); linarith [not_le.mp this]
      _ ≤ 4 * 4 := by
          rw [card_product]; exact Nat.mul_le_mul hZ (by simp)
      _ = 16 := rfl

end

end ErdosBalogDistinctCircumradii
