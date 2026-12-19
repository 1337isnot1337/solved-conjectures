import Conjectures.ZengUnscaledRoots

/-! # Two elementary root comparisons

Forward dilation moves roots toward zero. Backward dilation moves them
away from zero, even when the degree drops by one.
-/

open Polynomial Filter Set
open scoped Topology
noncomputable section
namespace ZengUnscaled


variable {q : ℝ} {n m : ℕ} {f g : ℝ → ℝ} {r : ℕ → ℝ}

def Far (n : ℕ) (g : ℝ → ℝ) : Prop := ∀ b : ℝ, ∃ x, b < x ∧ Sign n (g x)

theorem Roots.before (h : Roots q n f r) (h0 : 0 < q) (h1 : q < 1)
    (i : ℕ) (hi : i < n) : Sign i (f (q * r i)) := by
  refine h.gap i hi.le _ (mul_pos h0 (h.pos i hi)).le ?_
    (.inr (mul_lt_of_lt_one_left (h.pos i hi) h1))
  cases i with
  | zero => exact .inl rfl
  | succ i => exact .inr (h.sep i hi)

theorem Roots.after (h : Roots q n f r) (h0 : 0 < q) (h1 : q < 1)
    (i : ℕ) (hi : i < n) : Sign (i+1) (f (r i / q)) := by
  refine h.gap (i+1) hi _ (div_pos (h.pos i hi) h0).le (.inr ?_) ?_
  · exact (lt_div_iff₀ h0).mpr (mul_lt_of_lt_one_right (h.pos i hi) h1)
  · rcases (show i+1 ≤ n from hi).eq_or_lt with e | e
    · exact .inl e
    · exact .inr ((div_lt_iff₀ h0).mpr ((h.sep i e).trans_eq (mul_comm _ _)))

private def lower (q : ℝ) (r : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then 0 else r (i-1) / q

theorem Roots.forward (h : Roots q n f r) (h0 : 0 < q) (h1 : q < 1)
    (hm : n ≤ m) (hm' : m ≤ n+1) (hg : 0 < g 0) (hfar : Far m g)
    (a : ℝ → ℝ) (ha : ∀ x, 0 < x → 0 < a x) {t : ℝ} (ht : 0 < t)
    (he : ∀ x, t * g x = f x - a x * f (q*x)) :
    ∃ l u, Brackets q m g l u ∧ ∀ i < n, u i = r i := by
  obtain ⟨z, hz, hsz⟩ := hfar (lower q r n)
  let u (i : ℕ) := if i < n then r i else z
  have hu (i) (hi : i < n) : u i = r i := ite_eq_left hi
  refine ⟨lower q r, u, ⟨?_, ?_, ?_, ?_, ?_⟩, hu⟩
  · intro i hi
    cases i with
    | zero => simp [lower]
    | succ i =>
      simp only [lower, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      exact (div_pos (h.pos i (by omega)) h0).le
  · intro i hi
    by_cases hin : i < n
    · rw [hu i hin]
      cases i with
      | zero => simpa [lower] using h.pos 0 hin
      | succ i =>
        simp only [lower, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
        exact (div_lt_iff₀ h0).mpr ((h.sep i hin).trans_eq (mul_comm _ _))
    · have : i = n := by omega
      subst i
      simpa [u] using hz
  · intro i hi
    rw [hu i (by omega)]
    simp [lower, mul_div_cancel₀ _ h0.ne']
  · intro i hi
    cases i with
    | zero => simpa [lower, Sign] using hg
    | succ i =>
      simp only [lower, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      have hin : i < n := by omega
      apply Sign.of_mul _ ht
      rw [he, mul_div_cancel₀ _ h0.ne', h.root i hin, mul_zero, sub_zero]
      exact h.after h0 h1 i hin
  · intro i hi
    by_cases hin : i < n
    · rw [hu i hin]
      apply Sign.of_mul _ ht
      rw [he, h.root i hin, zero_sub, Sign.turn]
      exact (h.before h0 h1 i hin).mul (ha _ (h.pos i hin))
    · have hu' : u i = z := ite_eq_right hin
      rw [hu', show i+1 = m by omega]
      exact hsz

theorem Roots.backward (h : Roots q n f r) (h0 : 0 < q) (h1 : q < 1)
    (hm : m ≤ n) (hm' : n ≤ m+1) (hg : 0 < g 0) (hd : DegreeBound m g)
    (hfar : Far m g) {a : ℝ} (ha : 0 < a)
    (he : ∀ x, g x = f x - a * f (x/q)) :
    ∃ s, Roots q m g s ∧ ∀ i < m, r i < s i := by
  obtain ⟨z, hz, hsz⟩ := hfar (r (n-1))
  let u (i : ℕ) := if i+1 < n then q * r (i+1) else z
  have hb : Brackets q m g r u := by
    refine ⟨fun i hi => (h.pos i (hi.trans_le hm)).le, ?_, ?_, ?_, ?_⟩
    · intro i hi
      unfold u
      split_ifs with e
      · exact h.sep i e
      · rwa [show i = n-1 by omega]
    · intro i hi
      exact le_of_eq (ite_eq_left (hi.trans_le hm))
    · intro i hi
      have hin := hi.trans_le hm
      rw [he, h.root i hin, zero_sub, Sign.back]
      exact (h.after h0 h1 i hin).mul ha
    · intro i hi
      unfold u
      split_ifs with e
      · rw [he, mul_div_cancel_left₀ _ h0.ne', h.root _ e, mul_zero, sub_zero]
        exact h.before h0 h1 _ e
      · rwa [show i+1 = m by omega]
  obtain ⟨s, hs, hw⟩ := hb.realize h0 h1 hd hg
  exact ⟨s, hs, fun i hi => (hw i hi).1⟩

theorem Roots.shift (h : Roots q (n+1) f r) (h0 : 0 < q) (h1 : q < 1)
    (hg : 0 < g 0) (hd : DegreeBound n g)
    (he : ∀ x, x * g x = f (q*x) - f x) :
    ∃ s, Roots q n g s ∧ ∀ i < n, s i < r (i+1) := by
  have hb : Brackets q n g (fun i => r i / q) (fun i => r (i+1)) := by
    refine ⟨fun i hi => (div_pos (h.pos i (by omega)) h0).le, ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact (div_lt_iff₀ h0).mpr ((h.sep i (by omega)).trans_eq (mul_comm _ _))
    · intro i _
      rw [mul_div_cancel₀ _ h0.ne']
    · intro i hi
      have hin : i < n+1 := by omega
      apply Sign.of_mul _ (div_pos (h.pos i hin) h0)
      rw [he, mul_div_cancel₀ _ h0.ne', h.root _ hin, zero_sub, Sign.back]
      exact h.after h0 h1 _ hin
    · intro i hi
      apply Sign.of_mul _ (h.pos (i+1) (by omega))
      rw [he, h.root (i+1) (by omega), sub_zero]
      exact h.before h0 h1 _ (by omega)
  obtain ⟨s, hs, hw⟩ := hb.realize h0 h1 hd hg
  exact ⟨s, hs, fun i hi => (hw i hi).2⟩
end ZengUnscaled
