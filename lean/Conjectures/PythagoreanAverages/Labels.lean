import Conjectures.PythagoreanAverages.Residues
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Pythagorean averages: labels modulo a prime and divisibility bounds

For three distinct forms and a prime `p`, a residue pair different from `(0, 0)` receives the
label of the form that vanishes there.  The file bounds the label frequencies and the number
of points of the square or the triangle at which a form is divisible by `p`, `p²` or `p^(2k)`.
-/

namespace PythagoreanAverages

open Finset

theorem eval_modEq (a : Quad) {p : ℕ} {x y : ℕ × ℕ} (h1 : x.1 ≡ y.1 [MOD p])
    (h2 : x.2 ≡ y.2 [MOD p]) :
    (p : ℤ) ∣ a.eval x.1 x.2 ↔ (p : ℤ) ∣ a.eval y.1 y.2 := by
  have e1 : (x.1 : ℤ) ≡ y.1 [ZMOD p] := Int.natCast_modEq_iff.mpr h1
  have e2 : (x.2 : ℤ) ≡ y.2 [ZMOD p] := Int.natCast_modEq_iff.mpr h2
  have e3 : a.eval x.1 x.2 ≡ a.eval y.1 y.2 [ZMOD p] := by
    cases a <;> simp only [Quad.eval]
    · exact e1.mul e2
    · exact (e1.pow 2).sub (e2.pow 2)
    · exact (e1.pow 2).add (e2.pow 2)
    · exact (e1.pow 2).sub ((e2.pow 2).mul_left 4)
  exact e3.dvd_iff

theorem dvd_of_dvd_mul_sq {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) {k : ℕ} (hk : 0 < k) (hk7 : k < 7)
    {n : ℕ} (h : (p : ℤ) ∣ k * (n : ℤ) ^ 2) : p ∣ n := by
  have h1 : p ∣ k * n ^ 2 := by exact_mod_cast h
  rcases hp.dvd_mul.mp h1 with h2 | h2
  · exact absurd (Nat.le_of_dvd hk h2) (by omega)
  · exact hp.dvd_of_dvd_pow h2

theorem dvd_both_of_coef {a : Quad} (ha : a ≠ .mul) {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    {m n : ℕ} (h : (p : ℤ) ∣ a.eval m n) (hmn : p ∣ m ∨ p ∣ n) : p ∣ m ∧ p ∣ n := by
  rcases hmn with h1 | h1
  · refine ⟨h1, ?_⟩
    have h2 : (p : ℤ) ∣ (m : ℤ) ^ 2 := dvd_pow (by exact_mod_cast h1) two_ne_zero
    cases a
    · exact absurd rfl ha
    · refine dvd_of_dvd_mul_sq hp hp7 (k := 1) (by norm_num) (by norm_num) ?_
      have := dvd_sub h2 h; simp only [Quad.eval] at this; convert this using 1; push_cast; ring
    · refine dvd_of_dvd_mul_sq hp hp7 (k := 1) (by norm_num) (by norm_num) ?_
      have := dvd_sub h h2; simp only [Quad.eval] at this; convert this using 1; push_cast; ring
    · refine dvd_of_dvd_mul_sq hp hp7 (k := 4) (by norm_num) (by norm_num) ?_
      have := dvd_sub h2 h; simp only [Quad.eval] at this; convert this using 1; push_cast; ring
  · refine ⟨?_, h1⟩
    have h2 : (p : ℤ) ∣ (n : ℤ) ^ 2 := dvd_pow (by exact_mod_cast h1) two_ne_zero
    refine dvd_of_dvd_mul_sq hp hp7 (k := 1) (by norm_num) (by norm_num) ?_
    rw [Quad.eval_eq ha] at h
    have := dvd_add h (h2.mul_left a.coef)
    convert this using 1; push_cast; ring

/-- Two distinct forms have no common projective root modulo a prime `p ≥ 7`. -/
theorem dvd_both {a b : Quad} (hab : a ≠ b) {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) {m n : ℕ}
    (ha : (p : ℤ) ∣ a.eval m n) (hb : (p : ℤ) ∣ b.eval m n) : p ∣ m ∧ p ∣ n := by
  have hmul : ∀ c : Quad, c ≠ .mul → (p : ℤ) ∣ c.eval m n → (p : ℤ) ∣ Quad.mul.eval m n →
      p ∣ m ∧ p ∣ n := by
    intro c hc h1 h2
    refine dvd_both_of_coef hc hp hp7 h1 ?_
    have : p ∣ m * n := by simp only [Quad.eval] at h2; exact_mod_cast h2
    exact hp.dvd_mul.mp this
  have hk : ∀ c : Quad, c ≠ .mul → (p : ℤ) ∣ c.eval m n → ∀ k : ℕ, 0 < k → k < 7 →
      (p : ℤ) ∣ k * (n : ℤ) ^ 2 → p ∣ m ∧ p ∣ n := fun c hc h1 k h2 h3 h4 =>
    dvd_both_of_coef hc hp hp7 h1 (Or.inr (dvd_of_dvd_mul_sq hp hp7 h2 h3 h4))
  cases a <;> cases b
  case mul.mul => exact absurd rfl hab
  case sub.sub => exact absurd rfl hab
  case add.add => exact absurd rfl hab
  case sub4.sub4 => exact absurd rfl hab
  case mul.sub => exact hmul _ (by decide) hb ha
  case mul.add => exact hmul _ (by decide) hb ha
  case mul.sub4 => exact hmul _ (by decide) hb ha
  case sub.mul => exact hmul _ (by decide) ha hb
  case add.mul => exact hmul _ (by decide) ha hb
  case sub4.mul => exact hmul _ (by decide) ha hb
  case sub.add =>
    refine hk _ (by decide) ha 2 (by norm_num) (by norm_num) ?_
    have := dvd_sub hb ha; simp only [Quad.eval] at this; convert this using 1; push_cast; ring
  case add.sub =>
    refine hk _ (by decide) ha 2 (by norm_num) (by norm_num) ?_
    have := dvd_sub ha hb; simp only [Quad.eval] at this; convert this using 1; push_cast; ring
  case sub.sub4 =>
    refine hk _ (by decide) ha 3 (by norm_num) (by norm_num) ?_
    have := dvd_sub ha hb; simp only [Quad.eval] at this; convert this using 1; push_cast; ring
  case sub4.sub =>
    refine hk _ (by decide) ha 3 (by norm_num) (by norm_num) ?_
    have := dvd_sub hb ha; simp only [Quad.eval] at this; convert this using 1; push_cast; ring
  case add.sub4 =>
    refine hk _ (by decide) ha 5 (by norm_num) (by norm_num) ?_
    have := dvd_sub ha hb; simp only [Quad.eval] at this; convert this using 1; push_cast; ring
  case sub4.add =>
    refine hk _ (by decide) ha 5 (by norm_num) (by norm_num) ?_
    have := dvd_sub hb ha; simp only [Quad.eval] at this; convert this using 1; push_cast; ring

/-- The label of a point modulo `p`: `0` if both coordinates vanish or no form vanishes, and
`j + 1` if the form with index `j` vanishes at a nonzero residue pair. -/
def label (q : Fin 3 → Quad) (p : ℕ) (x : ℕ × ℕ) : Fin 4 :=
  if p ∣ x.1 ∧ p ∣ x.2 then 0
  else if (p : ℤ) ∣ (q 0).eval x.1 x.2 then 1
  else if (p : ℤ) ∣ (q 1).eval x.1 x.2 then 2
  else if (p : ℤ) ∣ (q 2).eval x.1 x.2 then 3
  else 0

theorem label_eq_succ_iff {q : Fin 3 → Quad} (hq : Function.Injective q) {p : ℕ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (x : ℕ × ℕ) (j : Fin 3) :
    label q p x = j.succ ↔ ¬(p ∣ x.1 ∧ p ∣ x.2) ∧ (p : ℤ) ∣ (q j).eval x.1 x.2 := by
  by_cases h0 : p ∣ x.1 ∧ p ∣ x.2
  · simp only [label, h0, and_self, ite_true, not_true, false_and, iff_false]
    exact (Fin.succ_ne_zero j).symm
  have hd : ∀ i j : Fin 3, i ≠ j → (p : ℤ) ∣ (q i).eval x.1 x.2 →
      ¬ (p : ℤ) ∣ (q j).eval x.1 x.2 := fun i j hij hi hj =>
    h0 (dvd_both (hq.ne hij) hp hp7 hi hj)
  have h01 := hd 0 1 (by decide)
  have h02 := hd 0 2 (by decide)
  have h12 := hd 1 2 (by decide)
  simp only [label, h0, ite_false, not_false_iff, true_and]
  by_cases a0 : (p : ℤ) ∣ (q 0).eval x.1 x.2 <;> by_cases a1 : (p : ℤ) ∣ (q 1).eval x.1 x.2 <;>
    by_cases a2 : (p : ℤ) ∣ (q 2).eval x.1 x.2 <;> fin_cases j <;> simp_all

theorem label_congr (q : Fin 3 → Quad) {p : ℕ} {x y : ℕ × ℕ} (h1 : x.1 ≡ y.1 [MOD p])
    (h2 : x.2 ≡ y.2 [MOD p]) : label q p x = label q p y := by
  unfold label
  simp only [eval_modEq _ h1 h2, h1.dvd_iff dvd_rfl, h2.dvd_iff dvd_rfl]

theorem per_label (q : Fin 3 → Quad) (p : ℕ) (g : Fin 4 → ℝ) : Per p fun x => g (label q p x) :=
  fun _ _ h1 h2 => by simp only [label_congr q h1 h2]

/-- The frequency of a label under the uniform residue law. -/
noncomputable def freq (q : Fin 3 → Quad) (p : ℕ) (j : Fin 4) : ℝ :=
  resAvg p fun x => if label q p x = j then 1 else 0

theorem freq_nonneg (q : Fin 3 → Quad) (p : ℕ) (j : Fin 4) : 0 ≤ freq q p j :=
  resAvg_nonneg _ fun x => by split_ifs <;> norm_num

theorem resAvg_label (q : Fin 3 → Quad) (p : ℕ) (g : Fin 4 → ℝ) :
    resAvg p (fun x => g (label q p x)) = ∑ j, freq q p j * g j := by
  simp only [freq, resAvg, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp

theorem sum_freq (q : Fin 3 → Quad) {p : ℕ} (hp : 0 < p) : ∑ j, freq q p j = 1 := by
  have h := resAvg_label q p fun _ => 1
  simp only [mul_one] at h
  rw [← h, resAvg]
  have : (p : ℝ) ≠ 0 := by positivity
  simp only [sum_const, card_product, card_range, nsmul_eq_mul, mul_one]
  push_cast; field_simp

theorem card_eval_dvd_box_le (a : Quad) {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ((box N).filter fun x => (p : ℤ) ∣ a.eval x.1 x.2).card ≤ N * (2 * (N / p + 1)) := by
  by_cases ha : a = .mul
  · subst ha
    have hU : (box N).filter (fun x => (p : ℤ) ∣ Quad.mul.eval x.1 x.2) ⊆
        (box N).filter (fun x => p ∣ x.1) ∪ (box N).filter (fun x => p ∣ x.2) := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.mp hx
      have h3 : p ∣ x.1 * x.2 := by simp only [Quad.eval] at h2; exact_mod_cast h2
      rcases hp.dvd_mul.mp h3 with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨h1, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h1, h⟩)
    have h1 := (card_le_card hU).trans (card_union_le _ _)
    have h2 := card_dvd_fst N p
    have h3 := card_dvd_snd N p
    nlinarith
  · exact card_prime_dvd_le ha hp N

theorem freq_le {q : Fin 3 → Quad} (hq : Function.Injective q) {p : ℕ} (hp : p.Prime)
    (hp7 : 7 ≤ p) (j : Fin 3) : freq q p j.succ ≤ 4 / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [freq, resAvg_eq_box hp.pos (per_label q p fun i => if i = j.succ then 1 else 0),
    div_le_div_iff₀ (by positivity) hp0, sum_boole]
  have h1 : ((box p).filter fun x => label q p x = j.succ).card ≤ 4 * p := by
    refine (card_le_card (monotone_filter_right _ fun x _ h =>
      ((label_eq_succ_iff hq hp hp7 x j).mp h).2)).trans ?_
    have := card_eval_dvd_box_le (q j) hp p
    rw [Nat.div_self hp.pos] at this
    linarith
  have h2 : (((box p).filter fun x => label q p x = j.succ).card : ℝ) ≤ 4 * p := by
    exact_mod_cast h1
  nlinarith

theorem le_freq {q : Fin 3 → Quad} (hq : Function.Injective q) {p : ℕ} (hp : p.Prime)
    (hp7 : 7 ≤ p) (j : Fin 3) (hj : q j ≠ .add) : 1 / (2 * p) ≤ freq q p j.succ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (7 : ℝ) ≤ p := by exact_mod_cast hp7
  rw [freq, resAvg, div_le_div_iff₀ (by positivity) (by positivity), sum_boole]
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ : ∃ g : ℕ → ℕ × ℕ, (∀ y ∈ Ico 1 p, g y ∈ range p ×ˢ range p) ∧
      (∀ y ∈ Ico 1 p, ¬ (p ∣ (g y).1 ∧ p ∣ (g y).2)) ∧
      (∀ y ∈ Ico 1 p, (p : ℤ) ∣ (q j).eval (g y).1 (g y).2) ∧
      Set.InjOn g (Ico 1 p : Finset ℕ) := by
    have hnd : ∀ y ∈ Ico 1 p, ¬ p ∣ y := fun y hy h => by
      have := Nat.le_of_dvd (mem_Ico.mp hy).1 h
      have := (mem_Ico.mp hy).2
      omega
    cases hqj : q j
    · refine ⟨fun y => (y, 0), ?_, ?_, ?_, ?_⟩
      · intro y hy; have := mem_Ico.mp hy; simp; omega
      · intro y hy h; exact hnd y hy h.1
      · intro y _; simp [Quad.eval]
      · intro a _ b _ h; simpa using h
    · refine ⟨fun y => (y, y), ?_, ?_, ?_, ?_⟩
      · intro y hy; have := mem_Ico.mp hy; simp; omega
      · intro y hy h; exact hnd y hy h.1
      · intro y _; simp [Quad.eval]
      · intro a _ b _ h; simpa using h
    · exact absurd hqj hj
    · refine ⟨fun y => (2 * y % p, y), ?_, ?_, ?_, ?_⟩
      · intro y hy; have := mem_Ico.mp hy; simp [Nat.mod_lt _ hp.pos]; omega
      · intro y hy h; exact hnd y hy h.2
      · intro y _
        refine (eval_modEq .sub4 (p := p) (x := (2 * y % p, y)) (y := (2 * y, y))
          (Nat.mod_modEq _ _) rfl).mpr ?_
        have : Quad.sub4.eval ((2 * y : ℕ) : ℤ) (y : ℤ) = 0 := by
          simp only [Quad.eval]; push_cast; ring
        simp only [this, dvd_zero]
      · intro a _ b _ h; exact (Prod.ext_iff.mp h).2
  have h1 : p - 1 ≤ ((range p ×ˢ range p).filter fun x => label q p x = j.succ).card := by
    have := card_le_card_of_injOn g (s := Ico 1 p)
      (t := (range p ×ˢ range p).filter fun x => label q p x = j.succ)
      (fun y hy => mem_filter.mpr ⟨hg1 y hy,
        (label_eq_succ_iff hq hp hp7 _ j).mpr ⟨hg2 y hy, hg3 y hy⟩⟩) hg4
    simpa using this
  have h2 : (p : ℝ) - 1 ≤ (((range p ×ˢ range p).filter fun x => label q p x = j.succ).card : ℝ) := by
    have : p ≤ ((range p ×ˢ range p).filter fun x => label q p x = j.succ).card + 1 := by omega
    have : (p : ℝ) ≤ (((range p ×ˢ range p).filter fun x => label q p x = j.succ).card : ℝ) + 1 := by
      exact_mod_cast this
    linarith
  nlinarith

end PythagoreanAverages
