import Conjectures.Erdos1188CoveringSystems.Mertens
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Erdős–Ruzsa prime covers: basic prime sums

Mertens' first theorem in the form `|∑_{p ≤ n} log p / p - log n| ≤ 3` is imported from
`Erdos1188CoveringSystems` (`Sm_le`, `Sm_ge`).  From it we prove a discrete partial-summation
estimate `abel_bounds`: for a nonnegative nonincreasing weight `G` and a function `F` with
`F' = G(x)/x`,
`∑_{a < p ≤ b} (log p / p) G(p) = F(b) - F(a) + O(G(a))`.
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

/-- The error in Mertens' first theorem. -/
noncomputable def mErr (n : ℕ) : ℝ := Erdos1188CoveringSystems.Sm n - Real.log n

theorem mErr_le {n : ℕ} (hn : 1 ≤ n) : mErr n ≤ 3 := by
  have h := Erdos1188CoveringSystems.Sm_le n hn
  have : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num); linarith
  unfold mErr; linarith

theorem mErr_ge {n : ℕ} (hn : 1 ≤ n) : -3 ≤ mErr n := by
  have h := Erdos1188CoveringSystems.Sm_ge n hn
  unfold mErr; linarith

theorem aP_eq (n : ℕ) (hn : 1 ≤ n) :
    Erdos1188CoveringSystems.aP n =
      (Real.log n - Real.log (n - 1 : ℕ)) + (mErr n - mErr (n - 1)) := by
  unfold mErr Erdos1188CoveringSystems.Sm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ _ (m + 1)]
  ring

theorem sum_prime_eq_aP (a b : ℕ) (g : ℕ → ℝ) :
    ∑ p ∈ Ioc a b with p.Prime, Real.log p / p * g p =
      ∑ n ∈ Ioc a b, Erdos1188CoveringSystems.aP n * g n := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  unfold Erdos1188CoveringSystems.aP
  split_ifs <;> simp

/-- The Abel-summation remainder. -/
theorem abel_remainder {a : ℕ} (ha : 1 ≤ a) (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n)
    (hanti : ∀ n, a + 1 ≤ n → g (n + 1) ≤ g n) :
    ∀ b, a + 1 ≤ b →
      ∑ n ∈ Ioc a b, (mErr n - mErr (n - 1)) * g n ≤
          mErr b * g b - mErr a * g (a + 1) + 3 * (g (a + 1) - g b) ∧
        mErr b * g b - mErr a * g (a + 1) - 3 * (g (a + 1) - g b) ≤
          ∑ n ∈ Ioc a b, (mErr n - mErr (n - 1)) * g n := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base =>
    have : Ioc a (a + 1) = {a + 1} := by
      ext x; simp only [mem_Ioc, mem_singleton]; omega
    rw [this, sum_singleton]
    simp only [Nat.add_sub_cancel]
    constructor <;> linarith
  | succ b hb ih =>
    have hs : Ioc a (b + 1) = insert (b + 1) (Ioc a b) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    have hn : b + 1 ∉ Ioc a b := by simp
    rw [hs, sum_insert hn]
    simp only [Nat.add_sub_cancel]
    have h1 := mErr_le (n := b) (by omega)
    have h2 := mErr_ge (n := b) (by omega)
    have hgb := hanti b hb
    have hg1 := hg0 (b + 1)
    have k1 : 0 ≤ (3 - mErr b) * (g b - g (b + 1)) :=
      mul_nonneg (by linarith) (by linarith)
    have k2 : 0 ≤ (3 + mErr b) * (g b - g (b + 1)) :=
      mul_nonneg (by linarith) (by linarith)
    constructor <;> nlinarith [ih.1, ih.2]

theorem abel_remainder_abs {a b : ℕ} (ha : 1 ≤ a) (hab : a + 1 ≤ b) (g : ℕ → ℝ)
    (hg0 : ∀ n, 0 ≤ g n) (hanti : ∀ n, a + 1 ≤ n → g (n + 1) ≤ g n) :
    |∑ n ∈ Ioc a b, (mErr n - mErr (n - 1)) * g n| ≤ 6 * g (a + 1) := by
  obtain ⟨h1, h2⟩ := abel_remainder ha g hg0 hanti b hab
  have e1 := mErr_le (n := b) (by omega)
  have e2 := mErr_ge (n := b) (by omega)
  have e3 := mErr_le ha
  have e4 := mErr_ge ha
  have gb := hg0 b
  have ga := hg0 (a + 1)
  have k1 : mErr b * g b ≤ 3 * g b := by nlinarith
  have k2 : -3 * g b ≤ mErr b * g b := by nlinarith
  have k3 : -(mErr a * g (a + 1)) ≤ 3 * g (a + 1) := by nlinarith
  have k4 : -3 * g (a + 1) ≤ -(mErr a * g (a + 1)) := by nlinarith
  rw [abs_le]; constructor <;> linarith

/-- Comparison of one step with an antiderivative. -/
theorem step_bounds {G F : ℝ → ℝ} {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hG : AntitoneOn G (Set.Icc u v))
    (hF : ∀ x ∈ Set.Icc u v, HasDerivAt F (G x / x) x) :
    G v * (Real.log v - Real.log u) ≤ F v - F u ∧
      F v - F u ≤ G u * (Real.log v - Real.log u) := by
  have hxpos : ∀ x ∈ Set.Icc u v, 0 < x := fun x hx => lt_of_lt_of_le hu hx.1
  have hcont : ContinuousOn F (Set.Icc u v) := fun x hx =>
    (hF x hx).continuousAt.continuousWithinAt
  have hlog : ContinuousOn Real.log (Set.Icc u v) := fun x hx =>
    (Real.continuousAt_log (hxpos x hx).ne').continuousWithinAt
  have hint : interior (Set.Icc u v) = Set.Ioo u v := interior_Icc
  constructor
  · -- `F - G v * log` is monotone
    have hm : MonotoneOn (fun x => F x - G v * Real.log x) (Set.Icc u v) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v)
        (f' := fun x => G x / x - G v * x⁻¹)
      · exact hcont.sub (continuousOn_const.mul hlog)
      · intro x hx
        rw [hint] at hx
        have hx' : x ∈ Set.Icc u v := Set.Ioo_subset_Icc_self hx
        exact ((hF x hx').sub ((Real.hasDerivAt_log (hxpos x hx').ne').const_mul (G v)))
          |>.hasDerivWithinAt
      · intro x hx
        rw [hint] at hx
        have hx' : x ∈ Set.Icc u v := Set.Ioo_subset_Icc_self hx
        have := hG hx' (Set.right_mem_Icc.2 huv) hx.2.le
        have hp := hxpos x hx'
        rw [div_eq_mul_inv]
        nlinarith [inv_pos.2 hp]
    have := hm (Set.left_mem_Icc.2 huv) (Set.right_mem_Icc.2 huv) huv
    simp only at this
    nlinarith
  · have hm : MonotoneOn (fun x => G u * Real.log x - F x) (Set.Icc u v) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v)
        (f' := fun x => G u * x⁻¹ - G x / x)
      · exact (continuousOn_const.mul hlog).sub hcont
      · intro x hx
        rw [hint] at hx
        have hx' : x ∈ Set.Icc u v := Set.Ioo_subset_Icc_self hx
        exact (((Real.hasDerivAt_log (hxpos x hx').ne').const_mul (G u)).sub (hF x hx'))
          |>.hasDerivWithinAt
      · intro x hx
        rw [hint] at hx
        have hx' : x ∈ Set.Icc u v := Set.Ioo_subset_Icc_self hx
        have := hG (Set.left_mem_Icc.2 huv) hx' hx.1.le
        have hp := hxpos x hx'
        rw [div_eq_mul_inv]
        nlinarith [inv_pos.2 hp]
    have := hm (Set.left_mem_Icc.2 huv) (Set.right_mem_Icc.2 huv) huv
    simp only at this
    nlinarith

/-- **Discrete partial summation against Mertens' first theorem.** -/
theorem abel_bounds {a b : ℕ} (ha : 1 ≤ a) (hab : a + 1 ≤ b) (G F : ℝ → ℝ)
    (hG0 : ∀ x ∈ Set.Icc (a : ℝ) b, 0 ≤ G x)
    (hGanti : AntitoneOn G (Set.Icc (a : ℝ) b))
    (hF : ∀ x ∈ Set.Icc (a : ℝ) b, HasDerivAt F (G x / x) x) :
    F b - F a - 7 * G a ≤ ∑ p ∈ Ioc a b with p.Prime, Real.log p / p * G p ∧
      ∑ p ∈ Ioc a b with p.Prime, Real.log p / p * G p ≤ F b - F a + 6 * G a := by
  classical
  set g : ℕ → ℝ := fun n => if (n : ℝ) ∈ Set.Icc (a : ℝ) b then G n else 0 with hgdef
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have memI : ∀ n : ℕ, a ≤ n → n ≤ b → (n : ℝ) ∈ Set.Icc (a : ℝ) b := fun n h1 h2 =>
    ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hg0 : ∀ n, 0 ≤ g n := by
    intro n; simp only [hgdef]; split_ifs with h
    · exact hG0 _ h
    · exact le_rfl
  have hanti : ∀ n, a + 1 ≤ n → g (n + 1) ≤ g n := by
    intro n hn
    simp only [hgdef]
    by_cases h1 : n + 1 ≤ b
    · have A := memI n (by omega) (by omega)
      have B := memI (n + 1) (by omega) h1
      simp only [A, B, ↓reduceIte]
      exact hGanti A B (by push_cast; linarith)
    · have B : (((n + 1 : ℕ) : ℝ) ∈ Set.Icc (a : ℝ) b) = False := by
        apply eq_false; rintro ⟨_, h⟩; exact h1 (by exact_mod_cast h)
      simp only [B, ↓reduceIte]
      exact hg0 n
  have hgG : ∀ n ∈ Ioc a b, g n = G n := by
    intro n hn; rw [mem_Ioc] at hn
    simp only [hgdef, memI n (by omega) hn.2, ↓reduceIte]
  have hsum : ∑ p ∈ Ioc a b with p.Prime, Real.log p / p * G p =
      ∑ n ∈ Ioc a b, (Real.log n - Real.log (n - 1 : ℕ)) * G n +
        ∑ n ∈ Ioc a b, (mErr n - mErr (n - 1)) * g n := by
    rw [sum_prime_eq_aP, ← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    rw [hgG n hn, aP_eq n (by rw [mem_Ioc] at hn; omega)]; ring
  have hrem := abel_remainder_abs ha hab g hg0 hanti
  have hga1 : g (a + 1) ≤ G a := by
    rw [hgG (a + 1) (by simp; omega)]
    exact hGanti (memI a le_rfl (by omega)) (memI (a + 1) (by omega) hab) (by push_cast; linarith)
  -- steps
  have hstep : ∀ n ∈ Ioc a b,
      G n * (Real.log n - Real.log (n - 1 : ℕ)) ≤ F n - F (n - 1 : ℕ) ∧
        F n - F (n - 1 : ℕ) ≤ G (n - 1 : ℕ) * (Real.log n - Real.log (n - 1 : ℕ)) := by
    intro n hn
    rw [mem_Ioc] at hn
    have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      rw [hc]; have : (a:ℝ) + 1 ≤ n := (by exact_mod_cast hn.1); linarith
    have hle : ((n - 1 : ℕ) : ℝ) ≤ n := by rw [hc]; linarith
    have hsub : Set.Icc ((n - 1 : ℕ) : ℝ) n ⊆ Set.Icc (a : ℝ) b := by
      apply Set.Icc_subset_Icc
      · exact_mod_cast (show a ≤ n - 1 by omega)
      · exact_mod_cast hn.2
    exact step_bounds hpos hle (hGanti.mono hsub) (fun x hx => hF x (hsub hx))
  have hlogstep : ∀ n ∈ Ioc a b, 0 ≤ Real.log n - Real.log (n - 1 : ℕ) ∧
      Real.log n - Real.log (n - 1 : ℕ) ≤ 1 := by
    intro n hn
    rw [mem_Ioc] at hn
    have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    rw [hc]
    constructor
    · have := Real.log_le_log (by linarith) (show (n:ℝ) - 1 ≤ n by linarith); linarith
    · rw [← Real.log_div (by linarith) (by linarith)]
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < n / (n - 1) by
        apply div_pos <;> linarith)
      have h2 : (n:ℝ) / (n - 1) - 1 = 1 / (n - 1) := by
        have : (n:ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      have h3 : 1 / ((n:ℝ) - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
  have htel : ∑ n ∈ Ioc a b, (F n - F (n - 1 : ℕ)) = F b - F a := by
    have : ∀ m, a ≤ m → ∑ n ∈ Ioc a m, (F n - F (n - 1 : ℕ)) = F m - F a := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hs : Ioc a (m + 1) = insert (m + 1) (Ioc a m) := by
          ext x; simp only [mem_Ioc, mem_insert]; omega
        rw [hs, sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]; push_cast; ring
    exact this b (by omega)
  -- upper: ∑ G n Δ ≤ F b - F a
  have hup : ∑ n ∈ Ioc a b, (Real.log n - Real.log (n - 1 : ℕ)) * G n ≤ F b - F a := by
    rw [← htel]; apply sum_le_sum; intro n hn; rw [mul_comm]; exact (hstep n hn).1
  -- lower: ∑ G n Δ ≥ F b - F a - G a
  have hdiff : ∑ n ∈ Ioc a b, (G (n - 1 : ℕ) - G n) ≤ G a := by
    have : ∀ m, a ≤ m → m ≤ b → ∑ n ∈ Ioc a m, (G (n - 1 : ℕ) - G n) = G a - G m := by
      intro m hm hmb
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hs : Ioc a (m + 1) = insert (m + 1) (Ioc a m) := by
          ext x; simp only [mem_Ioc, mem_insert]; omega
        rw [hs, sum_insert (by simp), ih (by omega)]
        simp only [Nat.add_sub_cancel]; ring
    rw [this b (by omega) le_rfl]
    have := hG0 b (memI b (by omega) le_rfl); linarith
  have hlow : F b - F a - G a ≤
      ∑ n ∈ Ioc a b, (Real.log n - Real.log (n - 1 : ℕ)) * G n := by
    have h1 : ∑ n ∈ Ioc a b, (F n - F (n - 1 : ℕ)) - ∑ n ∈ Ioc a b, (G (n - 1 : ℕ) - G n) ≤
        ∑ n ∈ Ioc a b, (Real.log n - Real.log (n - 1 : ℕ)) * G n := by
      rw [← sum_sub_distrib]; apply sum_le_sum; intro n hn
      obtain ⟨_, s2⟩ := hstep n hn
      obtain ⟨l1, l2⟩ := hlogstep n hn
      have hmono : G n ≤ G (n - 1 : ℕ) := by
        rw [mem_Ioc] at hn
        have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        exact hGanti (memI (n - 1) (by omega) (by omega)) (memI n (by omega) hn.2)
          (by rw [hc]; linarith)
      nlinarith
    rw [htel] at h1; linarith
  rw [hsum]
  have := abs_le.1 hrem
  constructor <;> linarith [this.1, this.2]

end ErdosRuzsaPrimeCovers
