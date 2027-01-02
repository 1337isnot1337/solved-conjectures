import Conjectures.ErdosRuzsaPrimeCovers.Basic

/-!
# Prime sums over ranges

Consequences of Mertens' first theorem and of the partial summation lemma `abel_bounds`:
sums of `log p / p` and of `1/p` over ranges `a < p ≤ b`, and the weighted sum `∑ 2/((1 - log p / L) p)` used in the final
summation of the lower sieve.
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

theorem tel (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Ioc a b, (f n - f (n - 1)) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hs : Ioc a (m + 1) = insert (m + 1) (Ioc a m) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    rw [hs, sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]; ring

theorem logSum_Ioc {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log b - Real.log a - 6 ≤ ∑ p ∈ Ioc a b with p.Prime, Real.log p / p ∧
      ∑ p ∈ Ioc a b with p.Prime, Real.log p / p ≤ Real.log b - Real.log a + 6 := by
  have h : ∑ p ∈ Ioc a b with p.Prime, Real.log p / p =
      (Real.log b + mErr b) - (Real.log a + mErr a) := by
    have := sum_prime_eq_aP a b (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    rw [← tel (fun n => Real.log n + mErr n) hab]
    apply sum_congr rfl
    intro n hn
    rw [aP_eq n (by rw [mem_Ioc] at hn; omega)]; ring
  rw [h]
  have := mErr_le ha; have := mErr_ge ha
  have := mErr_le (le_trans ha hab); have := mErr_ge (le_trans ha hab)
  constructor <;> linarith

/-- Crude reciprocal sum bound. -/
theorem recSum_Ioc_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ Ioc a b with p.Prime, (1 : ℝ) / p ≤
      (Real.log b - Real.log a + 6) / Real.log a := by
  have hla : 0 < Real.log a := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  rw [le_div_iff₀ hla, sum_mul]
  refine le_trans ?_ (logSum_Ioc (by omega) hab).2
  apply sum_le_sum
  intro p hp
  simp only [mem_filter, mem_Ioc] at hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
  have : Real.log a ≤ Real.log p :=
    Real.log_le_log (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast hp.1.1.le)
  rw [div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right this hp0.le

/-- Crude lower bound for the reciprocal sum. -/
theorem recSum_Ioc_ge {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : 2 ≤ b) :
    (Real.log b - Real.log a - 6) / Real.log b ≤ ∑ p ∈ Ioc a b with p.Prime, (1 : ℝ) / p := by
  have hlb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  rw [div_le_iff₀ hlb, sum_mul]
  refine le_trans (logSum_Ioc ha hab).1 ?_
  apply sum_le_sum
  intro p hp
  simp only [mem_filter, mem_Ioc] at hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
  have : Real.log p ≤ Real.log b :=
    Real.log_le_log hp0 (by exact_mod_cast hp.1.2)
  rw [div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right this hp0.le

/-- The weight `G_L(x) = 2L / (log x (L - log x))`. -/
noncomputable def wG (L x : ℝ) : ℝ := 2 * L / (Real.log x * (L - Real.log x))

/-- Its antiderivative against `dx/x`. -/
noncomputable def wF (L x : ℝ) : ℝ := 2 * Real.log (Real.log x) - 2 * Real.log (L - Real.log x)

theorem wG_antitone {L a b : ℝ} (ha : 1 < a) (hb : 2 * Real.log b ≤ L) :
    AntitoneOn (wG L) (Set.Icc a b) := by
  intro x hx y hy hxy
  have hx0 : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
  have hly : Real.log y ≤ Real.log b := Real.log_le_log (by linarith [hy.1]) hy.2
  have hlxy : Real.log x ≤ Real.log y := Real.log_le_log (by linarith [hx.1]) hxy
  have hL : 0 < L := by linarith
  unfold wG
  apply div_le_div_of_nonneg_left (by linarith)
  · apply mul_pos hx0; linarith
  · nlinarith

theorem wG_nonneg {L x : ℝ} (hx : 1 < x) (hb : 2 * Real.log x ≤ L) : 0 ≤ wG L x := by
  have hx0 : 0 < Real.log x := Real.log_pos hx
  unfold wG
  apply div_nonneg (by linarith)
  apply mul_nonneg hx0.le; linarith

theorem wF_hasDeriv {L x : ℝ} (hx : 1 < x) (hb : 2 * Real.log x ≤ L) :
    HasDerivAt (wF L) (wG L x / x) x := by
  have hx0 : 0 < Real.log x := Real.log_pos hx
  have hLx : 0 < L - Real.log x := by linarith
  have h1 := ((Real.hasDerivAt_log (show x ≠ 0 by linarith)).log hx0.ne').const_mul 2
  have h2 := (((Real.hasDerivAt_log (show x ≠ 0 by linarith)).const_sub L).log
    hLx.ne').const_mul 2
  unfold wF
  convert h1.sub h2 using 1
  unfold wG
  field_simp
  ring

/-- The weighted sum of the final summation, with `t = log p / L`. -/
theorem weighted_sum_le {L : ℝ} {a b : ℕ} (ha : 2 ≤ a) (hab : a + 1 ≤ b)
    (hb : 2 * Real.log b ≤ L) :
    ∑ p ∈ Ioc a b with p.Prime, 2 / ((1 - Real.log p / L) * p) ≤
      wF L b - wF L a + 6 * wG L a := by
  have ha1 : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have hbl : ∀ x ∈ Set.Icc (a : ℝ) b, 2 * Real.log x ≤ L := fun x hx =>
    le_trans (by have := Real.log_le_log (by linarith [hx.1]) hx.2; linarith) hb
  have key := abel_bounds (a := a) (b := b) (by omega) hab (wG L) (wF L)
    (fun x hx => wG_nonneg (by linarith [hx.1]) (hbl x hx))
    (wG_antitone ha1 hb) (fun x hx => wF_hasDeriv (by linarith [hx.1]) (hbl x hx))
  refine le_trans (le_of_eq ?_) key.2
  apply sum_congr rfl
  intro p hp
  simp only [mem_filter, mem_Ioc] at hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.2.one_lt
  have hpl := hbl p ⟨by exact_mod_cast hp.1.1.le, by exact_mod_cast hp.1.2⟩
  have hl0 : 0 < Real.log p := Real.log_pos hp1
  have hL : 0 < L := by linarith
  have hLp : L - Real.log p ≠ 0 := by intro h; linarith
  unfold wG
  rw [show 1 - Real.log p / L = (L - Real.log p) / L by field_simp]
  field_simp

end ErdosRuzsaPrimeCovers
