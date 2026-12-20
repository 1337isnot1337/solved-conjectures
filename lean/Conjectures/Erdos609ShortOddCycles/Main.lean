import Conjectures.Erdos609ShortOddCycles.Construction
import Conjectures.Erdos609ShortOddCycles.Prob
import Conjectures.Erdos609ShortOddCycles.Cauchy
import Conjectures.Erdos609ShortOddCycles.Consts
import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

/-!
# Erdős 609: a quadratic bound for a shortest monochromatic odd cycle

Assembly of `results/erdos-609-short-odd-cycles/PROOF.md`.

* `exists_short_odd_cycle_of_cover`: if `k ≥ 1` graphs on `2^k + 1` vertices cover all pairs,
  then one of them has an odd cycle of length at most `16384 k²`.
* `erdos609_short_odd_cycle`: every `k`-colouring of the edges of the complete graph on
  `2^k + 1` vertices has a monochromatic odd cycle of length at most `16384 k²`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Erdos609ShortOddCycles

open Matrix Finset SimpleGraph

theorem max_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : max a b ^ 2 = max (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha h 2)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb h 2)]

/-- **Covering form.** If `k ≥ 1` simple graphs on `2^k + 1` vertices cover every pair of
distinct vertices, then one of them contains an odd cycle of length at most `16384 k²`. -/
theorem exists_short_odd_cycle_of_cover {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (hk : 1 ≤ k) (hV : Fintype.card V = 2 ^ k + 1) (G : Fin k → SimpleGraph V)
    (hcover : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y) :
    ∃ i : Fin k, ∃ v : V, ∃ c : (G i).Walk v v,
      c.IsCycle ∧ Odd c.length ∧ c.length ≤ 16384 * k ^ 2 := by
  by_contra hcon
  have hno : ∀ i v (c : (G i).Walk v v), c.IsCycle → Odd c.length →
      2 * (8192 * k ^ 2) < c.length := by
    intro i v c hc ho
    by_contra hle
    exact hcon ⟨i, v, c, hc, ho, by omega⟩
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hV]; positivity)
  set p := pk k with hpdef
  have hp0 : 0 < p := pk_pos hk
  have hp1 : p ≤ 1 := pk_le_one k
  set βc := (1 - p ^ 2) / p with hβdef
  have hβ0 : 0 ≤ βc := beta_nonneg hk
  have hβle : βc ≤ 1 / (480 * k) := beta_le hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  -- the weights
  have hN : (Fintype.card V : ℝ) ≤ 2 ^ (k + 1) := by
    rw [hV]; push_cast
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ]; linarith
  obtain ⟨lv', hlv⟩ := exists_levels k hk hN (fun i x z => mu (G i) p x z)
    (fun i x z => mu_nonneg hp0.le x z) (fun i x => mu_self hp0.le hp1 x)
  set lv : Fin k → V → ℕ := fun i z => (lv' i z : ℕ) with hlvdef
  set δ := p ^ (2 * (8192 * k ^ 2)) with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hX : ∀ i z, ((2 : ℝ) ^ lv i z) ^ 2 ≤ ((2 : ℝ) ^ (k + 1)) ^ 2 := by
    intro i z
    have : lv i z ≤ k + 1 := Nat.lt_succ_iff.mp (lv' i z).isLt
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) this) 2
  have hs : ∀ i, ∑ z, ((2 : ℝ) ^ lv i z) ^ 2 * δ ≤ 1 / 4 := by
    intro i
    calc ∑ z, ((2 : ℝ) ^ lv i z) ^ 2 * δ ≤ ∑ _z : V, ((2 : ℝ) ^ (k + 1)) ^ 2 * δ :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hX i z) hδ0
      _ = (Fintype.card V : ℝ) * (((2 : ℝ) ^ (k + 1)) ^ 2 * δ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 2 ^ (k + 1) * (((2 : ℝ) ^ (k + 1)) ^ 2 * δ) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
      _ ≤ 1 / 4 := small_le hk
  -- the row estimates
  have hrow : ∀ i x, 0 < nn G p lv i x ∧
      (∑ z, (Fv (G i) p (lv i) true x z ^ 2 + Fv (G i) p (lv i) false x z ^ 2)) /
        (2 * nn G p lv i x) ≤ Yf (k + 1) (mu (G i) p x) (lv' i) := by
    intro i x
    set a : V → ℝ := fun z => ((2 : ℝ) ^ (lv' i z : ℕ) * mu (G i) p x z) ^ 2 with ha
    set s : V → ℝ := fun z => ((2 : ℝ) ^ lv i z) ^ 2 * δ with hsdef
    have hpt : ∀ z, Fv (G i) p (lv i) true x z ^ 2 + Fv (G i) p (lv i) false x z ^ 2 ≤
        a z + s z ∧ a z - s z ≤ |uv (G i) p (lv i) x z| := by
      intro z
      have hm := max_min_aux (pw_small (G := G i) hp0.le hp1 (hno i) x z)
      have hmu : mu (G i) p x z ^ 2 =
          max (pw (G i) p false x z ^ 2) (pw (G i) p true x z ^ 2) :=
        max_sq (pw_nonneg hp0.le _ _ _) (pw_nonneg hp0.le _ _ _)
      have hX0 : (0 : ℝ) ≤ ((2 : ℝ) ^ lv i z) ^ 2 := by positivity
      simp only [ha, hsdef, Fv_sq, mul_pow, hmu, uv, abs_mul, abs_of_nonneg hX0]
      constructor
      · have := mul_le_mul_of_nonneg_left hm.1 hX0
        simp only [hlvdef] at this ⊢
        nlinarith
      · have := mul_le_mul_of_nonneg_left hm.2 hX0
        simp only [hlvdef] at this ⊢
        nlinarith
    have hnz : ∀ z, a z - s z ≤ nn G p lv i x := by
      intro z
      refine (hpt z).2.trans ?_
      apply Real.abs_le_sqrt
      exact Finset.single_le_sum (f := fun z => uv (G i) p (lv i) x z ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ z)
    have hx0 : 1 ≤ a x := by
      simp only [ha, mu_self hp0.le hp1 x, mul_one]
      exact one_le_pow₀ (one_le_pow₀ (by norm_num))
    obtain ⟨hpos, hle⟩ := row_est a s (fun z => sq_nonneg _) (fun z => by positivity) (hs i)
      x hx0 _ hnz
    refine ⟨hpos, le_trans ?_ hle⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => (hpt z).1
  -- the Cauchy factorization
  obtain ⟨M, B, hB⟩ := cauchy_factor_all (fun i x => nn G p lv i x) (fun i x => (hrow i x).1)
  set Bs : Fin k → Fin M → V → ℝ := fun i j x => Real.sqrt βc * B i j x with hBsdef
  have hBs : ∀ i x y, (1 - p ^ 2) / p / (nn G p lv i x + nn G p lv i y) =
      ∑ j, Bs i j x * Bs i j y := by
    intro i x y
    rw [div_eq_mul_one_div, hB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := Real.mul_self_sqrt hβ0
    simp only [hBsdef]
    rw [← hβdef]
    linear_combination (B i j x * B i j y) * this.symm
  have hn : ∀ i x, 0 < nn G p lv i x := fun i x => (hrow i x).1
  -- the costs
  have hcost : ∀ x, ∑ i, rr G p lv Bs i x ≤ 1 / 8 := by
    intro x
    have h1 : ∀ i, rr G p lv Bs i x ≤ βc * Yf (k + 1) (mu (G i) p x) (lv' i) := by
      intro i
      rw [rr_eq hBs, ← hβdef]
      calc βc / (nn G p lv i x + nn G p lv i x) *
            ∑ z, (Fv (G i) p (lv i) true x z ^ 2 + Fv (G i) p (lv i) false x z ^ 2)
          = βc * ((∑ z, (Fv (G i) p (lv i) true x z ^ 2 + Fv (G i) p (lv i) false x z ^ 2)) /
            (2 * nn G p lv i x)) := by ring
        _ ≤ βc * Yf (k + 1) (mu (G i) p x) (lv' i) :=
            mul_le_mul_of_nonneg_left (hrow i x).2 hβ0
    have hY : ∑ i, Yf (k + 1) (mu (G i) p x) (lv' i) ≤ 60 * k := hlv x
    calc ∑ i, rr G p lv Bs i x ≤ ∑ i, βc * Yf (k + 1) (mu (G i) p x) (lv' i) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = βc * ∑ i, Yf (k + 1) (mu (G i) p x) (lv' i) := by rw [Finset.mul_sum]
      _ ≤ βc * (60 * k) := mul_le_mul_of_nonneg_left hY hβ0
      _ ≤ 1 / (480 * k) * (60 * k) := mul_le_mul_of_nonneg_right hβle (by positivity)
      _ = 1 / 8 := by field_simp; ring
  have hcard := card_le_of_factorization (ι := Fin k) (I := Idx V M) (V := V)
    (fun i x y => (G i).Adj x y) hcover (OmS V M)
    (by simp [OmS, Fintype.card_pos]) (PP G p lv M) (AA G p lv Bs) (BB G p lv Bs)
    (rr G p lv Bs) (PP_transpose hn) (PP_idem hn) (PP_supp hn) (PP_trace hn)
    (fun i x y h => PP_edge hn hp0 hBs i h) (bnd_AA) (bnd_BB) (rr_nonneg) hcost
  rw [Fintype.card_fin, hV] at hcard
  omega

/-- **Main theorem** (Erdős–Graham, question (iii) of Erdős problem 609, upper estimate).
For every `k ≥ 1`, every colouring of the edges of the complete graph on `2^k + 1` vertices
with `k` colours contains a monochromatic odd cycle of length at most `16384 k²`. -/
theorem erdos609_short_odd_cycle {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (hk : 1 ≤ k)
    (hV : Fintype.card V = 2 ^ k + 1) (C : TopEdgeLabeling V (Fin k)) :
    ∃ i : Fin k, ∃ v : V, ∃ c : (C.labelGraph i).Walk v v,
      c.IsCycle ∧ Odd c.length ∧ c.length ≤ 16384 * k ^ 2 :=
  exists_short_odd_cycle_of_cover k hk hV (fun i => C.labelGraph i)
    (fun x y hxy => ⟨C.get x y hxy, (TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, rfl⟩⟩)

end Erdos609ShortOddCycles
