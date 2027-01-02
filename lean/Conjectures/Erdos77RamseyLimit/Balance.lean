import Conjectures.Erdos77RamseyLimit.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.TFAE

/-!
# Balanced near-extremal graphs

The equivalence of the subexponential threshold gap, closeness of the two statistics in
logarithmic density, and the existence of a logarithmically dense sequence of balanced
near-maximizers of the chromatic ratio; the obstruction on whole intervals when these fail; and
the consequences for the two convergence questions.
-/

set_option linter.unusedSectionVars false

namespace Erdos77RamseyLimit

open Filter Topology Finset

/-- The third condition: increasing orders whose consecutive logarithms have ratio tending to one,
with graphs asymptotically attaining `f` for which `χ ω` is asymptotic to the order. -/
def BalancedSequence : Prop :=
  ∃ (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))), StrictMono n ∧
    Tendsto (fun i => lg (n (i + 1)) / lg (n i)) atTop (𝓝 1) ∧
    Tendsto (fun i => ((chi (G i) : ℝ) / (G i).cliqueNum) / f (n i)) atTop (𝓝 1) ∧
    Tendsto (fun i => ((chi (G i) : ℝ) * (G i).cliqueNum) / n i) atTop (𝓝 1)

theorem f_pos {n : ℕ} (hn : 1 ≤ n) : 0 < f n := by
  have h1 := (common_estimate hn).2.1
  have h2 : (0 : ℝ) < p n := by exact_mod_cast one_le_p hn
  have h3 : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : 0 < f n / n := lt_of_lt_of_le (by positivity) h1
  exact (div_pos_iff_of_pos_right h3).1 h4

theorem balanced_of_close (hc : CloseInDensity) : BalancedSequence := by
  obtain ⟨n, hmono, hn2, hratio, hψ⟩ := exists_good_sequence (fun n => B n - rowA.W n) (by
    intro δ hδ
    refine ((hc (δ / 2) (by linarith)).union (rowA.density (half_pos hδ))).mono fun n hn => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union, rowA_D] at hn ⊢
    by_contra hno
    push Not at hno
    have := abs_sub_le (B n) (A n) (rowA.W n)
    rw [abs_sub_comm (B n) (A n)] at this
    linarith)
  choose G hG using fun i => exists_h (n i)
  refine ⟨n, G, hmono, hratio, ?_⟩
  have hW : ∀ i, 1 / 9 ≤ rowA.W (n i) := fun i => rowA.W_ge (hn2 i)
  -- `s = h √(f / n)` tends to one
  have hs : Tendsto (fun i => h (n i) * √(f (n i) / n i)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun i => h (n i) * √(f (n i) / n i) - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun i => ?_) (by simpa using hψ.abs.const_mul 9)
      have h2 : (0 : ℝ) < lg (n i) := lg_pos (by exact_mod_cast hn2 i)
      have h3 : (0 : ℝ) < h (n i) := by exact_mod_cast one_le_h (by have := hn2 i; omega)
      have h4 : h (n i) * √(f (n i) / n i) - 1 = (B (n i) - rowA.W (n i)) / rowA.W (n i) := by
        have e : rowA.W (n i) = lg (n i) / h (n i) := rfl
        rw [e, B]; field_simp
      rw [h4, Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < rowA.W (n i) by linarith [hW i]),
        div_le_iff₀ (by linarith [hW i])]
      nlinarith [hW i, abs_nonneg (B (n i) - rowA.W (n i))]
    simpa using h1.add_const 1
  have hs2 : Tendsto (fun i => (h (n i) : ℝ) ^ 2 * f (n i) / n i) atTop (𝓝 1) := by
    have := hs.pow 2
    rw [one_pow] at this
    refine this.congr fun i => ?_
    have h1 : 0 ≤ f (n i) / n i := div_nonneg (f_pos (by have := hn2 i; omega)).le (by positivity)
    rw [mul_pow, Real.sq_sqrt h1]; ring
  have key : ∀ i, (0 : ℝ) < n i ∧ (0 : ℝ) < h (n i) ∧ (0 : ℝ) < (G i).cliqueNum ∧ 0 < f (n i) ∧
      (0 : ℝ) < chi (G i) ∧ 1 ≤ (chi (G i) : ℝ) * h (n i) / n i ∧
      (chi (G i) : ℝ) * h (n i) / n i ≤ (h (n i) : ℝ) ^ 2 * f (n i) / n i ∧
      ((G i).cliqueNum : ℝ) / h (n i) ≤ 1 ∧
      ((chi (G i) : ℝ) * h (n i) / n i) / ((h (n i) : ℝ) ^ 2 * f (n i) / n i)
        ≤ (G i).cliqueNum / h (n i) := by
    intro i
    have hn1 : 1 ≤ n i := by have := hn2 i; omega
    have := fin_nonempty hn1
    have p1 : (0 : ℝ) < n i := by exact_mod_cast hn1
    have p2 : (0 : ℝ) < h (n i) := by exact_mod_cast one_le_h hn1
    have p3 : (0 : ℝ) < (G i).cliqueNum := by exact_mod_cast one_le_clique (G i)
    have p4 := f_pos hn1
    have p5 : (0 : ℝ) < chi (G i) := by exact_mod_cast one_le_chi (G i)
    have q1 : (chi (G i) : ℝ) ≤ f (n i) * (G i).cliqueNum := by
      have := ratio_le_f (G i)
      rw [Fintype.card_fin] at this
      rwa [div_le_iff₀ p3] at this
    have q2 : ((G i).cliqueNum : ℝ) ≤ h (n i) := by
      rw [← hG i]; exact_mod_cast le_max_right _ _
    have q3 : (n i : ℝ) ≤ chi (G i) * h (n i) := by
      have := (card_le_chi_mul (G i)).trans (Nat.mul_le_mul_left _
        ((le_max_left _ _).trans (hG i).le))
      rw [Fintype.card_fin] at this; exact_mod_cast this
    refine ⟨p1, p2, p3, p4, p5, (one_le_div p1).2 q3, ?_, (div_le_one p2).2 q2, ?_⟩
    · refine div_le_div_of_nonneg_right ?_ p1.le
      calc (chi (G i) : ℝ) * h (n i) ≤ f (n i) * h (n i) * h (n i) := by
            gcongr; exact q1.trans (by gcongr)
        _ = _ := by ring
    · rw [div_le_div_iff₀ (by positivity) p2]
      calc _ = (chi (G i) : ℝ) * (h (n i) ^ 2 / n i) := by ring
        _ ≤ f (n i) * (G i).cliqueNum * (h (n i) ^ 2 / n i) := by gcongr
        _ = _ := by ring
  have ha : Tendsto (fun i => (chi (G i) : ℝ) * h (n i) / n i) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs2
      (fun i => (key i).2.2.2.2.2.1) (fun i => (key i).2.2.2.2.2.2.1)
  have hcl : Tendsto (fun i => ((G i).cliqueNum : ℝ) / h (n i)) atTop (𝓝 1) := by
    have h1 := ha.div hs2 one_ne_zero
    rw [div_one] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun i => (key i).2.2.2.2.2.2.2.2) (fun i => (key i).2.2.2.2.2.2.2.1)
  constructor
  · have h1 := (ha.div hcl one_ne_zero).div hs2 one_ne_zero
    simp only [div_one] at h1
    refine h1.congr fun i => ?_
    obtain ⟨p1, p2, p3, p4, p5, -⟩ := key i
    simp only [Pi.div_apply]; field_simp
  · have h1 := ha.mul hcl
    rw [one_mul] at h1
    refine h1.congr fun i => ?_
    obtain ⟨p1, p2, p3, p4, p5, -⟩ := key i
    field_simp

/-! ### The obstruction on whole intervals -/

/-- A slightly enlarged diagonal parameter changes the threshold by a small exponential factor. -/
theorem lg_persist {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ᶠ k : ℕ in atTop, lg (r (k + ⌊δ * k⌋₊)) ≤ lg (r k) + ε * k / 3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = min 1 (ε / 36) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact lt_min one_pos (by positivity)
  have hx1 : x ≤ 1 := by rw [hx]; exact min_le_left _ _
  have hx2 : x ≤ ε / 36 := by rw [hx]; exact min_le_right _ _
  have hL : lg x ≤ 0 := Real.logb_nonpos (by norm_num) hx0.le hx1
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (ε / (12 * (2 - lg x))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min one_pos (div_pos hε (by linarith))
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have hδ2 : δ * (2 - lg x) ≤ ε / 12 := by
    have h1 : δ ≤ ε / (12 * (2 - lg x)) := by rw [hδ]; exact min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1; linarith
  refine ⟨δ, hδ0, hδ1, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (6 / ε),
    eventually_ge_atTop 1] with k hk hk1
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set b := ⌊δ * (k : ℝ)⌋₊
  have hb : (b : ℝ) ≤ δ * k := Nat.floor_le (by positivity)
  have hbk : (b : ℝ) ≤ k := hb.trans (by nlinarith)
  have hr0 : (1 : ℝ) ≤ r k := by exact_mod_cast one_le_r hk1
  have hrt0 : (1 : ℝ) ≤ r (k + b) := by exact_mod_cast one_le_r (by omega)
  have hch0 : (0 : ℝ) < (k + b).choose b := by exact_mod_cast Nat.choose_pos (by omega)
  have h1 : (r (k + b) : ℝ) ≤ 4 ^ b * (k + b).choose b * (2 * r k) := by
    have := r_persist k b
    have h2 : (r (k + b) : ℝ) + 1 ≤ 4 ^ b * (k + b).choose b * (r k + 1) := by exact_mod_cast this
    have h3 : (4 : ℝ) ^ b * (k + b).choose b * (r k + 1) ≤ 4 ^ b * (k + b).choose b * (2 * r k) := by
      gcongr; linarith
    linarith
  have h2 : ((k + b).choose b : ℝ) * x ^ b ≤ (1 + x) ^ (k + b) := by
    rw [add_comm 1 x, add_pow]
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun m => x ^ m * 1 ^ (k + b - m)
      * ((k + b).choose m : ℝ)) (fun m _ => by positivity) (show b ∈ range (k + b + 1) by simp))
    simp [mul_comm]
  have h3 := lg_mono (by positivity) h2
  rw [lg_mul hch0 (by positivity), lg_pow, lg_pow] at h3
  have h4 := lg_mono (by linarith) h1
  rw [lg_mul (by positivity) (by linarith), lg_mul (by positivity) hch0, lg_mul (by norm_num) (by linarith),
    lg_pow, lg_two, show (4 : ℝ) = 2 ^ 2 by norm_num, lg_pow, lg_two] at h4
  have h5 : lg (1 + x) ≤ 3 / 2 * x := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
    have := lg_le_log (show 1 ≤ 1 + x by linarith)
    linarith
  have h6 : ((k + b : ℕ) : ℝ) * lg (1 + x) ≤ 2 * k * (3 / 2 * x) := by
    have : 0 ≤ lg (1 + x) := lg_nonneg (by linarith)
    push_cast; gcongr; linarith
  have h7 : (b : ℝ) * (2 - lg x) ≤ δ * k * (2 - lg x) := by gcongr; linarith
  have h8 : 6 ≤ ε * k := by rw [div_le_iff₀ hε] at hk; linarith
  have h9 : (k : ℝ) * x ≤ k * (ε / 36) := by gcongr
  have h10 : (k : ℝ) * (δ * (2 - lg x)) ≤ k * (ε / 12) := by gcongr
  push_cast at h4
  linarith

/-- Colour a graph of clique number at most `t` by independent sets of order `t + 1` and single
vertices. -/
theorem chi_le_peel {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {t : ℕ}
    (ht : G.cliqueNum ≤ t) : (chi G : ℝ) ≤ Fintype.card V / (t + 1) + r t := by
  obtain ⟨H, -, h1, j, hj, h2⟩ := peel (hered_ind G) t univ
  have h3 := (chi_le_iff_cov G _).2 (h2 _ (cov_card (hered_ind G) H))
  have h4 : H.card ≤ r t := by
    have := card_le_r (G.induce (H : Set V)) (k := t) (max_le
      ((indep_induce_le_iff G H t).2 h1) ((clique_induce_le G H).trans ht))
    simpa using this
  have h5 : (chi G : ℝ) ≤ H.card + j := by exact_mod_cast h3
  have h6 : (j : ℝ) * (t + 1) + H.card = Fintype.card V := by exact_mod_cast hj
  have h7 : (j : ℝ) ≤ Fintype.card V / (t + 1) := by
    rw [le_div_iff₀ (by positivity)]; linarith [(H.card : ℕ).cast_nonneg (α := ℝ)]
  have h8 : (H.card : ℝ) ≤ r t := by exact_mod_cast h4
  linarith

/-- The contradiction at a single order inside the gap. -/
theorem obstruction_step {ε δ η : ℝ} {k n : ℕ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hη : η = δ / (4 * (1 + δ))) (hk : 1 ≤ k) (hnn : 1 ≤ n) (hnq : n ≤ q k)
    (l1 : lg (r k) + ε * k / 2 ≤ lg n) (hk2 : lg (r (k + ⌊δ * k⌋₊)) ≤ lg (r k) + ε * k / 3)
    (hk3 : (k : ℝ) * ((2 : ℝ) ^ (-(ε / 6))) ^ k < 3 * δ / 4 / (1 + δ)) (G : SimpleGraph (Fin n))
    (g1 : (1 - η) * f n ≤ (chi G : ℝ) / G.cliqueNum)
    (g2 : 1 - η ≤ (chi G : ℝ) * G.cliqueNum / n) (g3 : (chi G : ℝ) * G.cliqueNum / n ≤ 1 + η) :
    False := by
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηe : η * (1 + δ) = δ / 4 := by rw [hη]; field_simp
  have hη1 : η < 1 := by nlinarith
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hnn
  have := fin_nonempty hnn
  have hf : (n : ℝ) / k ^ 2 ≤ f n := by
    have h1 := (common_estimate hnn).2.1
    have h2 : (p n : ℝ) ≤ k ^ 2 := by exact_mod_cast (p_le_iff n k).2 hnq
    have h3 : (0 : ℝ) < p n := by exact_mod_cast one_le_p hnn
    have h4 : ((k : ℝ) ^ 2)⁻¹ ≤ f n / n := (inv_anti₀ h3 h2).trans h1
    rw [le_div_iff₀ (by linarith)] at h4
    rw [div_eq_inv_mul]; exact h4
  have hω : (0 : ℝ) < G.cliqueNum := by exact_mod_cast one_le_clique G
  have hχ : (0 : ℝ) < chi G := by exact_mod_cast one_le_chi G
  have hηp : 0 < 1 - η := by linarith
  have c1 : (1 - η) * (n * G.cliqueNum) ≤ chi G * k ^ 2 := by
    have : (1 - η) * (n / k ^ 2) ≤ chi G / G.cliqueNum := (by gcongr : _ ≤ (1 - η) * f n).trans g1
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hω] at this; linarith
  have c2 : (1 - η) * n ≤ chi G * G.cliqueNum := by rwa [le_div_iff₀ (by linarith)] at g2
  have c3 : chi G * G.cliqueNum ≤ (1 + η) * n := by rwa [div_le_iff₀ (by linarith)] at g3
  -- division bounds the clique number
  have hωt : G.cliqueNum ≤ k + ⌊δ * (k : ℝ)⌋₊ := by
    have h1 : (1 - η) * (G.cliqueNum : ℝ) ^ 2 ≤ (1 + η) * k ^ 2 := by
      refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < n by linarith)
      calc (n : ℝ) * ((1 - η) * (G.cliqueNum : ℝ) ^ 2) = (1 - η) * (n * G.cliqueNum) * G.cliqueNum := by ring
        _ ≤ chi G * k ^ 2 * G.cliqueNum := by gcongr
        _ = chi G * G.cliqueNum * k ^ 2 := by ring
        _ ≤ (1 + η) * n * k ^ 2 := by gcongr
        _ = _ := by ring
    have h2 : 1 + η ≤ (1 - η) * (1 + δ) ^ 2 := by nlinarith
    have h3 : (G.cliqueNum : ℝ) ≤ (1 + δ) * k := by
      refine le_of_sq_le_sq ?_ (by positivity)
      refine le_of_mul_le_mul_left ?_ hηp
      calc _ ≤ (1 + η) * (k : ℝ) ^ 2 := h1
        _ ≤ (1 - η) * (1 + δ) ^ 2 * k ^ 2 := by gcongr
        _ = _ := by ring
    have h4 : G.cliqueNum ≤ ⌊δ * k + (k : ℝ)⌋₊ := Nat.le_floor (by linarith)
    rw [Nat.floor_add_natCast (by positivity)] at h4; omega
  -- multiplication bounds the chromatic number from below
  have hχk : (1 - η) * n ≤ chi G * k := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc ((1 - η) * n) ^ 2 = (1 - η) * n * ((1 - η) * n) := by ring
      _ ≤ (1 - η) * n * (chi G * G.cliqueNum) := by gcongr
      _ = (1 - η) * (n * G.cliqueNum) * chi G := by ring
      _ ≤ chi G * k ^ 2 * chi G := by gcongr
      _ = _ := by ring
  have hup := chi_le_peel G hωt
  rw [Fintype.card_fin] at hup
  set t := k + ⌊δ * (k : ℝ)⌋₊ with ht
  have ht1 : (1 + δ) * k ≤ t + 1 := by
    have := Nat.lt_floor_add_one (δ * (k : ℝ)); rw [ht]; push_cast; linarith
  have hrt : (r t : ℝ) * k < 3 * δ / 4 / (1 + δ) * n := by
    have h1 : (r t : ℝ) ≤ ((2 : ℝ) ^ (-(ε / 6))) ^ k * n := by
      have h2 : lg (r t) ≤ lg n + -(ε / 6) * k := by linarith
      have hrt1 : (1 : ℝ) ≤ r t := by exact_mod_cast one_le_r (by omega)
      calc (r t : ℝ) = 2 ^ lg (r t) := (two_rpow_lg (by linarith)).symm
        _ ≤ 2 ^ (lg n + -(ε / 6) * k) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
        _ = _ := by rw [Real.rpow_add (by norm_num), two_rpow_lg (by linarith),
                      Real.rpow_mul (by norm_num), Real.rpow_natCast, mul_comm]
    calc (r t : ℝ) * k ≤ ((2 : ℝ) ^ (-(ε / 6))) ^ k * n * k := by gcongr
      _ = k * ((2 : ℝ) ^ (-(ε / 6))) ^ k * n := by ring
      _ < _ := by gcongr
  have h1 : (n : ℝ) / (t + 1) * k ≤ n / (1 + δ) := by
    calc (n : ℝ) / (t + 1) * k ≤ n / ((1 + δ) * k) * k := by gcongr
      _ = _ := by field_simp
  have h2 : (chi G : ℝ) * k ≤ (n / (t + 1) + r t) * k := by gcongr
  have h3 : (1 - η) * n = n / (1 + δ) + 3 * δ / 4 / (1 + δ) * n := by
    have : 1 - η = 1 / (1 + δ) + 3 * δ / 4 / (1 + δ) := by rw [hη]; field_simp; ring
    rw [this]; ring
  rw [add_mul] at h2
  linarith

/-- **Obstruction on intervals.**  If the threshold gap is not subexponential, there are fixed
`c, η > 0` and arbitrarily large `N` such that, at every order in `[N, N ^ (1 + c)]`, no graph
that is within a factor `1 - η` of the largest chromatic ratio has `χ ω / n` in
`[1 - η, 1 + η]`. -/
theorem interval_obstruction (hg : ¬ SubexponentialGap) :
    ∃ c > (0 : ℝ), ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ᶠ N : ℕ in atTop, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ≤ (N : ℝ) ^ (1 + c) → ∀ G : SimpleGraph (Fin n),
        ¬ ((1 - η) * f n ≤ (chi G : ℝ) / G.cliqueNum ∧
          1 - η ≤ (chi G : ℝ) * G.cliqueNum / n ∧ (chi G : ℝ) * G.cliqueNum / n ≤ 1 + η) := by
  rw [SubexponentialGap, Asymptotics.isLittleO_iff] at hg
  push Not at hg
  obtain ⟨ε, hε, hfreq⟩ := hg
  obtain ⟨δ, hδ0, hδ1, hper⟩ := lg_persist hε
  obtain ⟨η, hη⟩ : ∃ η, η = δ / (4 * (1 + δ)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηe : η * (1 + δ) = δ / 4 := by rw [hη]; field_simp
  have hη1 : η < 1 := by nlinarith
  refine ⟨ε / 48, by positivity, η, hη0, hη1, ?_⟩
  let N : ℕ → ℕ := fun k => ⌈(r k : ℝ) * 2 ^ (ε * k / 2)⌉₊
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ rowA.T_tendsto
    filter_upwards [] with k
    have h1 : (1 : ℝ) ≤ 2 ^ (ε * k / 2) := Real.one_le_rpow (by norm_num) (by positivity)
    have h2 : (r k : ℝ) ≤ N k := le_trans (by nlinarith [(r k).cast_nonneg (α := ℝ)]) (Nat.le_ceil _)
    exact_mod_cast h2
  refine hN.frequently ?_
  have hsmall : Tendsto (fun k : ℕ => (k : ℝ) * ((2 : ℝ) ^ (-(ε / 6))) ^ k) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hμ : 0 < 3 * δ / 4 / (1 + δ) := by positivity
  refine (hfreq.and_eventually (hper.and ((hsmall.eventually (gt_mem_nhds hμ)).and
    (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (8 / ε)).and
      (eventually_ge_atTop 1))))).mono ?_
  rintro k ⟨hk1, hk2, hk3, hk4, hk⟩ n hn1 hn2 G ⟨g1, g2, g3⟩
  rw [Real.norm_of_nonneg (lg_ratio_nonneg hk), Real.norm_of_nonneg (by positivity), lg_ratio hk] at hk1
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : (1 : ℝ) ≤ r k := by exact_mod_cast one_le_r hk
  have hq3 := lg_q_le k hk
  have hr1 := lg_nonneg hr0
  have hε3 : ε ≤ 3 := by nlinarith
  have hp1 : (1 : ℝ) ≤ 2 ^ (ε * k / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have hX : (1 : ℝ) ≤ r k * 2 ^ (ε * k / 2) := by nlinarith
  have hNX : (r k : ℝ) * 2 ^ (ε * k / 2) ≤ N k := Nat.le_ceil _
  have hNX' : (N k : ℝ) ≤ 2 * (r k * 2 ^ (ε * k / 2)) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (r k : ℝ) * 2 ^ (ε * k / 2) by positivity)
    simp only [N]; linarith
  have hNn : (N k : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (1 : ℝ) ≤ n := by linarith
  have hnn : 1 ≤ n := by exact_mod_cast hn0
  -- the logarithm of `n` lies in the prescribed interval
  have l1 : lg (r k) + ε * k / 2 ≤ lg n := by
    have := lg_mono (by linarith) (hNX.trans hNn)
    rwa [lg_mul (by linarith) (by positivity), lg_two_rpow] at this
  have l2 : lg n ≤ lg (r k) + 3 * ε * k / 4 := by
    have h1 := lg_mono (by linarith) hn2
    rw [lg_rpow (by linarith)] at h1
    have h2 := lg_mono (by linarith) hNX'
    rw [lg_mul (by norm_num) (by linarith), lg_two, lg_mul (by linarith) (by positivity), lg_two_rpow] at h2
    have h3 : 8 ≤ ε * k := by rw [div_le_iff₀ hε] at hk4; linarith
    have h4 : lg (N k) ≤ 6 * k := by nlinarith
    have h5 : ε / 48 * lg (N k) ≤ ε / 48 * (6 * k) := by gcongr
    linarith
  have hnq : n ≤ q k := by
    by_contra hc
    have h1 := lg_mono (by exact_mod_cast one_le_q hk) (show (q k : ℝ) ≤ n by exact_mod_cast (not_le.1 hc).le)
    nlinarith
  exact obstruction_step hδ0 hδ1 hη hk hnn hnq l1 hk2 hk3 G g1 g2 g3

theorem gap_of_balanced (hb : BalancedSequence) : SubexponentialGap := by
  by_contra hg
  obtain ⟨c, hc, η, hη0, hη1, hfreq⟩ := interval_obstruction hg
  obtain ⟨n, G, hmono, hratio, h1, h2⟩ := hb
  have ev : ∀ᶠ i in atTop, lg (n (i + 1)) / lg (n i) < 1 + c ∧
      1 - η < ((chi (G i) : ℝ) / (G i).cliqueNum) / f (n i) ∧
      1 - η < (chi (G i) : ℝ) * (G i).cliqueNum / n i ∧
      (chi (G i) : ℝ) * (G i).cliqueNum / n i < 1 + η :=
    (hratio.eventually (gt_mem_nhds (by linarith))).and
      ((h1.eventually (lt_mem_nhds (by linarith))).and
        ((h2.eventually (lt_mem_nhds (by linarith))).and (h2.eventually (gt_mem_nhds (by linarith)))))
  obtain ⟨I, hI'⟩ := eventually_atTop.1 (ev.and (eventually_ge_atTop 2))
  have hI := fun i hi => (hI' i hi).1
  have hI2 := (hI' I le_rfl).2
  obtain ⟨N, hint, hN⟩ := (hfreq.and_eventually (eventually_ge_atTop (n (I + 1) + 1))).exists
  have hex : ∃ i, N ≤ n i := ⟨N, hmono.id_le N⟩
  classical
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
    refine ⟨Nat.find hex - 1, ?_⟩
    have : Nat.find hex ≠ 0 := fun h0 => by
      have h3 := Nat.find_spec hex
      rw [h0] at h3
      have := hmono.monotone (Nat.zero_le (I + 1)); omega
    omega
  have hj1 := Nat.find_spec hex
  rw [hj] at hj1
  have hj2 : n j < N := not_le.1 (Nat.find_min hex (show j < Nat.find hex by omega))
  have hjI : I + 1 < j + 1 := by
    by_contra hcc
    have := hmono.monotone (not_lt.1 hcc); omega
  have hnj : 1 < n j := by
    have h5 := hmono.id_le j
    simp only [id] at h5; omega
  have hlj : 0 < lg (n j) := lg_pos (by exact_mod_cast hnj)
  have hup : ((n (j + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 + c) := by
    have h3 := (hI j (by omega)).1
    rw [div_lt_iff₀ hlj] at h3
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h4 : lg (n j) ≤ lg N := lg_mono (by exact_mod_cast (by omega : 0 < n j)) (by exact_mod_cast hj2.le)
    have hp : (0 : ℝ) < n (j + 1) := by exact_mod_cast (by omega : 0 < n (j + 1))
    calc ((n (j + 1) : ℕ) : ℝ) = 2 ^ lg (n (j + 1)) := (two_rpow_lg hp).symm
      _ ≤ 2 ^ (lg N * (1 + c)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      _ = _ := by rw [Real.rpow_mul (by norm_num), two_rpow_lg hN0]
  obtain ⟨-, a1, a2, a3⟩ := hI (j + 1) (by omega)
  refine hint (n (j + 1)) hj1 hup (G (j + 1)) ⟨?_, a2.le, a3.le⟩
  rw [lt_div_iff₀ (f_pos (by omega))] at a1
  exact a1.le

/-- **The comparison theorem.**  A subexponential gap between the product and diagonal
thresholds, closeness of the two covering statistics in logarithmic density, and the existence of
a logarithmically dense sequence of balanced near-maximizers are equivalent. -/
theorem comparison_tfae : List.TFAE [SubexponentialGap, CloseInDensity, BalancedSequence] := by
  tfae_have 1 → 2 := close_of_gap
  tfae_have 2 → 3 := balanced_of_close
  tfae_have 3 → 1 := gap_of_balanced
  tfae_finish

/-! ### The two convergence questions -/

theorem exponents_eq (hg : SubexponentialGap) : expD = expM ∧ expL = expm := by
  have h1 : Tendsto (fun k => rowB.e k - rowA.e k) atTop (𝓝 0) := by
    refine hg.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [lg_ratio hk]; simp only [Row.e, rowA, rowB]; ring
  have h2 := lim_congr rowA.bd_e h1
  rw [expD_eq, expL_eq, expM, expm, ← rowB_D, rowB.limsup_D, rowB.liminf_D]
  exact ⟨h2.2.1.symm, h2.2.2.symm⟩

theorem one_le_R_diag {k : ℕ} (hk : 1 ≤ k) : (1 : ℝ) ≤ R k k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact_mod_cast R_pos m m

/-- Convergence of the root `R(k,k)^{1/k}` is convergence of the exponents. -/
theorem root_tendsto_iff (x : ℝ) :
    Tendsto (fun k : ℕ => lg (R k k) / k) atTop (𝓝 x) ↔
      Tendsto (fun k : ℕ => (R k k : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 (2 ^ x)) := by
  constructor
  · intro h
    refine ((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).continuousAt.tendsto.comp h).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hR := one_le_R_diag hk
    simp only [Function.comp]
    rw [div_eq_mul_one_div, Real.rpow_mul (by norm_num), two_rpow_lg (by linarith)]
  · intro h
    have h1 := (Real.continuousAt_log (show (2 : ℝ) ^ x ≠ 0 by positivity)).tendsto.comp h
    have h2 := h1.div_const (Real.log 2)
    rw [show Real.log (2 ^ x) / Real.log 2 = x from lg_two_rpow x] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hR := one_le_R_diag hk
    simp only [Function.comp]
    rw [Real.log_rpow (by linarith), lg_eq]; ring

theorem root_limit_pos {l : ℝ}
    (h : Tendsto (fun k : ℕ => (R k k : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 l)) : l = 2 ^ lg l := by
  have : (1 : ℝ) ≤ l := by
    refine ge_of_tendsto h ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact Real.one_le_rpow (one_le_R_diag hk) (by positivity)
  exact (two_rpow_lg (by linarith)).symm

theorem B_sq {n : ℕ} (hn : 1 ≤ n) : B n ^ 2 = f n / (n / lg n ^ 2) := by
  have h1 : 0 ≤ f n / n := div_nonneg (f_pos hn).le (by positivity)
  rw [B, mul_pow, Real.sq_sqrt h1]
  rcases eq_or_ne (lg n) 0 with h | h
  · simp [h]
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp

/-- **The two existence questions under comparison.**  Under any of the three equivalent
conditions, `R(k,k)^{1/k}` converges if and only if `f(n) / (n / (log₂ n)^2)` does, and the second
limit is the square of the base-two logarithm of the first.  Neither limit is asserted to exist. -/
theorem existence_equivalence (hg : SubexponentialGap) :
    ((∃ l, Tendsto (fun k : ℕ => (R k k : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 l)) ↔
      ∃ g, Tendsto (fun n : ℕ => f n / (n / lg n ^ 2)) atTop (𝓝 g)) ∧
    ∀ l, Tendsto (fun k : ℕ => (R k k : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 l) →
      Tendsto (fun n : ℕ => f n / (n / lg n ^ 2)) atTop (𝓝 (lg l ^ 2)) := by
  obtain ⟨e1, e2⟩ := exponents_eq hg
  have fwd : ∀ l, Tendsto (fun k : ℕ => (R k k : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 l) →
      Tendsto (fun n : ℕ => f n / (n / lg n ^ 2)) atTop (𝓝 (lg l ^ 2)) := by
    intro l hl
    rw [root_limit_pos hl, ← root_tendsto_iff] at hl
    have h1 : expL = lg l := hl.liminf_eq
    have h2 : expD = lg l := hl.limsup_eq
    have hB : Tendsto B atTop (𝓝 (lg l)) :=
      bd_B.tendsto (by rw [← h1, e2]; exact le_rfl) (by rw [← h2, e1]; exact le_rfl)
    refine (hB.pow 2).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn using B_sq hn
  refine ⟨⟨fun ⟨l, hl⟩ => ⟨_, fwd l hl⟩, fun ⟨g, hg'⟩ => ?_⟩, fwd⟩
  have hB : Tendsto B atTop (𝓝 √g) := by
    refine ((Real.continuous_sqrt.tendsto g).comp hg').congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp]
    rw [← B_sq hn, Real.sqrt_sq (B_nonneg n)]
  have h1 : expm = √g := hB.liminf_eq
  have h2 : expM = √g := hB.limsup_eq
  exact ⟨2 ^ √g, (root_tendsto_iff _).1 (bd_R.tendsto (by rw [← h1, ← e2]; exact le_rfl)
    (by rw [← h2, ← e1]; exact le_rfl))⟩

end Erdos77RamseyLimit
