import Conjectures.CillerueloQuasiSidon.StageGeneration
import Conjectures.CillerueloQuasiSidon.StageSeq
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# Sum density arbitrarily close to `1 / 2`

`approx_goal`: for every `δ > 0` there is a strictly increasing sequence of positive integers with
`a_i ≤ C (i + 1)²` whose sumsets satisfy `|A_N + A_N| / N² ≥ 1 / 2 - δ` for all large `N`.

The sequence comes from one chain of `exists_generation`, with fixed width `W`, number of labels
`n` and code error `ε`, chosen large, large and small in terms of `δ`; `C` and the sequence depend
on `δ`. This is **not** the goal `Goal`, where one sequence has density tending to `1 / 2`.
-/

open Filter Topology Finset
open scoped Classical

namespace CillerueloQuasiSidon

/-- The window criterion for one window `J` and one error `ε`. -/
theorem eventually_le_of_window (a : ℕ → ℕ) (lev : ℕ → ℕ) (C ε : ℝ) (J : ℕ)
    (hε1 : ε ≤ 1)
    (hdens : ∀ N : ℕ, 1 ≤ N →
      (((range N).filter fun i => lev i + J < lev (N - 1)).card : ℝ) ≤ C * N / 2 ^ J)
    (hJ : C / 2 ^ J ≤ ε)
    (hwin : ∀ᶠ N : ℕ in atTop, ∃ B : Finset (Sym2 ℕ),
      (B.card : ℝ) ≤ ε * (N : ℝ) ^ 2 ∧
      Set.InjOn (pairSum a)
        ↑(((range N).filter fun i => lev (N - 1) ≤ lev i + J).sym2 \ B)) :
    ∀ᶠ N : ℕ in atTop, 1 / 2 - 2 * ε ≤ ((prefixSums a N).card : ℝ) / (N : ℝ) ^ 2 := by
  filter_upwards [hwin, eventually_ge_atTop 1] with N hN hN1
  obtain ⟨B, hB, hinj⟩ := hN
  set S := (range N).filter fun i => lev (N - 1) ≤ lev i + J with hS
  have hge := card_prefixSums_ge a N S (filter_subset _ _) B hinj
  have hge' : ((S.card : ℝ) * (S.card + 1) / 2) ≤ (prefixSums a N).card + B.card := by
    rw [← choose_two_real]; exact_mod_cast hge
  have hsplit := card_filter_add_card_filter_not
    (s := range N) (p := fun i => lev (N - 1) ≤ lev i + J)
  rw [card_range, ← hS] at hsplit
  have hneg : ((range N).filter fun i => ¬ (lev (N - 1) ≤ lev i + J)) =
      (range N).filter fun i => lev i + J < lev (N - 1) := by
    ext i; simp [not_le]
  rw [hneg] at hsplit
  have hsplit' : (N : ℝ) = S.card +
      ((range N).filter fun i => lev i + J < lev (N - 1)).card := by exact_mod_cast hsplit.symm
  have h1 : C * N / 2 ^ J ≤ ε * N := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hJ (by positivity)
  have h2 := hdens N hN1
  have hs : (1 - ε) * N ≤ (S.card : ℝ) := by linarith
  have h0 : 0 ≤ (1 - ε) * (N : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hsq : ((1 - ε) * (N : ℝ)) ^ 2 ≤ (S.card : ℝ) ^ 2 := pow_le_pow_left₀ h0 hs 2
  have hs0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN1
    positivity
  rw [le_div_iff₀ hN2]
  nlinarith [mul_nonneg (sq_nonneg ε) hN2.le]

/-- **Density `1 / 2 - δ` with quadratic growth.** For every `δ > 0` there is a strictly increasing
sequence of positive integers with `a_i ≤ C (i + 1)²` and `|A_N + A_N| ≥ (1 / 2 - δ) N²` for all
large `N`. The sequence depends on `δ`. -/
theorem approx_goal (δ : ℝ) (hδ : 0 < δ) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧ (∃ C : ℕ, ∀ i, a i ≤ C * (i + 1) ^ 2) ∧
      ∀ᶠ N : ℕ in atTop, 1 / 2 - δ ≤ ((prefixSums a N).card : ℝ) / (N : ℝ) ^ 2 := by
  -- the constants, which do not depend on the parameters of the chain
  set C₀ : ℝ := stageDelta * 384 with hC₀
  set c₀ : ℝ := stageDelta / (12288 * 384) with hc₀
  have hst : 0 < stageDelta := by unfold stageDelta; norm_num
  have hC₀pos : 0 < C₀ := by positivity
  have hc₀pos : 0 < c₀ := by positivity
  set ε : ℝ := min δ 1 / 4 with hεdef
  have hε : 0 < ε := by
    have : 0 < min δ 1 := lt_min hδ one_pos
    positivity
  have hε1 : ε ≤ 1 := by
    have := min_le_right δ 1
    rw [hεdef]; linarith
  -- the window
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, 2 * C₀ / c₀ / 2 ^ J ≤ ε := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (2 * C₀ / c₀ / ε) (show (1 : ℝ) < 2 by norm_num)
    refine ⟨J, ?_⟩
    have h1 := (div_lt_iff₀ hε).1 hJ
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- the parameters of the chain
  set η : ℝ := ε * c₀ ^ 2 / (4 * (J + 1) ^ 2) with hη
  have hηpos : 0 < η := by positivity
  set τ : ℝ := η / C₀ ^ 2 with hτ
  have hτpos : 0 < τ := by positivity
  obtain ⟨n, hn2, hnτ⟩ : ∃ n : ℕ, 2 ≤ n ∧ 1 / (n : ℝ) ≤ τ / 2 := by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / τ)
    refine ⟨m + 2, by omega, ?_⟩
    have h1 : 2 / τ ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : 0 < 2 / τ := by positivity
    calc 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 / (2 / τ) := one_div_le_one_div_of_le h2 h1
      _ = τ / 2 := one_div_div _ _
  obtain ⟨p, hp, h3n, h6n⟩ := Nat.exists_prime_lt_and_le_two_mul (3 * n) (by omega)
  set W := max (2 * J + 2) (max 3 n) with hW
  have hW3 : 3 ≤ W := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn4 : n ≤ 4 ^ W :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.lt_pow_self (by norm_num)).le
  obtain ⟨H, hH⟩ := exists_generation W hW3 (τ / 4) (by positivity) p hp (by omega) n 6 hn2
    h3n.le (by omega) hn4
  obtain ⟨St, hbasic, hinj⟩ := hH H le_rfl
  let Q : StageChain :=
    { St := St
      Cv := 384
      Crs := fun s => Stage.Crs (St s) (St (s + 1))
      hh := fun s => by
        rw [(hbasic (s + 1)).1, (hbasic s).1, (hbasic s).2.1]; ring
      hW := fun s => by rw [(hbasic s).2.1]; omega
      hCv := fun s => by rw [(hbasic s).2.2.2.1]; norm_num
      crs_valid := fun _ _ _ h => Stage.crs_valid h
      crs_inj := fun s μ ν μ' ν' h h' e => hinj s μ μ' ν ν' h h' e }
  have htop : Q.top = C₀ := rfl
  have hin : ∀ s, (Q.St s).frac ≤ η / Q.top ^ 2 := by
    intro s
    change (St s).frac ≤ τ
    rw [(hbasic s).2.2.2.2]
    linarith
  have hbad := Q.toStageData.bad_levels J η
    ⟨0, fun s _ => Q.bad_in_of hηpos s (hin s)⟩
    ⟨0, fun s _ => Q.bad_cross_of hηpos s (fun a b ha hb h2 => by
      have := Q.top_pos
      exact Stage.card_not_crs_le _ _ _ (by positivity) ha hb h2)⟩
    ⟨0, fun s _ => by
      change 2 * J + 2 + (St s).h ≤ (St (s + 1)).h
      have h1 : 2 * J + 2 ≤ W := le_max_left _ _
      have h2 : (St (s + 1)).h = (St s).h + W := by
        rw [(hbasic (s + 1)).1, (hbasic s).1]; ring
      omega⟩
  set F := Q.toStageData.toLevelData with hF
  have hFC : F.C = C₀ := rfl
  have hFc : F.c = c₀ := rfl
  refine ⟨F.seq, F.seq_strictMono, F.seq_pos, ?_, ?_⟩
  · have hc' : 0 < min (F.c / 2) (1 / 2 ^ F.l₀) := lt_min (by linarith [F.hc]) (by positivity)
    exact growth_of_levels F.seq F.lev _ _ hc' F.seq_le F.count_lower
  · have hwin := F.window_of Q.toStageData.Good Q.toStageData.good_inj J ε hε (by
      rw [hFc]; exact hbad)
    have h := eventually_le_of_window F.seq F.lev (2 * F.C / F.c) ε J hε1
      (fun N hN => F.hdens J N hN) (by rw [hFC, hFc]; exact hJ) hwin
    refine h.mono fun N hN => le_trans ?_ hN
    have := min_le_left δ 1
    rw [hεdef]; linarith

end CillerueloQuasiSidon
