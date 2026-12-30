import Conjectures.RandomMonomialLefschetz.LevelCount
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Random level algebras with constant `p`

Theorem 4, part 1.
-/

namespace RandomMonomialLefschetz

universe u

open Finset Filter Topology

theorem Pr_edge_ge {n D d : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hd : d ≤ D) (i₀ i₁ : Fin n) :
    (1 - (1 - p) ^ #(mons n (D - d))) ^ (d + 1) ≤
      Pr (mons n D) p (fun B => ∀ i ∈ range (d + 1), ¬ IsZero B (edge i₀ i₁ i (d - i))) := by
  refine le_trans (le_of_eq ?_) (Pr_harris_forall h0 h1 (range (d + 1)) _ fun i _ B B' hB h h' => ?_)
  · rw [prod_congr rfl fun i hi => ?_, prod_const, card_range]
    have h2 : (edge i₀ i₁ i (d - i)).degree = d := by
      rw [degree_edge]; have := mem_range.mp hi; omega
    rw [Pr_not, Pr_isZero (h2.trans_le hd), h2]
  · exact h fun b hb => h' b (hB hb)

/-- The two events of Section 4.1 occur together with probability at least about `(1 - ρ)^(d + 1)`. -/
theorem Pr_both_ge {k D d : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) (hd : d + 1 ≤ D)
    (i₀ i₁ : Fin (k + 3)) {μ : ℝ}
    (hμ : μ = #(mons (k + 3) (d + 1)) * (1 - p) ^ #(mons (k + 3) (D - (d + 1))))
    (hN : ((d + k + 2).choose (k + 1) : ℝ) ≤ (1 - 1 / (2 * (k + 3))) * μ) :
    (1 - (1 - p) ^ #(mons (k + 3) (D - (d + 1)))) ^ (d + 1 + 1) -
        ((#(mons (k + 3) (D - (d + 1))) : ℝ) ^ 2 * (4 * (k + 3)) ^ 2 / μ +
          4 * (k + 3) * (#(mons (k + 3) d) * (1 - p) ^ #(mons (k + 3) (D - d))) / μ) ≤
      Pr (mons (k + 3) D) p (fun B =>
        (∀ i ∈ range (d + 1 + 1), ¬ IsZero B (edge i₀ i₁ i (d + 1 - i))) ∧
          cnt (nonDivisors (B : Set (Fin (k + 3) →₀ ℕ))) (d + 1) <
            cnt (nonDivisors (B : Set (Fin (k + 3) →₀ ℕ))) d) := by
  classical
  have hμ0 : 0 < μ := by
    rw [hμ]
    exact mul_pos (by exact_mod_cast (mons_nonempty (by omega) _).card_pos)
      (pow_pos (by linarith) _)
  have hk : (0 : ℝ) < k + 3 := by positivity
  refine le_trans ?_ (Pr_and_ge h0 h1.le)
  refine sub_le_sub (Pr_edge_ge h0 h1.le hd i₀ i₁) ?_
  have hE : Ex (mons (k + 3) D) p (zc (d + 1)) = μ := by rw [Ex_zc hd, hμ]
  have hE' : Ex (mons (k + 3) D) p (zc d) =
      #(mons (k + 3) d) * (1 - p) ^ #(mons (k + 3) (D - d)) := Ex_zc (by omega)
  have hδ : μ - (1 - 1 / (4 * (k + 3))) * μ = μ / (4 * (k + 3)) := by field_simp; ring
  have hA : Pr (mons (k + 3) D) p (fun B => zc (d + 1) B ≤ (1 - 1 / (4 * (k + 3))) * μ) ≤
      (#(mons (k + 3) (D - (d + 1))) : ℝ) ^ 2 * (4 * (k + 3)) ^ 2 / μ := by
    have h2 := Pr_le_of_variance h0 h1.le (U := mons (k + 3) D) (zc (d + 1))
      (c := (1 - 1 / (4 * (k + 3))) * μ) (by
        rw [hE, ← sub_pos, hδ]; positivity)
    refine h2.trans ?_
    have h3 := variance_zc_le (n := k + 3) (D := D) h0 h1.le hd
    rw [hE] at h3 ⊢
    rw [hδ]
    refine (div_le_div_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hB : Pr (mons (k + 3) D) p (fun B => μ / (4 * (k + 3)) ≤ zc d B) ≤
      4 * (k + 3) * (#(mons (k + 3) d) * (1 - p) ^ #(mons (k + 3) (D - d))) / μ := by
    refine (Pr_markov h0 h1.le (fun B _ => ?_) (by positivity)).trans (le_of_eq ?_)
    · rw [zc]; exact sum_nonneg fun v _ => by split_ifs <;> norm_num
    · rw [hE']; field_simp
  refine le_trans ?_ ((Pr_or_le h0 h1.le).trans (add_le_add hA hB))
  refine Pr_mono h0 h1.le fun B _ h => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨h2, h3⟩ := hcon
  apply h
  have h4 := cnt_add_zc (d + 1) B
  have h5 := cnt_add_zc d B
  have h6 : (#(mons (k + 3) (d + 1)) : ℝ) = #(mons (k + 3) d) + ((d + k + 2).choose (k + 1) : ℕ) := by
    exact_mod_cast card_mons_succ k d
  have h7 : (1 - 1 / (2 * ((k : ℝ) + 3))) * μ + μ / (4 * (k + 3)) =
      (1 - 1 / (4 * (k + 3))) * μ := by field_simp; ring
  have h8 : (cnt (nonDivisors (B : Set (Fin (k + 3) →₀ ℕ))) (d + 1) : ℝ) <
      cnt (nonDivisors (B : Set (Fin (k + 3) →₀ ℕ))) d := by linarith
  exact_mod_cast h8

/-- If the two events of Section 4 have probability at least `c`, then the weak Lefschetz property
has probability at most `1 - c`. -/
theorem prob₂_hasWLP_le {n D d : ℕ} (K : Type*) [Field K] (hn : 0 < n) {p : unitInterval}
    (hp : 0 < (p : ℝ)) {i₀ i₁ : Fin n} (hi : i₀ ≠ i₁) {c : ℝ}
    (hc : c ≤ Pr (mons n D) p (fun B =>
      (∀ i ∈ range (d + 1 + 1), ¬ IsZero B (edge i₀ i₁ i (d + 1 - i))) ∧
        cnt (nonDivisors (B : Set (Fin n →₀ ℕ))) (d + 1) <
          cnt (nonDivisors (B : Set (Fin n →₀ ℕ))) d)) :
    prob₂ n D p (fun B => HasWLP (levelIdeal K B)) ≤ 1 - c := by
  have h1 := prob₂_add_not hn D hp (fun B => HasWLP (levelIdeal K B))
  have h2 : c ≤ prob₂ n D p (fun B => ¬ HasWLP (levelIdeal K B)) := by
    rw [prob₂_eq]
    have h3 := Pr_nonempty_pos hn D hp p.2.2
    have h4 := Pr_le_one (U := mons n D) (E := fun B => B.Nonempty) p.2.1 p.2.2
    refine hc.trans (le_trans ?_ (le_div_self (Pr_nonneg p.2.1 p.2.2) h3 h4))
    refine Pr_mono p.2.1 p.2.2 fun B _ ⟨h5, h6⟩ => ⟨?_, ?_⟩
    · by_contra hB
      rw [not_nonempty_iff_eq_empty] at hB
      subst hB
      exact h5 0 (by simp) fun b hb => absurd hb (by simp)
    · exact level_not_hasWLP K hi (fun i hi => h5 i (mem_range.mpr (by omega))) h6
  linarith

theorem limsup_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {u v : ι → ℝ} {c : ℝ}
    (h0 : ∀ i, 0 ≤ u i) (h : ∀ᶠ i in l, u i ≤ v i) (hv : Tendsto v l (𝓝 c)) : limsup u l ≤ c := by
  rw [← hv.limsup_eq]
  exact limsup_le_limsup h (isCoboundedUnder_le_of_le l h0) hv.isBoundedUnder_le

theorem pow_ge_exp {x : ℝ} (h0 : 0 < x) (h1 : x < 1) {a m : ℕ} (ha : (a : ℝ) ≤ m / x + 1) :
    Real.exp (-((m + x) / (1 - x))) ≤ (1 - x) ^ a := by
  have h2 : 0 < 1 - x := by linarith
  have h3 := Real.one_sub_inv_le_log_of_pos h2
  have h4 : 1 - (1 - x)⁻¹ = -(x / (1 - x)) := by field_simp; ring
  rw [h4] at h3
  rw [← Real.exp_log (pow_pos h2 a), Real.log_pow]
  refine Real.exp_le_exp.mpr ?_
  have h5 : (a : ℝ) * (x / (1 - x)) ≤ (m / x + 1) * (x / (1 - x)) :=
    mul_le_mul_of_nonneg_right ha (by positivity)
  have h6 : ((m : ℝ) / x + 1) * (x / (1 - x)) = (m + x) / (1 - x) := by field_simp
  have h7 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) a)
  linarith

theorem succ_le_card_mons (k j : ℕ) : j + 1 ≤ #(mons (k + 3) j) := by
  have := two_mul_card_mons_ge k j
  nlinarith

/-- The estimate for one degree `D`, with `ρ = (1 - p)^ν` and `D = ⌈n / ρ⌉`. -/
theorem constant_step (K : Type*) [Field K] {k j D ν : ℕ} {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {q ρ : ℝ} (hq : q = 1 - p) (hν : ν = #(mons (k + 3) j)) (hρ : ρ = q ^ ν)
    (hDge : ((k + 3 : ℕ) : ℝ) / ρ ≤ D) (hDlt : (D : ℝ) < ((k + 3 : ℕ) : ℝ) / ρ + 1)
    (hj1 : (ν : ℝ) * ρ < 1 / 2) (hρ1 : ρ < 1) (hj : 1 ≤ j) :
    prob₂ (k + 3) D p (fun B => HasWLP (levelIdeal K B)) ≤
      1 - (Real.exp (-((((k + 3 : ℕ) : ℝ) + ρ) / (1 - ρ))) -
        (128 * ((ν : ℝ) ^ 2 * ρ) + 4 * (k + 3) * q ^ j)) := by
  have hq0 : 0 < q := by linarith
  have hρj : 0 < ρ := hρ ▸ pow_pos hq0 _
  have hjν : (j : ℝ) ≤ ν := by exact_mod_cast (Nat.le_succ j).trans (hν ▸ succ_le_card_mons k j)
  have hjD : 2 * ((k : ℝ) + 3) * j ≤ D := by
    refine le_trans ?_ (hDge)
    rw [le_div_iff₀ hρj]
    push_cast
    have : (j : ℝ) * ρ ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hjν hρj.le).trans hj1.le
    nlinarith
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hjD' : 6 * j ≤ D := by
    have : (6 * j : ℝ) ≤ D := le_trans (by nlinarith) hjD
    exact_mod_cast this
  obtain ⟨d, hd⟩ : ∃ d, D = d + 1 + j := ⟨D - j - 1, by omega⟩
  have hdR : (D : ℝ) = d + 1 + j := by exact_mod_cast hd
  have hsub : D - (d + 1) = j := by omega
  have hsub' : D - d = j + 1 := by omega
  set N : ℝ := ((#(mons (k + 3) (d + 1)) : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast (mons_nonempty (by omega) _).card_pos
  have hNge : ((d : ℝ) + 3) * (d + 2) ≤ 2 * N := by
    have := two_mul_card_mons_ge k (d + 1)
    rw [hN]; exact_mod_cast this
  have hDρ : ((k : ℝ) + 3) ≤ ρ * D := by
    have := hDge
    rw [div_le_iff₀ hρj] at this
    push_cast at this
    linarith
  have hD0 : (0 : ℝ) < D := by linarith
  have hchoose : ((d + k + 2).choose (k + 1) : ℝ) ≤ (1 - 1 / (2 * (k + 3))) * (N * ρ) := by
    have h1 : ((d : ℝ) + 1 + (k + 2)) * ((d + k + 2).choose (k + 1) : ℕ) = N * (k + 2) := by
      rw [hN]; exact_mod_cast card_mons_succ_mul k d
    have h2 : (0 : ℝ) < (d : ℝ) + 1 + (k + 2) := by positivity
    have h3 : (((d + k + 2).choose (k + 1) : ℕ) : ℝ) = N * (k + 2) / (d + 1 + (k + 2)) := by
      rw [eq_div_iff h2.ne', ← h1]; ring
    rw [h3, div_le_iff₀ h2]
    have h4 : ((k : ℝ) + 2) ≤ (1 - 1 / (2 * (k + 3))) * ρ * (d + 1 + (k + 2)) := by
      have h5 : (1 - 1 / (2 * ((k : ℝ) + 3))) * ρ * (d + 1 + (k + 2)) =
          (2 * k + 5) / (2 * (k + 3)) * (ρ * (d + 1 + (k + 2))) := by field_simp; ring
      have h6 : ρ * j ≤ 1 / 2 := by
        have : (j : ℝ) * ρ ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hjν hρj.le).trans hj1.le
        linarith
      have h7 : (k : ℝ) + 3 - 1 / 2 ≤ ρ * (d + 1 + (k + 2)) := by nlinarith
      rw [h5]
      have h8 : (2 * (k : ℝ) + 5) / (2 * (k + 3)) * (k + 3 - 1 / 2) ≤
          (2 * k + 5) / (2 * (k + 3)) * (ρ * (d + 1 + (k + 2))) := by gcongr
      refine le_trans ?_ h8
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have hboth := Pr_both_ge (k := k) (D := D) (d := d) hp0.le hp1 (by omega)
    ⟨0, by omega⟩ ⟨1, by omega⟩ (μ := N * ρ) (by rw [hsub, hN, hρ, hq, hν]) hchoose
  refine (prob₂_hasWLP_le K (by omega) hp0 (by simp) hboth).trans ?_
  refine sub_le_sub_left ?_ 1
  rw [hsub, hsub', ← hq, ← hν, ← hρ]
  refine sub_le_sub ?_ (add_le_add ?_ ?_)
  · refine pow_ge_exp hρj hρ1 ?_
    have := hDlt
    have h9 : ((d + 1 + 1 : ℕ) : ℝ) ≤ D := by
      rw [hdR]; push_cast; linarith
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have h1 : (k + 3 : ℝ) ^ 2 ≤ 8 * (N * ρ) * ρ := by
      have h2 : (D : ℝ) ^ 2 ≤ 8 * N := by
        have : (6 * j : ℝ) ≤ D := by exact_mod_cast hjD'
        nlinarith
      calc (k + 3 : ℝ) ^ 2 ≤ (ρ * D) ^ 2 := by gcongr
        _ = ρ ^ 2 * (D : ℝ) ^ 2 := by ring
        _ ≤ ρ ^ 2 * (8 * N) := by gcongr
        _ = _ := by ring
    have h3 : (0 : ℝ) ≤ (ν : ℝ) ^ 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 h3
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have h1 : (#(mons (k + 3) d) : ℝ) ≤ N := by
      rw [hN]; exact_mod_cast (Nat.le_add_right _ _).trans (card_mons_add_le k d)
    have h2 : q ^ #(mons (k + 3) (j + 1)) ≤ ρ * q ^ j := by
      rw [hρ, hν]
      rw [← pow_add]
      exact pow_le_pow_of_le_one hq0.le (by linarith) (card_mons_add_le k j)
    calc 4 * ((k : ℝ) + 3) * (#(mons (k + 3) d) * q ^ #(mons (k + 3) (j + 1)))
        ≤ 4 * (k + 3) * (N * (ρ * q ^ j)) := by gcongr
      _ = _ := by ring

/-- **Theorem 4, part 1.** For constant `p ∈ (0, 1)` and `n ≥ 3` there are infinitely many degrees
`D` along which the limit superior of the probability of the weak Lefschetz property is at most
`1 - e^(-n)`. The degrees do not depend on the field. -/
theorem theorem_4_part_1 {n : ℕ} (hn : 3 ≤ n) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) : ∃ D : ℕ → ℕ, StrictMono D ∧ ∀ (K : Type u) [Field K],
      limsup (fun j => prob₂ n (D j) p fun B => HasWLP (levelIdeal K B)) atTop ≤
        1 - Real.exp (-n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  set q : ℝ := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  let ν : ℕ → ℕ := fun j => #(mons (k + 3) j)
  let ρ : ℕ → ℝ := fun j => q ^ ν j
  let D : ℕ → ℕ := fun j => ⌈((k + 3 : ℕ) : ℝ) / ρ j⌉₊
  have hk : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
  have hρ0 : ∀ j, 0 < ρ j := fun j => pow_pos hq0 _
  have hν : Tendsto ν atTop atTop := tendsto_atTop_mono (fun j => (Nat.le_succ j).trans (succ_le_card_mons k j))
    tendsto_id
  have hρ : Tendsto ρ atTop (𝓝 0) := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp hν
  have hνρ : ∀ a : ℕ, Tendsto (fun j => (ν j : ℝ) ^ a * ρ j) atTop (𝓝 0) := fun a =>
    (tendsto_pow_const_mul_const_pow_of_lt_one a hq0.le hq1).comp hν
  have hDge : ∀ j, ((k + 3 : ℕ) : ℝ) / ρ j ≤ D j := fun j => Nat.le_ceil _
  have hDlt : ∀ j, (D j : ℝ) < ((k + 3 : ℕ) : ℝ) / ρ j + 1 := fun j =>
    Nat.ceil_lt_add_one (div_nonneg hk.le (hρ0 j).le)
  have hD : Tendsto D atTop atTop := by
    refine tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono hDge ?_)
    exact (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hρ, .of_forall hρ0⟩)).const_mul_atTop hk
  let V : ℕ → ℝ := fun j => 1 - (Real.exp (-((((k + 3 : ℕ) : ℝ) + ρ j) / (1 - ρ j))) -
    (128 * ((ν j : ℝ) ^ 2 * ρ j) + 4 * (k + 3) * q ^ j))
  have hV : Tendsto V atTop (𝓝 (1 - Real.exp (-((k + 3 : ℕ) : ℝ)))) := by
    have h1 := (((hρ.const_add ((k + 3 : ℕ) : ℝ)).div (hρ.const_sub 1) (by norm_num)).neg.rexp).sub
      (((hνρ 2).const_mul 128).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul (4 * ((k : ℝ) + 3))))
    have h2 := h1.const_sub 1
    rw [add_zero, sub_zero, div_one, mul_zero, mul_zero, add_zero, sub_zero] at h2
    exact h2
  have hmain : ∀ (K : Type u) [Field K], ∀ᶠ j in atTop,
      prob₂ (k + 3) (D j) p (fun B => HasWLP (levelIdeal K B)) ≤ V j := by
    intro K _
    filter_upwards [(hνρ 1).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hρ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)), eventually_ge_atTop 1]
      with j hj1 hρ1 hj
    simpa only [V] using constant_step K hp0 hp1 hq rfl rfl (hDge j) (hDlt j) (by simpa using hj1) hρ1 hj
  obtain ⟨φ, hφ, hφD⟩ := strictMono_subseq_of_tendsto_atTop hD
  exact ⟨D ∘ φ, hφD, fun K _ => limsup_le_of_tendsto (fun _ => prob₂_nonneg _ _ _ _)
    (hφ.tendsto_atTop.eventually (hmain K)) (hV.comp hφ.tendsto_atTop)⟩

end RandomMonomialLefschetz
