import Conjectures.HarmonicOvershoots.Box

/-!
# The product consequence of the box theorem
-/

namespace HarmonicOvershoots

open Module

/-- The rational vectors annihilated by one linear form with real coefficients. -/
def formKernel {n : ℕ} (l : Fin n → ℝ) : Submodule ℚ (Fin n → ℚ) where
  carrier := {x | ∑ j, l j * (x j : ℝ) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Rat.cast_add, mul_add,
      Finset.sum_add_distrib] at hu hv ⊢
    rw [hu, hv, add_zero]
  smul_mem' := by
    intro c u hu
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, Rat.cast_mul] at hu ⊢
    rw [← mul_zero (c : ℝ), ← hu, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

lemma formKernel_ne_top {n : ℕ} {l : Fin n → ℝ} (hl : l ≠ 0) : formKernel l ≠ ⊤ := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hl
  intro h
  have h1 : (Pi.single j 1 : Fin n → ℚ) ∈ formKernel l := by rw [h]; trivial
  change ∑ i, l i * ((Pi.single j 1 : Fin n → ℚ) i : ℝ) = 0 at h1
  rw [Finset.sum_eq_single j] at h1
  · exact hj (by simpa using h1)
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · simp

/-- Rounding up on a fixed grid, with truncation from below, keeps the sum negative. -/
lemma rounded_sum {n : ℕ} (hn : 0 < n) {c μ : ℝ} (hc1 : c ≤ 1) (hμ0 : 0 < μ)
    (hμ : n * μ = c / 2) (hc0 : 0 < c) {M : ℤ} (hM : 2 * (n : ℝ) + 1 ≤ M * μ) {e : Fin n → ℝ}
    (he : ∀ i, e i ≤ 2) (hsum : ∑ i, e i ≤ -c) :
    ∑ i, ((max ⌈e i / μ⌉ (-M) : ℤ) : ℝ) * μ < 0 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hceil : ∀ i, (⌈e i / μ⌉ : ℝ) * μ ≤ e i + μ := by
    intro i
    have h := (Int.ceil_lt_add_one (e i / μ)).le
    calc (⌈e i / μ⌉ : ℝ) * μ ≤ (e i / μ + 1) * μ := by gcongr
      _ = _ := by field_simp
  by_cases h : ∃ i, ⌈e i / μ⌉ < -M
  · obtain ⟨i, hi⟩ := h
    have h1 : ∀ j ∈ Finset.univ.erase i, ((max ⌈e j / μ⌉ (-M) : ℤ) : ℝ) * μ ≤ 2 + μ := by
      intro j _
      rcases max_choice ⌈e j / μ⌉ (-M) with h2 | h2 <;> rw [h2]
      · linarith [hceil j, he j]
      · push_cast; linarith
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one] at h2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), max_eq_right hi.le]
    push_cast at h2 ⊢
    nlinarith
  · push Not at h
    calc _ ≤ ∑ i, (e i + μ) := Finset.sum_le_sum fun i _ => by
          rw [max_eq_left (h i)]; exact hceil i
      _ = ∑ i, e i + n * μ := by simp [Finset.sum_add_distrib]
      _ < 0 := by rw [hμ]; linarith

/-- **Product consequence.** Let `L` consist of `n ≥ 2` independent linear forms in `n` variables
over `ℚ(e)`, and let `ε > 0`. Finitely many proper rational subspaces contain all nonzero integral
vectors `x` with `∏ i, |L i (x)| ≤ ‖x‖ ^ (-ε)`, where the norm is the largest absolute value of a
coordinate. -/
theorem product_theorem {n : ℕ} (hn : 2 ≤ n) (L : Fin n → Fin n → Qe)
    (hL : LinearIndependent Qe L) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (Submodule ℚ (Fin n → ℚ)), (∀ U ∈ F, U ≠ ⊤) ∧
      ∀ x : Fin n → ℤ, x ≠ 0 → ∏ i, |∑ j, (L i j : ℝ) * x j| ≤ ‖x‖ ^ (-ε) →
        ∃ U ∈ F, (fun j => (x j : ℚ)) ∈ U := by
  classical
  have hn0 : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  set c := min ε 1 with hc
  have hc0 : 0 < c := lt_min hε one_pos
  set μ := c / (2 * n) with hμdef
  have hμ0 : 0 < μ := by positivity
  have hμ : n * μ = c / 2 := by rw [hμdef]; field_simp
  set M : ℤ := ⌈(2 * (n : ℝ) + 1) / μ⌉ with hMdef
  have hM : 2 * (n : ℝ) + 1 ≤ M * μ := by
    rw [← div_le_iff₀ hμ0]; exact Int.le_ceil _
  have hbox : ∀ k : Fin n → ℤ, ∃ U : Submodule ℚ (Fin n → ℚ), U ≠ ⊤ ∧ ∃ H₀ : ℝ,
      ∑ i, (k i : ℝ) * μ < 0 → ∀ H ≥ H₀, ∀ x : Fin n → ℤ,
        (∀ i, |∑ j, (L i j : ℝ) * x j| ≤ H ^ ((k i : ℝ) * μ)) → (fun j => (x j : ℚ)) ∈ U := by
    intro k
    by_cases hk : ∑ i, (k i : ℝ) * μ < 0
    · obtain ⟨U, hU, H₀, h⟩ := box_theorem L hL (fun i => (k i : ℝ) * μ) hk
      exact ⟨U, hU, H₀, fun _ => h⟩
    · exact ⟨⊥, bot_ne_top, 0, fun h => absurd h hk⟩
  choose U hU H₀ hH₀ using hbox
  let T : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-M) ⌈2 / μ⌉
  set B : ℝ := ∑ i, ∑ j, |(L i j : ℝ)| with hB
  have hB0 : 0 ≤ B := by positivity
  set R : ℝ := 2 + B + ∑ k ∈ T, |H₀ k| with hR
  have hR2 : 2 + B ≤ R := le_add_of_nonneg_right (by positivity)
  let small : Finset (Fin n → ℤ) := (Finset.Icc (fun _ => -⌈R⌉) (fun _ => ⌈R⌉)).filter (· ≠ 0)
  refine ⟨(Finset.univ.image fun i => formKernel fun j => (L i j : ℝ)) ∪ T.image U ∪
    small.image fun x => Submodule.span ℚ {fun j => (x j : ℚ)}, ?_, ?_⟩
  · intro W hW
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hW
    rcases hW with (⟨i, rfl⟩ | ⟨k, -, rfl⟩) | ⟨x, -, rfl⟩
    · refine formKernel_ne_top fun h => hL.ne_zero i ?_
      funext j
      exact Subtype.ext (congrFun h j)
    · exact hU k
    · intro h
      have h1 := finrank_span_le_card (R := ℚ) ({fun j => (x j : ℚ)} : Set (Fin n → ℚ))
      rw [h, finrank_top, finrank_fin_fun, Set.toFinset_singleton, Finset.card_singleton] at h1
      omega
  intro x hx hprod
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  have hcoord : ∀ j, |(x j : ℝ)| ≤ ‖x‖ := fun j => by
    rw [← Int.norm_eq_abs]; exact norm_le_pi_norm x j
  by_cases hker : ∃ i, ∑ j, (L i j : ℝ) * x j = 0
  · obtain ⟨i, hi⟩ := hker
    refine ⟨_, Or.inl (Or.inl ⟨i, rfl⟩), ?_⟩
    change ∑ j, (L i j : ℝ) * ((x j : ℚ) : ℝ) = 0
    simpa using hi
  push Not at hker
  rcases le_or_gt ‖x‖ R with hxR | hxR
  · refine ⟨_, Or.inr ⟨x, ?_, rfl⟩, Submodule.mem_span_singleton_self _⟩
    simp only [small, Finset.mem_filter, Finset.mem_Icc, Pi.le_def]
    have h1 : ∀ j, |x j| ≤ ⌈R⌉ := fun j => by
      have := ((hcoord j).trans hxR).trans (Int.le_ceil R)
      exact_mod_cast this
    exact ⟨⟨fun j => (abs_le.1 (h1 j)).1, fun j => (abs_le.1 (h1 j)).2⟩, hx⟩
  set H := ‖x‖ with hHdef
  have hH2 : 2 < H := by linarith
  have hH0 : 0 < H := by linarith
  have hlog : 0 < Real.log H := Real.log_pos (by linarith)
  have hpos : ∀ i, 0 < |∑ j, (L i j : ℝ) * x j| := fun i => abs_pos.2 (hker i)
  let e : Fin n → ℝ := fun i => Real.log |∑ j, (L i j : ℝ) * x j| / Real.log H
  have hpow : ∀ i, H ^ e i = |∑ j, (L i j : ℝ) * x j| := by
    intro i
    rw [Real.rpow_def_of_pos hH0, mul_div_cancel₀ _ hlog.ne', Real.exp_log (hpos i)]
  have he2 : ∀ i, e i ≤ 2 := by
    intro i
    have h1 : |∑ j, (L i j : ℝ) * x j| ≤ B * H := by
      calc _ ≤ ∑ j, |(L i j : ℝ) * x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |(L i j : ℝ)| * H := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]; gcongr; exact hcoord j
        _ = (∑ j, |(L i j : ℝ)|) * H := by rw [Finset.sum_mul]
        _ ≤ B * H := by
            gcongr
            exact Finset.single_le_sum (f := fun i => ∑ j, |(L i j : ℝ)|)
              (fun _ _ => by positivity) (Finset.mem_univ i)
    rw [← Real.rpow_le_rpow_left_iff (x := H) (by linarith), hpow, Real.rpow_two]
    nlinarith
  have hsum : ∑ i, e i ≤ -c := by
    have h1 : H ^ (∑ i, e i) ≤ H ^ (-ε) := by
      rw [Real.rpow_sum_of_pos hH0]
      simpa only [hpow] using hprod
    have h2 := (Real.rpow_le_rpow_left_iff (by linarith)).1 h1
    linarith [min_le_left ε 1]
  let k : Fin n → ℤ := fun i => max ⌈e i / μ⌉ (-M)
  have hneg : ∑ i, (k i : ℝ) * μ < 0 :=
    rounded_sum hn0 (min_le_right _ _) hμ0 hμ hc0 hM he2 hsum
  have hM0 : 0 ≤ M := Int.ceil_nonneg (by positivity)
  have hkT : k ∈ T := by
    rw [Fintype.mem_piFinset]
    intro i
    refine Finset.mem_Icc.2 ⟨le_max_right _ _, max_le ?_ ?_⟩
    · exact Int.ceil_le_ceil (by gcongr; exact he2 i)
    · have : 0 ≤ ⌈2 / μ⌉ := Int.ceil_nonneg (by positivity)
      omega
  refine ⟨U k, Or.inl (Or.inr ⟨k, hkT, rfl⟩), hH₀ k hneg H ?_ x fun i => ?_⟩
  · have := Finset.single_le_sum (f := fun k => |H₀ k|) (fun _ _ => abs_nonneg _) hkT
    have h2 := le_abs_self (H₀ k)
    linarith
  · rw [← hpow i]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    rw [← div_le_iff₀ hμ0]
    refine (Int.le_ceil _).trans ?_
    exact_mod_cast le_max_left _ _

end HarmonicOvershoots
