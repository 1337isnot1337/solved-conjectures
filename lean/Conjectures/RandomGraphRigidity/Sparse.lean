import Conjectures.RandomGraphRigidity.Absorb

/-!
# The sparse case

For small edge probability `r` with `C log n ≤ r n` the random graph is `d`-rigid with probability
at least `1 - δ`, uniformly for `d ≤ (1 / 2 - ε) r n` (`sparse`).
-/

open Finset

namespace RandomGraphRigidity

open CodegreeRigidity (Cfg IsGen row rk rs R clq)

set_option linter.unusedSectionVars false

theorem exp_neg_le_of {δ y : ℝ} (hδ : 0 < δ) (h : 1 / δ ≤ y) : Real.exp (-y) ≤ δ := by
  have h1 : 1 / δ ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  rw [Real.exp_neg]
  rw [div_le_iff₀ hδ] at h1
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos y)]
  linarith

/-- The probability of a decreasing event is decreasing in the density. -/
theorem Pr_anti_param {α : Type*} [Fintype α] [DecidableEq α] {q r : ℝ} (h0 : 0 ≤ q) (hqr : q ≤ r)
    (h1 : r ≤ 1) {A : Finset α → Prop} (hA : ∀ F G, F ⊆ G → A G → A F) : Pr r A ≤ Pr q A := by
  have h := Ex_mono_param h0 hqr h1 (f := fun F => ind (¬ A F))
    fun F G hFG => ind_mono fun h h' => h (hA F G hFG h')
  have h2 := Pr_not (q := q) A
  have h3 := Pr_not (q := r) A
  unfold Pr at h2 h3 ⊢
  linarith

section numbers

variable {ε γ ρ ℓ α lam r n d s N J : ℝ}

theorem core_loss (hρ : 0 < ρ) (hn : 0 < n) (hd0 : 0 ≤ d) (hd : d ≤ r * n / 2)
    (hs : ρ * n / 2 ≤ s) : d ^ 2 * n / s ≤ r ^ 2 * n ^ 2 / (2 * ρ) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  rw [div_le_div_iff₀ hs0 (by positivity)]
  calc d ^ 2 * n * (2 * ρ) ≤ (r * n / 2) ^ 2 * n * (2 * ρ) := by gcongr
    _ = r ^ 2 * n ^ 2 * (ρ * n / 2) := by ring
    _ ≤ _ := by gcongr

theorem exponent_stage (hρ : 0 < ρ) (hn : 0 < n) (hr : 0 < r) (hd0 : 0 ≤ d)
    (hd : d ≤ r * n / 2) (hs : ρ * n / 2 ≤ s) (hℓ : 0 ≤ ℓ) (hε : 0 < ε) (hlam : 0 < lam)
    (hJ : 0 < J) (hN : N ≤ n ^ 2) (h : r * ℓ * (8 * J) ≤ ε * lam * ρ) :
    ⌊d ^ 2 * n / s⌋₊ * ℓ + lam / 2 * (ε * r / (4 * J)) * N - ε * r / (4 * J) * (lam * n ^ 2) ≤
      -(ε * lam / (16 * J) * (r * n * n)) := by
  have h1 := core_loss hρ hn hd0 hd hs
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have h2 : (⌊d ^ 2 * n / s⌋₊ : ℝ) * ℓ ≤ r ^ 2 * n ^ 2 / (2 * ρ) * ℓ := by
    gcongr; exact (Nat.floor_le (by positivity)).trans h1
  have h3 : r ^ 2 * n ^ 2 / (2 * ρ) * ℓ ≤ ε * lam / (16 * J) * (r * n * n) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc r ^ 2 * n ^ 2 * ℓ * (16 * J) = 2 * r * n ^ 2 * (r * ℓ * (8 * J)) := by ring
      _ ≤ 2 * r * n ^ 2 * (ε * lam * ρ) := by gcongr
      _ = _ := by ring
  have h4 : lam / 2 * (ε * r / (4 * J)) * N ≤ lam / 2 * (ε * r / (4 * J)) * n ^ 2 := by gcongr
  have h5 : lam / 2 * (ε * r / (4 * J)) * n ^ 2 - ε * r / (4 * J) * (lam * n ^ 2) =
      -(2 * (ε * lam / (16 * J) * (r * n * n))) := by field_simp; ring
  linarith

theorem exponent_last (hρ : 0 < ρ) (hn : 0 < n) (hr : 0 < r) (hd0 : 0 ≤ d)
    (hd : d ≤ r * n / 2) (hs : ρ * n / 2 ≤ s) (hℓ : 0 ≤ ℓ) (hε : 0 < ε) (hγ : 0 < γ)
    (hα0 : 0 ≤ α) (hN : N ≤ n ^ 2) (hα : α * ℓ = ε * γ / 16) (h : r * ℓ * 16 ≤ ε * γ * ρ) :
    ⌊d * (α * n) + d ^ 2 * n / s⌋₊ * ℓ + γ / 2 * (ε * r / 4) * N - ε * r / 4 * (γ * n ^ 2) ≤
      -(ε * γ / 16 * (r * n * n)) := by
  have h1 := core_loss hρ hn hd0 hd hs
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have h2 : (⌊d * (α * n) + d ^ 2 * n / s⌋₊ : ℝ) * ℓ ≤
      (r * n / 2 * (α * n) + r ^ 2 * n ^ 2 / (2 * ρ)) * ℓ := by
    gcongr
    refine (Nat.floor_le (by positivity)).trans (add_le_add ?_ h1)
    gcongr
  have h3 : r ^ 2 * n ^ 2 / (2 * ρ) * ℓ ≤ ε * γ / 32 * (r * n * n) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc r ^ 2 * n ^ 2 * ℓ * 32 = 2 * r * n ^ 2 * (r * ℓ * 16) := by ring
      _ ≤ 2 * r * n ^ 2 * (ε * γ * ρ) := by gcongr
      _ = _ := by ring
  have h4 : γ / 2 * (ε * r / 4) * N ≤ γ / 2 * (ε * r / 4) * n ^ 2 := by gcongr
  have h5 : r * n / 2 * (α * n) * ℓ = ε * γ / 32 * (r * n * n) := by
    linear_combination (r * n * n / 2) * hα
  linarith

/-- The first round with its union bound. -/
theorem exponent_first {m : ℕ} (hε : 0 < ε) (hα : 0 < α) {q : ℝ} (hq : r / 2 ≤ q)
    (h : 32 / (ε ^ 2 * α) ≤ r * m) :
    2 ^ m * Real.exp (-(ε ^ 2 / 8 * (q * α * (m : ℝ) ^ 2))) ≤ Real.exp (-m) := by
  have h2 : (2 : ℝ) ^ m ≤ Real.exp m := by
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ m ≤ Real.exp 1 ^ m := by gcongr
      _ = Real.exp m := by rw [← Real.exp_nat_mul, mul_one]
  calc _ ≤ Real.exp m * Real.exp (-(2 * m)) := by
        refine mul_le_mul h2 (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_nonneg _)
          (Real.exp_nonneg _)
        rw [div_le_iff₀ (by positivity)] at h
        calc 2 * (m : ℝ) = m / 16 * 32 := by ring
          _ ≤ m / 16 * (r * m * (ε ^ 2 * α)) := by gcongr
          _ = ε ^ 2 / 8 * (r / 2 * α * (m : ℝ) ^ 2) := by ring
          _ ≤ _ := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem density_le (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) {j : ℕ} (hj : 1 ≤ j) :
    1 - r ≤ (1 - (1 - ε / 2) * r) * (1 - ε * r / (4 * j)) ^ j * (1 - ε * r / 4) := by
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : ε * r ≤ 1 := (mul_le_of_le_one_left hr0 hε1.le).trans hr1
  have h2 : ε * r / (4 * j) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h3 := one_add_mul_le_pow (a := -(ε * r / (4 * j))) (by linarith) j
  have h4 : (j : ℝ) * -(ε * r / (4 * j)) = -(ε * r / 4) := by field_simp
  rw [h4] at h3
  have h5 : 0 ≤ ε * r := by positivity
  have h6 : (1 - ε / 2) * r ≤ r := by nlinarith
  have h7 : 0 ≤ (1 - ε / 2) * r := mul_nonneg (by linarith) hr0
  calc 1 - r ≤ (1 - (1 - ε / 2) * r) * (1 + -(ε * r / 4)) * (1 - ε * r / 4) := by
        nlinarith [mul_nonneg h5 h5, mul_nonneg h7 h5, mul_nonneg (mul_nonneg h5 h5)
          (show 0 ≤ 1 - (1 - ε / 2) * r by linarith)]
    _ ≤ _ := by
        rw [← sub_eq_add_neg] at h3 ⊢
        have : 0 ≤ 1 - ε * r / 4 := by linarith
        have : 0 ≤ 1 - (1 - ε / 2) * r := by linarith
        gcongr
        rwa [sub_eq_add_neg 1 (ε * r / (4 * j))]

end numbers

/-- The error bounds of Steps 1 to 3 of the sparse case, for given constants. -/
theorem Pr_missing_bound {ε γ α lam r : ℝ} {n j s d : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ)
    (hγ1 : γ / 2 ≤ 1) (hα0 : 0 < α) (hlam0 : 0 < lam) (hlam1 : lam / 2 ≤ 1)
    (hlam : lam ≤ ε ^ 2 / 16 * α) (hj1 : 1 ≤ j) (hjα : (1 - ε ^ 2 / 32) ^ j ≤ α)
    (hαℓ : α * Real.log (1 / (γ / 2)) = ε * γ / 16) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hr2 : r * Real.log (1 / (γ / 2)) * 16 ≤ ε * γ * (ε ^ 2 / 32))
    (hr3 : r * Real.log (1 / (lam / 2)) * (8 * j) ≤ ε * lam * (ε ^ 2 / 32))
    (hn0 : (1 : ℝ) ≤ n) (hC : 32 / (ε ^ 2 * α) ≤ r * n) (hs1 : 1 ≤ s)
    (hs2 : (s : ℝ) ≤ ε ^ 2 / 32 * n) (hs3 : ε ^ 2 / 32 * n / 2 ≤ s)
    (hd : (d : ℝ) ≤ (1 / 2 - ε) * (r * n)) {p : Cfg d (Fin n)} (hp : IsGen p) :
    Pr r (fun Q : Finset (Sym2 (Fin n)) =>
      γ * (n : ℝ) ^ 2 ≤ #(missing p (Q : Set (Sym2 (Fin n))))) ≤
      Real.exp (-n) + j * Real.exp (-(ε * lam / (16 * j) * (r * n * n))) +
        Real.exp (-(ε * γ / 16 * (r * n * n))) := by
  have hρ0 : 0 < ε ^ 2 / 32 := by positivity
  have hℓ0 : 0 ≤ Real.log (1 / (γ / 2)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hℓ₂0 : 0 ≤ Real.log (1 / (lam / 2)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj1
  have hnn : 0 < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hrn0 : 0 ≤ r * n := by positivity
  have hd' : (d : ℝ) ≤ r * n / 2 := by nlinarith
  have hN := card_sym2_le (Fin n)
  rw [hcard] at hN
  -- the densities of the rounds
  obtain ⟨η, hη⟩ : ∃ η, η = ε * r / (4 * j) := ⟨_, rfl⟩
  have hjR1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hεr : ε * r ≤ 1 := (mul_le_of_le_one_left hr0.le hε1.le).trans hr1
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_iff₀ (by positivity)]; linarith
  have hq0 : 0 ≤ (1 - ε / 2) * r := mul_nonneg (by linarith) hr0.le
  have hq1 : (1 - ε / 2) * r ≤ 1 := by nlinarith
  have hq2 : r / 2 ≤ (1 - ε / 2) * r := by nlinarith
  have e₁ := Pr_not_contracted_le (V := Fin n) (α := α) hq0 hq1 hε0 hε1 hp (by
    rw [hcard]
    refine hd.trans ?_
    have : 0 ≤ ε ^ 2 * (r * n) := by positivity
    have : 0 ≤ ε * (r * n) := by positivity
    linarith)
  rw [hcard] at e₁
  have e₁' := e₁.trans (exponent_first hε0 hα0 hq2 hC)
  have e₂ : ∀ G : Finset (Sym2 (Fin n)), Contracted p α ε G →
      α * Fintype.card (Fin n) ≤ #(vcore (cls p G) s)ᶜ →
      Pr η (fun Q : Finset (Sym2 (Fin n)) => (1 - ε ^ 2 / 32) * #(vcore (cls p G) s)ᶜ <
        #(vcore (cls p (G ∪ Q)) s)ᶜ) ≤
        Real.exp (-(ε * lam / (16 * j) * (r * n * n))) := by
    intro G hG hGα
    refine (Pr_stage_le hη0 hη1 hε0 hp hnn hs1 (by rw [hcard]; exact hs2) G hG hGα
      (x := lam / 2) (by positivity) hlam1).trans ?_
    rw [hcard]
    refine Real.exp_le_exp.2 (le_trans ?_ (exponent_stage (N := Fintype.card (Sym2 (Fin n))) hρ0
      (by linarith) hr0 (Nat.cast_nonneg d) hd' hs3 hℓ₂0 hε0 hlam0 hjR hN hr3))
    rw [← hη]
    have : η * (lam * (n : ℝ) ^ 2) ≤ η * (ε ^ 2 / 16 * α * (n : ℝ) ^ 2) := by gcongr
    linarith
  have e₃ := Pr_rounds_le hq0 hq1 hη0 hη1 hε1 hε0 p s (by positivity) e₁' e₂ j
  have hX0 : 0 ≤ (1 - (1 - ε / 2) * r) * (1 - η) ^ j :=
    mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  have hX1 : (1 - (1 - ε / 2) * r) * (1 - η) ^ j ≤ 1 :=
    (mul_le_of_le_one_right (by linarith) (pow_le_one₀ (by linarith) (by linarith))).trans
      (by linarith)
  -- the last round
  have e₄ := Pr_two_rounds (V := Fin n) (η := ε * r / 4) (by linarith) (by linarith)
    (by positivity) (by linarith) (sub_sub_cancel (1 : ℝ) _ :
      1 - (1 - (1 - (1 - (1 - (1 - ε / 2) * r) * (1 - η) ^ j)) * (1 - ε * r / 4)) = _) hp
    ⌊d * (α * n) + (d : ℝ) ^ 2 * n / s⌋₊ (γ * (n : ℝ) ^ 2) (x := γ / 2) (by positivity) hγ1
  have e₅ := Real.exp_le_exp.2 (exponent_last (N := Fintype.card (Sym2 (Fin n))) hρ0
    (by linarith) hr0 (Nat.cast_nonneg d) hd' hs3 hℓ0 hε0 hγ0 hα0.le hN hαℓ hr2)
  have e₆ : Pr (1 - (1 - (1 - ε / 2) * r) * (1 - η) ^ j) (fun G : Finset (Sym2 (Fin n)) =>
      rk p (G : Set (Sym2 (Fin n))) + ⌊d * (α * n) + (d : ℝ) ^ 2 * n / s⌋₊ <
        R d (Fintype.card (Fin n))) ≤
      Real.exp (-n) + j * Real.exp (-(ε * lam / (16 * j) * (r * n * n))) := by
    refine le_trans (Pr_mono (by linarith) (by linarith) fun G hG => ?_) e₃
    by_contra hcon
    push Not at hcon
    obtain ⟨-, h2⟩ := hcon
    refine absurd hG (not_lt.2 ?_)
    have h3 := rk_after_rounds (α := α) hp hs1 (G : Set (Sym2 (Fin n))) (by
      rcases le_total (α * Fintype.card (Fin n)) (#(vcore (cls p G) s)ᶜ : ℝ) with h | h
      · refine (h2 h).trans ?_
        gcongr
      · exact h)
    rw [hcard] at h3 ⊢
    exact h3
  have hdens := density_le hr0.le hr1 hε0 hε1 hj1
  rw [← hη] at hdens
  have hY0 : 0 ≤ (1 - (1 - ε / 2) * r) * (1 - η) ^ j * (1 - ε * r / 4) :=
    mul_nonneg hX0 (by linarith)
  have hY1 : (1 - (1 - ε / 2) * r) * (1 - η) ^ j * (1 - ε * r / 4) ≤ 1 := by
    have : 0 ≤ ε * r := by positivity
    exact (mul_le_of_le_one_right hX0 (by linarith)).trans hX1
  rw [sub_sub_cancel] at e₄
  have e₈ : Pr r (fun Q : Finset (Sym2 (Fin n)) =>
      γ * (n : ℝ) ^ 2 ≤ #(missing p (Q : Set (Sym2 (Fin n))))) ≤
      Pr (1 - (1 - (1 - ε / 2) * r) * (1 - η) ^ j * (1 - ε * r / 4))
        (fun Q : Finset (Sym2 (Fin n)) =>
          γ * (n : ℝ) ^ 2 ≤ #(missing p (Q : Set (Sym2 (Fin n))))) := by
    refine Pr_anti_param (by linarith) (by linarith) hr1 fun F G hFG h => h.trans ?_
    exact Nat.cast_le.2 (card_le_card (missing_anti p (coe_subset.2 hFG)))
  linarith

/-- **Steps 1 to 3** of the sparse case: the closure of the random graph is almost complete. -/
theorem sparse_missing {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ rs' > 0, ∃ C : ℝ, ∀ (n : ℕ) (r : ℝ), 0 < r → r ≤ rs' → r ≤ 1 → C ≤ r * n → ∀ d : ℕ,
      (d : ℝ) ≤ (1 / 2 - ε) * (r * n) → ∀ p : Cfg d (Fin n), IsGen p →
        Pr r (fun Q : Finset (Sym2 (Fin n)) =>
          1 / 4096 * (n : ℝ) ^ 2 ≤ #(missing p (Q : Set (Sym2 (Fin n))))) ≤ δ := by
  -- the constants
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 1 / 4096 := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; norm_num
  have hγ1 : γ / 2 ≤ 1 := by rw [hγ]; norm_num
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (1 / (γ / 2)) := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by rw [hℓ, hγ]; exact Real.log_pos (by norm_num)
  obtain ⟨α, hα⟩ : ∃ α, α = ε * γ / 16 / ℓ := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  have hαℓ : α * ℓ = ε * γ / 16 := by rw [hα, div_mul_cancel₀ _ hℓ0.ne']
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ε ^ 2 / 32 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ < 1 := by rw [hρ]; nlinarith
  obtain ⟨j₀, hj₀⟩ := exists_pow_lt_of_lt_one hα0 (show 1 - ρ < 1 by linarith)
  obtain ⟨j, hj⟩ : ∃ j, j = j₀ + 1 := ⟨_, rfl⟩
  have hj1 : 1 ≤ j := by omega
  have hjα : (1 - ρ) ^ j ≤ α := by
    refine le_trans ?_ hj₀.le
    rw [hj]
    exact pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ _)
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj1
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = ε ^ 2 / 16 * min α 1 := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hlam1 : lam / 2 ≤ 1 := by
    have : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1.le
    have h2 : ε ^ 2 / 16 * min α 1 ≤ ε ^ 2 / 16 * 1 := by gcongr; exact min_le_right _ _
    rw [hlam]; linarith
  obtain ⟨ℓ₂, hℓ₂⟩ : ∃ ℓ₂, ℓ₂ = Real.log (1 / (lam / 2)) := ⟨_, rfl⟩
  have hℓ₂0 : 0 ≤ ℓ₂ := by
    rw [hℓ₂]; exact Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, A₂ = ε * lam / (16 * j) := ⟨_, rfl⟩
  have hA₂0 : 0 < A₂ := by rw [hA₂]; positivity
  obtain ⟨A₃, hA₃⟩ : ∃ A₃, A₃ = ε * γ / 16 := ⟨_, rfl⟩
  have hA₃0 : 0 < A₃ := by rw [hA₃]; positivity
  refine ⟨min (ε * γ * ρ / (ℓ * 16)) (ε * lam * ρ / ((ℓ₂ + 1) * (8 * j))), by
    apply lt_min <;> positivity, max (max 1 (2 / ρ)) (max (max (32 / (ε ^ 2 * α)) (1 / (δ / 3)))
      (max (1 / (δ / (3 * j)) / A₂) (1 / (δ / 3) / A₃))), fun n r hr0 hrs hr1 hC d hd p hp => ?_⟩
  obtain ⟨⟨hC1, hC2⟩, ⟨hC3, hC4⟩, hC5, hC6⟩ := by
    simpa only [max_le_iff] using hC
  have hr2 : r * ℓ * 16 ≤ ε * γ * ρ := by
    have := hrs.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hr3 : r * ℓ₂ * (8 * j) ≤ ε * lam * ρ := by
    have := hrs.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    refine le_trans ?_ this
    rw [mul_assoc]
    gcongr
    linarith
  have hn1 : r * n ≤ n := mul_le_of_le_one_left (Nat.cast_nonneg n) hr1
  have hn0 : (1 : ℝ) ≤ n := by linarith
  -- the threshold of the core
  obtain ⟨s, hs⟩ : ∃ s, s = ⌊ρ * n⌋₊ := ⟨_, rfl⟩
  have hρn : 2 ≤ ρ * n := by
    have : 2 / ρ ≤ n := hC2.trans hn1
    rwa [div_le_iff₀' hρ0] at this
  have hs1 : 1 ≤ s := by rw [hs]; exact Nat.le_floor (by push_cast; linarith)
  have hs2 : (s : ℝ) ≤ ρ * n := by rw [hs]; exact Nat.floor_le (by linarith)
  have hs3 : ρ * n / 2 ≤ s := by
    have := Nat.lt_floor_add_one (ρ * n)
    rw [← hs] at this
    linarith
  have hrnn : r * n ≤ r * n * n := le_mul_of_one_le_right (by linarith) hn0
  have h := Pr_missing_bound hε0 hε1 hγ0 hγ1 hα0 hlam0 hlam1
    (by rw [hlam]; gcongr; exact min_le_left _ _) hj1 (hρ ▸ hjα) (hℓ ▸ hαℓ) hr0 hr1
    (by rw [← hℓ, ← hρ]; exact hr2) (by rw [← hℓ₂, ← hρ]; exact hr3) hn0 hC3 hs1
    (hρ ▸ hs2) (hρ ▸ hs3) hd hp
  rw [← hA₂, ← hA₃, hγ] at h
  refine h.trans ?_
  have h1 := exp_neg_le_of (show 0 < δ / 3 by positivity) (hC4.trans hn1)
  have h2 : Real.exp (-(A₂ * (r * n * n))) ≤ δ / (3 * j) := by
    rw [div_le_iff₀' hA₂0] at hC5
    exact exp_neg_le_of (by positivity) (hC5.trans (by gcongr))
  have h3 : Real.exp (-(A₃ * (r * n * n))) ≤ δ / 3 := by
    rw [div_le_iff₀' hA₃0] at hC6
    exact exp_neg_le_of (by positivity) (hC6.trans (by gcongr))
  have h4 : (j : ℝ) * Real.exp (-(A₂ * (r * n * n))) ≤ j * (δ / (3 * j)) := by gcongr
  have h5 : (j : ℝ) * (δ / (3 * j)) = δ / 3 := by field_simp
  linarith

/-- **The sparse case** of Theorem 1. -/
theorem sparse {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r₀ > 0, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℝ, 0 < r → r ≤ r₀ → r ≤ 1 →
      C * Real.log n ≤ r * n → ∀ d : ℕ, (d : ℝ) ≤ (1 / 2 - ε) * (r * n) →
        ∀ p : Cfg d (Fin n), IsGen p → Pr r (fun Q : Finset (Sym2 (Fin n)) =>
          ¬ ∀ e, row p e ∈ rs p (Q : Set (Sym2 (Fin n)))) ≤ δ := by
  obtain ⟨r₀, hr₀, C, hC⟩ := sparse_missing hε0 hε1 (show 0 < δ / 2 by positivity)
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max 8 (6 / δ))
  refine ⟨r₀, hr₀, max |C| (max (4 / ε ^ 2) 8), n₀, fun n hn r hr0 hr hr1 hrn d hd p hp => ?_⟩
  have hnR : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  have hn8 : (8 : ℝ) ≤ n := by linarith [le_max_left (8 : ℝ) (6 / δ)]
  have hnδ : 6 / δ ≤ n := by linarith [le_max_right (8 : ℝ) (6 / δ)]
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    linarith [Real.exp_one_lt_d9]
  have hbound : ∀ a, a ≤ max |C| (max (4 / ε ^ 2) 8) → a * Real.log n ≤ r * n := fun a ha =>
    le_trans (by gcongr) hrn
  have h1 : C ≤ r * n := by
    refine le_trans ((le_abs_self C).trans ?_) (hbound |C| (le_max_left _ _))
    exact le_mul_of_one_le_right (abs_nonneg _) hlog
  have h2 := hbound _ ((le_max_left _ _).trans (le_max_right _ _))
  have h3 := hbound _ ((le_max_right _ _).trans (le_max_right _ _))
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hsq : n * Real.exp (-(2 * Real.log n)) = 1 / n := by
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hn0]; field_simp
  have e₁ := hC n r hr0 hr hr1 h1 d hd p hp
  have e₂ := Pr_low_degree (V := Fin n) hr0.le hr1 hε0.le
  rw [hcard] at e₂
  have e₂' : (n : ℝ) * Real.exp (-(ε ^ 2 / 2 * (r * n))) ≤ 1 / n := by
    rw [← hsq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hn0.le
    calc 2 * Real.log n = ε ^ 2 / 2 * (4 / ε ^ 2 * Real.log n) := by field_simp; ring
      _ ≤ _ := by gcongr
  have e₃ := Pr_dense_spot_le (V := Fin n) hr0.le hr1
  rw [hcard] at e₃
  have e₃' : Real.exp (n * Real.exp (-(r * n / 4))) - 1 ≤ 2 / n := by
    have h4 : n * Real.exp (-(r * n / 4)) ≤ 1 / n := by
      rw [← hsq]; gcongr; linarith
    have h5 : (1 : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; linarith
    have h6 := Real.abs_exp_sub_one_le (x := 1 / n) (by rwa [abs_of_nonneg (by positivity)])
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 / n by positivity)] at h6
    have h7 := Real.exp_le_exp.2 h4
    calc _ ≤ Real.exp (1 / n) - 1 := by linarith
      _ ≤ 2 * (1 / n) := (le_abs_self _).trans h6
      _ = _ := by ring
  have h4 : 3 / (n : ℝ) ≤ δ / 2 := by
    rw [div_le_iff₀ hδ] at hnδ
    rw [div_le_iff₀ hn0]; linarith
  have h5 : (1 : ℝ) / n + 2 / n = 3 / n := by ring
  refine le_trans (Pr_mono hr0.le hr1 fun Q hQ => ?_) ((Pr_or_le hr0.le hr1 _ _).trans
    ((add_le_add e₁ ((Pr_or_le hr0.le hr1 _ _).trans (add_le_add e₂ e₃))).trans (by linarith)))
  by_contra hcon
  push Not at hcon
  obtain ⟨h6, h7, h8⟩ := hcon
  refine hQ (full_of_no_spot hr0.le hr1 hε0.le (by rw [hcard]; exact_mod_cast hn8)
    (by rw [hcard]; exact hd) hp Q (by rw [hcard]; exact h6)
    (fun v => by rw [hcard]; exact h7 v (mem_univ v)) fun Z hZ hZn => ?_)
  rw [hcard] at hZn ⊢
  exact h8 Z (mem_filter.2 ⟨mem_univ _, hZ, hZn⟩)

end RandomGraphRigidity
