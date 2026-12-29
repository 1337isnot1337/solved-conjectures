import Conjectures.RandomGraphRigidity.Deficit
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The dense case

For a constant edge probability `r` the random graph is `d`-rigid with probability tending to 1,
uniformly for `d ≤ (1 - ε) (1 - √(1 - r)) n` (`dense`).
-/

open Finset Filter Topology

namespace RandomGraphRigidity

open CodegreeRigidity (Cfg IsGen row rk rs R clq)

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The pairs with the end `v`. -/
def inc (v : V) : Finset (Sym2 V) := univ.image fun u => s(v, u)

theorem mk_injective (v : V) : Function.Injective fun u : V => s(v, u) :=
  fun _ _ h => Sym2.congr_right.1 h

theorem card_inc (v : V) : #(inc v) = Fintype.card V := by
  rw [inc, card_image_of_injective _ (mk_injective v), card_univ]

/-- The pairs from `v` to `T`. -/
theorem card_inc_le (Q : Finset (Sym2 V)) (v : V) (T : Finset V) :
    #(Q ∩ inc v) ≤ #(T.filter fun u => s(v, u) ∈ Q) + (Fintype.card V - #T) := by
  have h : Q ∩ inc v ⊆ ((T.filter fun u => s(v, u) ∈ Q) ∪ Tᶜ).image fun u => s(v, u) := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_inter.1 he
    obtain ⟨u, -, rfl⟩ := mem_image.1 h2
    refine mem_image.2 ⟨u, ?_, rfl⟩
    by_cases hu : u ∈ T
    · exact mem_union_left _ (mem_filter.2 ⟨hu, h1⟩)
    · exact mem_union_right _ (mem_compl.2 hu)
  refine (card_le_card h).trans (card_image_le.trans ((card_union_le _ _).trans_eq ?_))
  rw [card_compl]

theorem exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  rw [Real.exp_neg]
  refine (inv_anti₀ h2 h1).trans ?_
  rw [inv_le_iff_one_le_mul₀ h2]
  nlinarith [sq_nonneg (x ^ 2)]

/-- The random graph has no vertex of small degree. -/
theorem Pr_low_degree {r ρ : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hρ : 0 ≤ ρ) :
    Pr r (fun Q : Finset (Sym2 V) => ∃ v ∈ (univ : Finset V),
      (#(Q ∩ inc v) : ℝ) ≤ (1 - ρ) * r * Fintype.card V) ≤
      Fintype.card V * Real.exp (-(ρ ^ 2 / 2 * (r * Fintype.card V))) := by
  refine (Pr_exists_le h0 h1 univ _).trans ?_
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const, card_univ]
  refine Finset.sum_le_sum fun v _ => (Pr_card_le h0 h1 (inc v) hρ).trans ?_
  rw [Real.exp_le_exp, card_inc]
  have h2 := exp_neg_le hρ
  have h3 : 0 ≤ r * Fintype.card V := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

theorem mul_exp_neg_le {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    x * Real.exp (-(a * x)) ≤ 2 / (a ^ 2 * x) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ a * x by positivity)
  have h2 : (a * x) ^ 2 / 2 ≤ Real.exp (a * x) := by nlinarith [mul_pos ha hx]
  rw [Real.exp_neg, le_div_iff₀ (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div,
    div_le_iff₀ (Real.exp_pos _)]
  nlinarith

theorem rk_le_full {p : Cfg d V} (hp : IsGen p) (E : Set (Sym2 V)) :
    rk p E ≤ R d (Fintype.card V) := by
  rw [← rk_univ hp]; exact CodegreeRigidity.rk_mono p (Set.subset_univ _)

theorem card_sym2_le (V : Type*) [Fintype V] [DecidableEq V] :
    (Fintype.card (Sym2 V) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
  have h : Fintype.card (Sym2 V) ≤ Fintype.card V * Fintype.card V := by
    rw [← Fintype.card_prod]
    exact Fintype.card_le_of_surjective (fun x : V × V => s(x.1, x.2)) Sym2.mk_surjective
  rw [sq]; exact_mod_cast h

/-- The random graph `G ∪ Q` in two rounds: if `G` has almost full rank with high probability, then
the closure of the union is almost complete with high probability. -/
theorem Pr_two_rounds {r r₀ η : ℝ} (h0 : 0 ≤ r₀) (h1 : r₀ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hr : 1 - r = (1 - r₀) * (1 - η)) {p : Cfg d V} (hp : IsGen p) (b : ℕ) (L : ℝ) {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) :
    Pr r (fun Q : Finset (Sym2 V) => L ≤ #(missing p (Q : Set (Sym2 V)))) ≤
      Pr r₀ (fun G : Finset (Sym2 V) => rk p (G : Set (Sym2 V)) + b < R d (Fintype.card V)) +
        Real.exp (b * Real.log (1 / x) + x * η * Fintype.card (Sym2 V) - η * L) := by
  unfold Pr
  rw [← Ex_union hr, ← Ex_const (α := Sym2 V) r₀ (Real.exp _), ← Ex_add]
  refine Ex_mono h0 h1 fun G => ?_
  by_cases h : rk p (G : Set (Sym2 V)) + b < R d (Fintype.card V)
  · rw [ind_true h]
    exact (Pr_le_one hη0 hη1 fun Q => L ≤ #(missing p ((G ∪ Q : Finset _) : Set (Sym2 V)))).trans
      (le_add_of_nonneg_right (Real.exp_nonneg _))
  · rw [ind_false h, zero_add]
    have := Pr_missing_le hη0 hη1 hp (G : Set (Sym2 V)) (not_lt.1 h) L hx hx1
    simp only [coe_union]
    exact this

/-- The deterministic end of the dense case. -/
theorem full_of_degrees {c g m : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hg : 0 < g) (hgc : g ≤ c ^ 2 / 8)
    (hn : 4 / c ≤ Fintype.card V) (hd : (d : ℝ) ≤ (1 - c) * Fintype.card V) {p : Cfg d V}
    (hp : IsGen p) (Q : Finset (Sym2 V))
    (hM : (#(missing p (Q : Set (Sym2 V))) : ℝ) < g ^ 2 * (Fintype.card V : ℝ) ^ 2)
    (hdeg : ∀ v, m < #(Q ∩ inc v)) (hm : d + 2 * g * Fintype.card V ≤ m) :
    ∀ e, row p e ∈ rs p (Q : Set (Sym2 V)) := by
  obtain ⟨T, hT, hTc⟩ := exists_clique hc hc1 (γ := g ^ 2) (by positivity)
    (by calc g ^ 2 ≤ (c ^ 2 / 8) ^ 2 := by gcongr
          _ = _ := by ring) hn hd hp _ _ (fun e he => mem_missing.2 he) hM.le
  rw [Real.sqrt_sq hg.le] at hT
  refine absorb hp _ T hTc fun T' hTT' hT' => ?_
  obtain ⟨v, hv⟩ : ∃ v, v ∉ T' := by
    by_contra h
    push Not at h
    exact hT' (eq_univ_iff_forall.2 h)
  refine ⟨v, hv, T'.filter fun u => s(v, u) ∈ Q, filter_subset _ _, ?_, fun u hu =>
    CodegreeRigidity.row_mem (mem_filter.1 hu).2⟩
  have h1 := card_inc_le Q v T'
  have h2 : (#(Q ∩ inc v) : ℝ) ≤ #(T'.filter fun u => s(v, u) ∈ Q) + (Fintype.card V - #T') := by
    rw [← Nat.cast_sub (card_le_univ _)]; exact_mod_cast h1
  have h3 : (#T : ℝ) ≤ #T' := by exact_mod_cast card_le_card hTT'
  have h4 := hdeg v
  have : (d : ℝ) ≤ #(T'.filter fun u => s(v, u) ∈ Q) := by linarith
  exact_mod_cast this

theorem exponent_dense {η g n N β ℓ : ℝ} (hη : 0 ≤ η) (hβ : 0 ≤ β) (hℓ : 0 ≤ ℓ)
    (h : β * ℓ = η * g ^ 2 / 4) (hN : N ≤ n ^ 2) (hn : 1 ≤ n) :
    ⌊β * n ^ 2⌋₊ * ℓ + g ^ 2 / 2 * η * N - η * (g ^ 2 * n ^ 2) ≤ -(η * g ^ 2 / 4 * n) := by
  have h4 : (⌊β * n ^ 2⌋₊ : ℝ) * ℓ ≤ β * n ^ 2 * ℓ := by
    gcongr; exact Nat.floor_le (by positivity)
  have h5 : g ^ 2 / 2 * η * N ≤ g ^ 2 / 2 * η * n ^ 2 := by gcongr
  have h6 : η * g ^ 2 / 4 * n ≤ η * g ^ 2 / 4 * n ^ 2 := by
    gcongr; exact le_self_pow₀ hn (by norm_num)
  have h7 : β * n ^ 2 * ℓ = η * g ^ 2 / 4 * n ^ 2 := by rw [← h]; ring
  linarith

/-- The constants of the dense case. -/
theorem dense_constants {r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c q κ g η : ℝ, (1 - ε) * (1 - √(1 - r)) = 1 - c ∧ (0 < c ∧ c ≤ 1) ∧ (0 < q ∧ q < 1) ∧
      (0 < κ ∧ κ ≤ 1 ∧ q ≤ κ ^ 2 ∧ κ < c) ∧ (0 < g ∧ g ≤ c ^ 2 / 8 ∧ 1 - c + 3 * g ≤ r) ∧
      (0 < η ∧ η ≤ 1) ∧ 1 - r = (1 - (1 - q)) * (1 - η) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = √(1 - r) := ⟨_, rfl⟩
  have hσ2 : σ * σ = 1 - r := by rw [hσ]; exact Real.mul_self_sqrt (by linarith)
  have hσ0 : 0 < σ := by rw [hσ]; exact Real.sqrt_pos.2 (by linarith)
  have hσ1 : σ < 1 := by nlinarith
  rw [← hσ]
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (1 - ε) * (1 - σ) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; exact mul_pos (by linarith) (by linarith)
  have hθ1 : θ < 1 - σ := by rw [hθ]; nlinarith [mul_pos hε0 (sub_pos.2 hσ1)]
  have hθr : θ < r := by nlinarith
  rw [← hθ]
  -- the constants
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - θ := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (σ + c) / 2 := ⟨_, rfl⟩
  have hκσ : σ < κ := by linarith
  have hκκ : σ * σ < κ ^ 2 := by nlinarith
  obtain ⟨q, hq⟩ : ∃ q, q = (σ * σ + κ ^ 2) / 2 := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q < 1 := by nlinarith
  obtain ⟨g, hg⟩ : ∃ g, g = min (c ^ 2 / 8) ((r - θ) / 3) := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    rw [hg]; exact lt_min (by have : 0 < c := by linarith
                              positivity) (by linarith)
  have hg1 : g ≤ c ^ 2 / 8 := hg ▸ min_le_left _ _
  have hg2 : g ≤ (r - θ) / 3 := hg ▸ min_le_right _ _
  obtain ⟨η, hη⟩ : ∃ η, η = 1 - σ * σ / q := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    have : σ * σ / q < 1 := by rw [div_lt_one hq0]; linarith
    linarith
  have hη1 : η ≤ 1 := by
    have : 0 ≤ σ * σ / q := by positivity
    linarith
  have hrq : 1 - r = (1 - (1 - q)) * (1 - η) := by
    rw [hη, ← hσ2]; field_simp; ring
  exact ⟨c, q, κ, g, η, by linarith, ⟨by linarith, by linarith⟩, ⟨hq0, hq1⟩,
    ⟨by linarith, by linarith, by linarith, by linarith⟩, ⟨hg0, hg1, by linarith⟩, ⟨hη0, hη1⟩, hrq⟩

/-- **The dense case** of Theorem 1. -/
theorem dense {r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hε0 : 0 < ε) (hε1 : ε < 1) {δ : ℝ}
    (hδ : 0 < δ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d : ℕ, (d : ℝ) ≤ (1 - ε) * (1 - √(1 - r)) * n →
      ∀ p : Cfg d (Fin n), IsGen p → Pr r (fun Q : Finset (Sym2 (Fin n)) =>
        ¬ ∀ e, row p e ∈ rs p (Q : Set (Sym2 (Fin n)))) ≤ δ := by
  obtain ⟨c, q, κ, g, η, hc, ⟨hc0, hc1⟩, ⟨hq0, hq1⟩, ⟨hκ0, hκ1, hκq, hκc⟩, ⟨hg0, hg1, hg2⟩,
    ⟨hη0, hη1⟩, hrq⟩ := dense_constants hr0 hr1 hε0 hε1
  rw [hc]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (1 / (g ^ 2 / 2)) := ⟨_, rfl⟩
  have hc2 : c ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hg3 : g ^ 2 / 2 < 1 := by
    have : g ^ 2 ≤ 1 := pow_le_one₀ hg0.le (by linarith)
    linarith
  have hℓ0 : 0 < ℓ := by
    rw [hℓ]; exact Real.log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith)
  obtain ⟨β, hβ⟩ : ∃ β, β = η * g ^ 2 / (4 * ℓ) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβℓ : β * ℓ = η * g ^ 2 / 4 := by rw [hβ]; field_simp
  obtain ⟨A, hA⟩ : ∃ A, A = η * g ^ 2 / 4 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = (g / r) ^ 2 / 2 * r := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨n₁, hn₁⟩ := lemma_eight hq0.le hq1.le hκ0 hκ1 hκq hκc (show 0 < β * (δ / 3) by positivity)
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (max (4 / c) (max (2 / (A ^ 2 * (δ / 3)))
    (2 / (B ^ 2 * (δ / 3)))))
  refine ⟨max n₁ (n₂ + 1), fun n hn d hd p hp => ?_⟩
  have hnR : (n₂ : ℝ) + 1 ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn3 := (le_max_left _ _).trans hn₂
  have hn4 := ((le_max_left _ _).trans (le_max_right _ _)).trans hn₂
  have hn5 := ((le_max_right _ _).trans (le_max_right _ _)).trans hn₂
  have hn0 : (1 : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) n₂]
  have hn0' : (0 : ℝ) < n := by linarith
  have hsmall : ∀ a : ℝ, 0 < a → 2 / (a ^ 2 * (δ / 3)) ≤ n₂ →
      n * Real.exp (-(a * n)) ≤ δ / 3 := by
    intro a ha h
    refine (mul_exp_neg_le ha hn0').trans ?_
    have h' : 2 / (a ^ 2 * (δ / 3)) ≤ n := by linarith
    rw [div_le_iff₀ (by positivity)] at h' ⊢
    linarith
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  -- the three events
  have e1 := Pr_two_rounds (V := Fin n) (by linarith : 0 ≤ 1 - q) (by linarith : 1 - q ≤ 1) hη0.le
    hη1 hrq hp ⌊β * (n : ℝ) ^ 2⌋₊ (g ^ 2 * (n : ℝ) ^ 2) (x := g ^ 2 / 2) (by positivity) hg3.le
  have e2 : Pr (1 - q) (fun G : Finset (Sym2 (Fin n)) => rk p (G : Set (Sym2 (Fin n))) +
      ⌊β * (n : ℝ) ^ 2⌋₊ < R d (Fintype.card (Fin n))) ≤ δ / 3 := by
    rw [hcard]
    have h3 := Pr_markov (α := Sym2 (Fin n)) (by linarith : 0 ≤ 1 - q) (by linarith : 1 - q ≤ 1)
      (f := fun G => (R d n : ℝ) - rk p (G : Set (Sym2 (Fin n)))) (fun G => by
        have := rk_le_full hp (G : Set (Sym2 (Fin n)))
        rw [hcard] at this
        exact sub_nonneg.2 (Nat.cast_le.2 this)) (t := β * (n : ℝ) ^ 2) (by positivity)
    refine (Pr_mono (by linarith) (by linarith) fun G hG => ?_).trans (h3.trans ?_)
    · have h4 : β * (n : ℝ) ^ 2 < ⌊β * (n : ℝ) ^ 2⌋₊ + 1 := Nat.lt_floor_add_one _
      have h5 : (rk p (G : Set (Sym2 (Fin n))) : ℝ) + ⌊β * (n : ℝ) ^ 2⌋₊ + 1 ≤ R d n := by
        exact_mod_cast hG
      linarith
    · rw [div_le_iff₀ (by positivity)]
      refine (hn₁ n ((le_max_left _ _).trans hn) d hd p hp).trans_eq (by ring)
  have e3 : Real.exp (⌊β * (n : ℝ) ^ 2⌋₊ * Real.log (1 / (g ^ 2 / 2)) +
      g ^ 2 / 2 * η * Fintype.card (Sym2 (Fin n)) - η * (g ^ 2 * (n : ℝ) ^ 2)) ≤ δ / 3 := by
    refine le_trans ?_ (hsmall A hA0 hn4)
    refine le_trans (Real.exp_le_exp.2 ?_) (le_mul_of_one_le_left (Real.exp_nonneg _) hn0)
    have h3 := card_sym2_le (Fin n)
    rw [hcard] at h3
    rw [← hℓ, hA]
    exact exponent_dense hη0.le hβ0.le hℓ0.le hβℓ h3 hn0
  have e4 := Pr_low_degree (V := Fin n) hr0.le hr1.le (show 0 ≤ g / r by positivity)
  rw [hcard] at e4
  have e5 : (n : ℝ) * Real.exp (-((g / r) ^ 2 / 2 * (r * n))) ≤ δ / 3 := by
    have := hsmall B hB0 hn5
    rwa [hB, mul_assoc] at this
  refine le_trans (Pr_mono hr0.le hr1.le fun Q hQ => ?_)
    ((Pr_or_le hr0.le hr1.le _ _).trans ((add_le_add e1 e4).trans (by linarith)))
  by_contra hcon
  push Not at hcon
  obtain ⟨h3, h4⟩ := hcon
  refine hQ (full_of_degrees hc0 hc1 hg0 hg1 (by rw [hcard]; linarith)
    (by rw [hcard]; exact hd) hp Q (by rw [hcard]; exact h3) (fun v => h4 v (mem_univ v)) ?_)
  rw [hcard]
  have h5 : (1 - g / r) * r * n = (r - g) * n := by field_simp
  rw [h5]
  have h6 : (1 - c + 3 * g) * n ≤ r * n := by gcongr
  linarith

end RandomGraphRigidity
