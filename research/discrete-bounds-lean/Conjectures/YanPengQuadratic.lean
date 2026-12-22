import Conjectures.YanPengLinearPerfection

/-!
# Combinatorial and analytic lemmas for the quadratic edge bound (`QUADRATIC.md`)

Proves the key self-contained lemmas used in `QUADRATIC.md`:
* `host_prune_count`: vertex deletion bound (Section 2, deleting vertices with
  `p₀({y}) > 40 A / t` removes at most `D₀ / 4` vertices),
* `greedy_disjoint_groups`: partitioning edges of bounded trace degree
  into at most `r * k + 1` groups whose traces `e ∩ H` are pairwise disjoint (Section 4),
* `inv_sq_partial_sum_le_two`: `∑_{j < J} 1 / (j + 1)^2 ≤ 2` (Section 4),
* `level_sum_bound`: summing level upper bounds over dyadic intervals `I_j = (2^{-j-1}, 2^{-j}]`
  (Section 4).
-/

open Finset

namespace YanPengLinearPerfection

/-- Section 2 vertex pruning bound (`QUADRATIC.md`):
if `0 ≤ p₀ y` for all `y ∈ U` and `∑ y ∈ U, p₀ y = N₀ * ρ₀` with `ρ₀ ≤ A * (D₀ + 1) / t^2`,
`N₀ ≤ 5 * t`, and `1 ≤ D₀`, then at most `D₀ / 4` vertices satisfy `p₀ y > 40 * A / t`. -/
theorem host_prune_count {V : Type*} [DecidableEq V] {U : Finset V}
    {p₀ : V → ℝ} (hp : ∀ y ∈ U, 0 ≤ p₀ y)
    {A ρ₀ t D₀ : ℝ} (hA : 0 < A) (ht : 0 < t) (hD : 1 ≤ D₀)
    (hN : (U.card : ℝ) ≤ 5 * t)
    (hsum : ∑ y ∈ U, p₀ y = (U.card : ℝ) * ρ₀)
    (hρ : ρ₀ ≤ A * (D₀ + 1) / t ^ 2) :
    ((U.filter (fun y => 40 * A / t < p₀ y)).card : ℝ) ≤ D₀ / 4 := by
  set B := U.filter (fun y => 40 * A / t < p₀ y)
  have h1 : (B.card : ℝ) * (40 * A / t) ≤ ∑ y ∈ U, p₀ y := by
    calc (B.card : ℝ) * (40 * A / t)
        = ∑ _y ∈ B, (40 * A / t) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ B, p₀ y := sum_le_sum fun y hy => (mem_filter.mp hy).2.le
      _ ≤ ∑ y ∈ U, p₀ y := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y hy _ => hp y hy)
  have h2 : (U.card : ℝ) * ρ₀ ≤ (5 * t) * (A * (D₀ + 1) / t ^ 2) := by
    have hpos : 0 ≤ A * (D₀ + 1) / t ^ 2 :=
      div_nonneg (mul_nonneg hA.le (by linarith)) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hN hpos)
  have hpos : (0 : ℝ) < 40 * A / t := by positivity
  have h3 : (B.card : ℝ) * (40 * A / t) ≤ (5 * t) * (A * (D₀ + 1) / t ^ 2) :=
    h1.trans (hsum.le.trans h2)
  have h4 : (5 * t) * (A * (D₀ + 1) / t ^ 2) = ((D₀ + 1) / 8) * (40 * A / t) := by
    field_simp [ht.ne']; ring
  rw [h4] at h3
  have h5 : (B.card : ℝ) ≤ (D₀ + 1) / 8 := le_of_mul_le_mul_right h3 hpos
  linarith

/-- Greedy partition into disjoint traces (`QUADRATIC.md` Section 4):
given a finite family `E` of `r`-sets and a subset `H` whose vertices each lie in at most
`k` edges of `E`, there is a coloring `c : Finset V → Fin (r * k + 1)`
such that distinct edges `e₁, e₂ ∈ E` with the same color have disjoint traces `e₁ ∩ H` and
`e₂ ∩ H`. -/
theorem greedy_disjoint_groups {V : Type*} [DecidableEq V]
    {r k : ℕ} {H : Finset V}
    (E : Finset (Finset V))
    (hE_card : ∀ e ∈ E, e.card = r)
    (hE_deg : ∀ u ∈ H, (E.filter (fun e => u ∈ e)).card ≤ k) :
    ∃ c : Finset V → Fin (r * k + 1),
      ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → c e₁ = c e₂ → Disjoint (e₁ ∩ H) (e₂ ∩ H) := by
  induction E using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ⟨0, Nat.succ_pos _⟩, fun e₁ h => absurd h (notMem_empty e₁)⟩
  | @insert e E' heE' ih =>
    have hE'_card : ∀ e' ∈ E', e'.card = r :=
      fun e' he' => hE_card e' (mem_insert_of_mem he')
    have hE'_deg : ∀ u ∈ H, (E'.filter (fun e' => u ∈ e')).card ≤ k := by
      intro u hu
      calc (E'.filter (fun e' => u ∈ e')).card
          ≤ ((insert e E').filter (fun e' => u ∈ e')).card :=
            card_le_card (filter_subset_filter _ (subset_insert e E'))
        _ ≤ k := hE_deg u hu
    obtain ⟨c', hc'⟩ := ih hE'_card hE'_deg
    -- Edges in `E'` whose trace meets `e ∩ H`
    set bad := E'.filter (fun e' => ¬ Disjoint (e ∩ H) (e' ∩ H))
    have hbad_sub : bad ⊆ (e ∩ H).biUnion (fun u => E'.filter (fun e' => u ∈ e')) := by
      intro e' he'
      simp only [bad, mem_filter] at he'
      obtain ⟨u, hu1, hu2⟩ := Finset.not_disjoint_iff.mp he'.2
      rw [mem_biUnion]
      exact ⟨u, hu1, mem_filter.mpr ⟨he'.1, (mem_inter.mp hu2).1⟩⟩
    have hbad_card : bad.card ≤ r * k := by
      calc bad.card
          ≤ ((e ∩ H).biUnion (fun u => E'.filter (fun e' => u ∈ e'))).card :=
            card_le_card hbad_sub
        _ ≤ ∑ u ∈ e ∩ H, (E'.filter (fun e' => u ∈ e')).card := card_biUnion_le
        _ ≤ ∑ _u ∈ e ∩ H, k := sum_le_sum fun u hu => hE'_deg u (mem_inter.mp hu).2
        _ = (e ∩ H).card * k := by rw [sum_const, smul_eq_mul]
        _ ≤ e.card * k := Nat.mul_le_mul_right k (card_le_card inter_subset_left)
        _ = r * k := by rw [hE_card e (mem_insert_self e E')]
    have hused_lt : (bad.image c').card < (univ : Finset (Fin (r * k + 1))).card := by
      rw [card_univ, Fintype.card_fin]
      calc (bad.image c').card ≤ bad.card := card_image_le
        _ ≤ r * k := hbad_card
        _ < r * k + 1 := Nat.lt_succ_self _
    have hne : ((univ : Finset (Fin (r * k + 1))) \ bad.image c').Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (subset_univ _)]
      omega
    obtain ⟨col, hcol⟩ := hne
    rw [mem_sdiff] at hcol
    refine ⟨Function.update c' e col, ?_⟩
    intro e₁ he₁ e₂ he₂ hne₁₂ hceq
    rw [mem_insert] at he₁ he₂
    rcases he₁ with rfl | he₁' <;> rcases he₂ with rfl | he₂'
    · exact absurd rfl hne₁₂
    · simp only [Function.update_self, Function.update_of_ne (Ne.symm hne₁₂)] at hceq
      by_contra hnd
      have hmem : e₂ ∈ bad := mem_filter.mpr ⟨he₂', hnd⟩
      exact hcol.2 (mem_image.mpr ⟨e₂, hmem, hceq.symm⟩)
    · simp only [Function.update_self, Function.update_of_ne hne₁₂] at hceq
      by_contra hnd
      have hmem : e₁ ∈ bad := mem_filter.mpr ⟨he₁', fun h => hnd h.symm⟩
      exact hcol.2 (mem_image.mpr ⟨e₁, hmem, hceq⟩)
    · have h1 : e₁ ≠ e := fun h => heE' (h ▸ he₁')
      have h2 : e₂ ≠ e := fun h => heE' (h ▸ he₂')
      simp only [Function.update_of_ne h1, Function.update_of_ne h2] at hceq
      exact hc' e₁ he₁' e₂ he₂' hne₁₂ hceq

/-- Telescoping bound `∑_{j=0}^{J-1} 1 / (j + 1)^2 ≤ 2`. -/
theorem inv_sq_partial_sum_le_two (J : ℕ) :
    ∑ j ∈ range J, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
  have haux : ∀ n : ℕ, ∑ j ∈ range (n + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤
      2 - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ]
      have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      have hstep : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 ≤
          (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
        have hdiff : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((k + 2 : ℕ) : ℝ) =
            (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        rw [hdiff]
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
        nlinarith
      linarith
  cases J with
  | zero => simp
  | succ n =>
    have h1 := haux n
    have h2 : (0 : ℝ) ≤ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
    linarith

/-- Dyadic level-sum bound (`QUADRATIC.md` Section 4):
if every `e ∈ g` has `f e = 0` or `f e ∈ (2^{-j-1}, 2^{-j}]` for some `j < J`, and each level `j`
contains at most `M * a j + η * 2^j / (j + 1)^2` elements of `g`, then
`∑ e ∈ g, f e ≤ M * (∑ j ∈ range J, (2 : ℝ)^(-j:ℤ) * a j) + 2 * η`. -/
theorem level_sum_bound {α : Type*} [DecidableEq α] {g : Finset α}
    {f : α → ℝ}
    {J : ℕ} (hcov : ∀ e ∈ g, f e = 0 ∨ ∃ j ∈ range J,
      (2 : ℝ) ^ (-(j + 1 : ℤ)) < f e ∧ f e ≤ (2 : ℝ) ^ (-(j : ℤ)))
    {M η : ℝ} (hη : 0 ≤ η) {a : ℕ → ℝ}
    (hlevel : ∀ j ∈ range J,
      ((g.filter (fun e => (2 : ℝ) ^ (-(j + 1 : ℤ)) < f e ∧ f e ≤ (2 : ℝ) ^ (-(j : ℤ)))).card : ℝ)
        ≤ M * a j + η * (2 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) ^ 2) :
    ∑ e ∈ g, f e ≤ M * (∑ j ∈ range J, (2 : ℝ) ^ (-(j : ℤ)) * a j) + 2 * η := by
  let L : ℕ → Finset α := fun j =>
    g.filter (fun e => (2 : ℝ) ^ (-(j + 1 : ℤ)) < f e ∧ f e ≤ (2 : ℝ) ^ (-(j : ℤ)))
  have hpoint : ∀ e ∈ g, f e ≤ ∑ j ∈ range J, if e ∈ L j then (2 : ℝ) ^ (-(j : ℤ)) else 0 := by
    intro e he
    rcases hcov e he with h0 | ⟨j, hj, hlo, hhi⟩
    · rw [h0]
      exact sum_nonneg fun k _ => by split <;> [exact zpow_nonneg (by norm_num) _; exact le_rfl]
    · have hmem : e ∈ L j := mem_filter.mpr ⟨he, hlo, hhi⟩
      calc f e ≤ (2 : ℝ) ^ (-(j : ℤ)) := hhi
        _ = if e ∈ L j then (2 : ℝ) ^ (-(j : ℤ)) else 0 := by rw [ite_eq_left hmem]
        _ ≤ ∑ k ∈ range J, if e ∈ L k then (2 : ℝ) ^ (-(k : ℤ)) else 0 :=
            single_le_sum (f := fun k : ℕ => if e ∈ L k then (2 : ℝ) ^ (-(k : ℤ)) else 0)
              (fun k _ => by split <;> [exact zpow_nonneg (by norm_num) _; exact le_rfl]) hj
  have h1 : ∑ e ∈ g, f e ≤ ∑ j ∈ range J, ((L j).card : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) := by
    calc ∑ e ∈ g, f e
        ≤ ∑ e ∈ g, ∑ j ∈ range J, if e ∈ L j then (2 : ℝ) ^ (-(j : ℤ)) else 0 :=
          sum_le_sum hpoint
      _ = ∑ j ∈ range J, ∑ e ∈ g, if e ∈ L j then (2 : ℝ) ^ (-(j : ℤ)) else 0 := sum_comm
      _ = ∑ j ∈ range J, ((L j).card : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) := by
          refine sum_congr rfl fun j _ => ?_
          rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _),
              sum_const, nsmul_eq_mul]
  have h2 : ∑ j ∈ range J, ((L j).card : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) ≤
      ∑ j ∈ range J, (M * ((2 : ℝ) ^ (-(j : ℤ)) * a j) +
        η * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2)) := by
    refine sum_le_sum fun j hj => ?_
    have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ (-(j : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      simp
    have hmul := mul_le_mul_of_nonneg_right (hlevel j hj) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(j : ℤ)))
    calc ((L j).card : ℝ) * (2 : ℝ) ^ (-(j : ℤ))
        ≤ (M * a j + η * (2 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) ^ 2) * (2 : ℝ) ^ (-(j : ℤ)) := hmul
      _ = M * ((2 : ℝ) ^ (-(j : ℤ)) * a j) +
          η * ((2 : ℝ) ^ j * (2 : ℝ) ^ (-(j : ℤ))) / ((j + 1 : ℕ) : ℝ) ^ 2 := by ring
      _ = M * ((2 : ℝ) ^ (-(j : ℤ)) * a j) + η * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) := by
          rw [hpow]; ring
  calc ∑ e ∈ g, f e
      ≤ ∑ j ∈ range J, (M * ((2 : ℝ) ^ (-(j : ℤ)) * a j) +
          η * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2)) := h1.trans h2
    _ = M * (∑ j ∈ range J, (2 : ℝ) ^ (-(j : ℤ)) * a j) +
        η * (∑ j ∈ range J, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ M * (∑ j ∈ range J, (2 : ℝ) ^ (-(j : ℤ)) * a j) + η * 2 := by
          gcongr; exact inv_sq_partial_sum_le_two J
    _ = M * (∑ j ∈ range J, (2 : ℝ) ^ (-(j : ℤ)) * a j) + 2 * η := by ring

end YanPengLinearPerfection
