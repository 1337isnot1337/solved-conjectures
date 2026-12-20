import Conjectures.Erdos789SimultaneousCongruences.Upper
import Conjectures.Erdos789SimultaneousCongruences.Lower
import Conjectures.Erdos789SimultaneousCongruences.Thresholds

/-!
# Erdős 789: how far simultaneous congruences take the extraction problem

Formalization of `results/erdos-789-simultaneous-congruences/PROOF.md`, Sections 1–4.

* `HasCertificate.isAdmissible` (Section 1): a selection with a modular certificate is
  admissible (equal subset sums force equal sizes), for arbitrary composite moduli.
* `sum_assigned_le`, `threshold_inequality`, `card_comparable_le` (Section 2): simultaneous
  valuation thresholds, inequality (1), and the comparable-values criterion `m ≤ e² C k²`.
* `upper_bound` (Section 3): lists of nonzero integers of absolute value at most `k^(2k)` with
  `ρ < k` have length `≤ 1296 k² log k / log log k` for all large `k`.
* `lower_bound` (Section 4): for all large `k` there are lists of distinct positive integers
  `≤ k^(2k)` with `ρ < k` and length `≥ k² log k / (40000 log log k)`.
* `maxFailLen_order`: the greatest such length has order `k² log k / log log k`.
-/

namespace Erdos789SimultaneousCongruences

open Finset Real Filter

theorem log_hundred_ge_four : (4 : ℝ) ≤ Real.log 100 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  have h2 := Real.exp_one_lt_d9
  have h3 : Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le h2.le 4
  linarith [show (2.7182818286 : ℝ) ^ 4 ≤ 100 by norm_num]

/-- The construction for a single admissible `k`. -/
theorem lower_for_k (k : ℕ) (hk20 : 20 ≤ k) (hL100 : 100 ≤ Real.log k)
    (hLL : 40 * Real.log (Real.log k) ≤ Real.log k) (hk8 : 8 * Real.log k ≤ k) :
    ∃ (N : ℕ) (b : Fin N → ℤ), Function.Injective b ∧ (∀ i, 0 < b i) ∧
      (∀ i, b i ≤ (k : ℤ) ^ (2 * k)) ∧ rho b < k ∧
      (k : ℝ) ^ 2 * Real.log k / Real.log (Real.log k) / 40000 ≤ N := by
  set L := Real.log k with hLdef
  set LL := Real.log L with hLLdef
  have hk2 : 2 ≤ k := by omega
  have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hk20
  have hLL4 : 4 ≤ LL := log_hundred_ge_four.trans (Real.log_le_log (by norm_num) hL100)
  have hLpos : 0 < L := by linarith
  set A := L / (20 * LL) with hAdef
  have hA2 : 2 ≤ A := by rw [hAdef, le_div_iff₀ (by positivity)]; linarith
  have hA80 : A ≤ L / 80 := by
    rw [hAdef]; exact div_le_div_of_nonneg_left hLpos.le (by norm_num) (by linarith)
  set F := ⌊A⌋₊ with hFdef
  have hF1 : 1 ≤ F := Nat.le_floor (by norm_num; linarith)
  have hFA : (F : ℝ) ≤ A := Nat.floor_le (by linarith)
  have hFlow : A - 1 ≤ F := (Nat.sub_one_lt_floor A).le
  have hF8 : 8 * F ≤ k := by
    have : (8 * F : ℝ) ≤ k := by nlinarith
    exact_mod_cast this
  set S := layered k F with hS
  refine ⟨S.card, fun i => ((S.equivFin.symm i : ℕ) : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    simp only [Nat.cast_inj] at h
    exact S.equivFin.symm.injective (Subtype.ext h)
  · intro i
    show (0 : ℤ) < ((S.equivFin.symm i : ℕ) : ℤ)
    obtain ⟨t, _, u, hu, hx⟩ := mem_layered.1 (S.equivFin.symm i).2
    rw [← hx]
    have := mult_pos k F t
    have := (mem_units.1 hu).1
    positivity
  · intro i
    show ((S.equivFin.symm i : ℕ) : ℤ) ≤ (k : ℤ) ^ (2 * k)
    have hx := (S.equivFin.symm i).2
    set x : ℕ := (S.equivFin.symm i : ℕ)
    have hx0 : 0 < x := by
      obtain ⟨t, _, u, hu, hx'⟩ := mem_layered.1 hx
      rw [← hx']; have := mult_pos k F t; have := (mem_units.1 hu).1; positivity
    have hlog := log_layered_le k F x hk2 hF1 hx
    -- bound the right side by `2 k log k`
    have hl4 : Real.log 4 < 1.3863 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    have hl40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hkpos : (0 : ℝ) < k := by linarith
    have hFpos : (0 : ℝ) < F := by exact_mod_cast hF1
    have h2F : Real.log (2 * F) ≤ LL := by
      apply Real.log_le_log (by positivity)
      have : A ≤ L / 80 := hA80
      linarith
    have hF1LL : (F : ℝ) * (1 + Real.log (2 * F)) ≤ L / 16 := by
      have h1 : 0 ≤ 1 + Real.log (2 * F) := by
        have : 0 ≤ Real.log (2 * (F : ℝ)) := Real.log_nonneg (by
          have : (1 : ℝ) ≤ F := by exact_mod_cast hF1
          linarith)
        linarith
      have h2 : (F : ℝ) * (1 + Real.log (2 * F)) ≤ A * (1 + LL) :=
        mul_le_mul hFA (by linarith) h1 (by linarith)
      have h3 : A * (1 + LL) = A + L / 20 := by
        rw [hAdef]; field_simp
      linarith
    have hT1 : 4 * F * ((Real.log 4 + 4) * k) ≤ 4 * (L / 80) * (5.3863 * k) := by
      have : (F : ℝ) ≤ L / 80 := hFA.trans hA80
      have h5 : (Real.log 4 + 4) * k ≤ 5.3863 * k := by nlinarith
      have h6 : 0 ≤ (Real.log 4 + 4) * k := by positivity
      nlinarith
    have hT2 : 2 * k * F * (Real.log 4 * (1 + Real.log (2 * F))) ≤ 2 * k * (1.3863 * (L / 16)) := by
      have e : 2 * k * F * (Real.log 4 * (1 + Real.log (2 * F))) =
          2 * k * (Real.log 4 * (F * (1 + Real.log (2 * F)))) := by ring
      rw [e]
      have h7 : Real.log 4 * (F * (1 + Real.log (2 * F))) ≤ 1.3863 * (L / 16) := by
        have h8 : 0 ≤ (F : ℝ) * (1 + Real.log (2 * F)) := by
          have : 0 ≤ Real.log (2 * (F : ℝ)) := Real.log_nonneg (by
            have : (1 : ℝ) ≤ F := by exact_mod_cast hF1
            linarith)
          positivity
        calc Real.log 4 * (F * (1 + Real.log (2 * F))) ≤ 1.3863 * (F * (1 + Real.log (2 * F))) :=
              mul_le_mul_of_nonneg_right hl4.le h8
          _ ≤ 1.3863 * (L / 16) := by linarith
      nlinarith
    have hT3 : 2 * L ≤ k * L / 10 := by nlinarith
    have hfin : Real.log x ≤ Real.log ((k : ℝ) ^ (2 * k)) := by
      rw [Real.log_pow]; push_cast
      nlinarith
    have hxle : (x : ℝ) ≤ (k : ℝ) ^ (2 * k) :=
      (Real.log_le_log_iff (by exact_mod_cast hx0) (by positivity)).1 hfin
    exact_mod_cast hxle
  · -- ρ < k
    have hmem : ∀ i : Fin S.card, ∃ t, t < F ∧ ∃ u, u ∈ units k ∧
        mult k F t * u = (S.equivFin.symm i : ℕ) := fun i => mem_layered.1 (S.equivFin.symm i).2
    choose tl htl ul hul heq using hmem
    have hL : LayeredList k F (fun i => ((S.equivFin.symm i : ℕ) : ℤ)) tl ul :=
      { inj := by
          intro i j h
          simp only [Nat.cast_inj] at h
          exact S.equivFin.symm.injective (Subtype.ext h)
        tl_lt := htl
        ul_mem := hul
        eq := fun i => by rw [heq i] }
    exact (rho_lt_iff _ k).2 (layered_certFails hk2 hF8 hL)
  · -- the length
    rw [hS, card_layered k F hk2]
    push_cast
    have hU := card_units_ge_sq k hk20 hL100
    have hFhalf : A / 2 ≤ F := by linarith
    have hU0 : (0 : ℝ) ≤ (k : ℝ) ^ 2 / 1000 := by positivity
    have : A / 2 * ((k : ℝ) ^ 2 / 1000) ≤ F * (units k).card :=
      mul_le_mul hFhalf hU hU0 (by positivity)
    have e : (k : ℝ) ^ 2 * L / LL / 40000 = A / 2 * ((k : ℝ) ^ 2 / 1000) := by
      rw [hAdef]; field_simp; ring
    rw [e]; exact this

/-- **Lower bound (Section 4).** For all large `k` there is a list of distinct positive integers
at most `k^(2k)` with `ρ < k` and length at least `k² log k / (40000 log log k)`. -/
theorem lower_bound : ∃ c : ℝ, 0 < c ∧ ∃ k0 : ℕ, ∀ k ≥ k0, ∃ (N : ℕ) (b : Fin N → ℤ),
    Function.Injective b ∧ (∀ i, 0 < b i) ∧ (∀ i, b i ≤ (k : ℤ) ^ (2 * k)) ∧ rho b < k ∧
    c * (k : ℝ) ^ 2 * Real.log k / Real.log (Real.log k) ≤ N := by
  refine ⟨1 / 40000, by norm_num, ?_⟩
  have hcast : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLt : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hlogle : ∀ c : ℝ, 0 < c → ∀ᶠ t : ℝ in atTop, Real.log t ≤ c * t := by
    intro c hc
    have hb := Real.isLittleO_log_id_atTop.bound hc
    filter_upwards [hb, eventually_ge_atTop 1] with t ht ht1
    rw [Real.norm_of_nonneg (Real.log_nonneg ht1), id, Real.norm_of_nonneg (by linarith)] at ht
    exact ht
  have e1 : ∀ᶠ k : ℕ in atTop, 20 ≤ k := eventually_ge_atTop 20
  have e2 : ∀ᶠ k : ℕ in atTop, 100 ≤ Real.log (k : ℝ) := hLt.eventually_ge_atTop 100
  have e3 : ∀ᶠ k : ℕ in atTop, 40 * Real.log (Real.log (k : ℝ)) ≤ Real.log k := by
    filter_upwards [hLt.eventually (hlogle (1 / 40) (by norm_num))] with k hk
    linarith
  have e4 : ∀ᶠ k : ℕ in atTop, 8 * Real.log (k : ℝ) ≤ k := by
    filter_upwards [hcast.eventually (hlogle (1 / 8) (by norm_num))] with k hk
    linarith
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.1 (e1.and (e2.and (e3.and e4)))
  refine ⟨k0, fun k hk => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hk0 k hk
  obtain ⟨N, b, hinj, hpos, hle, hrho, hN⟩ := lower_for_k k h1 h2 h3 h4
  refine ⟨N, b, hinj, hpos, hle, hrho, ?_⟩
  have e : 1 / 40000 * (k : ℝ) ^ 2 * Real.log k / Real.log (Real.log k) =
      (k : ℝ) ^ 2 * Real.log k / Real.log (Real.log k) / 40000 := by ring
  rw [e]; exact hN

/-- Lengths `N` of lists of nonzero integers of absolute value at most `k^(2k)` on which the
method fails to certify `k` positions (`ρ < k`). -/
def FailLengths (k : ℕ) : Set ℕ :=
  {N | ∃ b : Fin N → ℤ, (∀ i, b i ≠ 0) ∧ (∀ i, |b i| ≤ (k : ℤ) ^ (2 * k)) ∧ rho b < k}

/-- The greatest length at which the method can fail to certify `k` positions. -/
noncomputable def maxFailLen (k : ℕ) : ℕ := sSup (FailLengths k)

/-- **Main theorem.** The greatest length at which the simultaneous-congruence method can fail
to certify `k` positions, for lists of nonzero integers of absolute value at most `k^(2k)`, has
order `k² log k / log log k`: for all large `k`,
`c · k² log k / log log k ≤ maxFailLen k ≤ C · k² log k / log log k`. -/
theorem maxFailLen_order : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k0 : ℕ, ∀ k ≥ k0,
    BddAbove (FailLengths k) ∧
    c * (k : ℝ) ^ 2 * Real.log k / Real.log (Real.log k) ≤ maxFailLen k ∧
    (maxFailLen k : ℝ) ≤ C * (k : ℝ) ^ 2 * Real.log k / Real.log (Real.log k) := by
  obtain ⟨C, hC, k1, hup⟩ := upper_bound
  obtain ⟨c, hc, k2, hlow⟩ := lower_bound
  refine ⟨c, C, hc, hC, max k1 k2, fun k hk => ?_⟩
  have hk1 : k ≥ k1 := le_of_max_le_left hk
  have hk2 : k ≥ k2 := le_of_max_le_right hk
  have hbound : ∀ N ∈ FailLengths k,
      (N : ℝ) ≤ C * (k : ℝ) ^ 2 * Real.log k / Real.log (Real.log k) := by
    rintro N ⟨b, hb0, hbX, hrho⟩
    exact hup k hk1 N b hb0 hbX hrho
  have hbdd : BddAbove (FailLengths k) :=
    ⟨⌊C * (k : ℝ) ^ 2 * Real.log k / Real.log (Real.log k)⌋₊, fun N hN =>
      Nat.le_floor (hbound N hN)⟩
  obtain ⟨N, b, hinj, hpos, hle, hrho, hN⟩ := hlow k hk2
  have hmem : N ∈ FailLengths k := by
    refine ⟨b, fun i => (hpos i).ne', fun i => ?_, hrho⟩
    rw [abs_of_pos (hpos i)]; exact hle i
  have hne : (FailLengths k).Nonempty := ⟨N, hmem⟩
  refine ⟨hbdd, ?_, ?_⟩
  · exact hN.trans (by exact_mod_cast le_csSup hbdd hmem)
  · exact hbound _ (Nat.sSup_mem hne hbdd)

end Erdos789SimultaneousCongruences

