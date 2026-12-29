import Conjectures.PolynomialRemovalThresholdsDense.LowerBound
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Odd cycles, complete graphs and an example with eight vertices

The circular chromatic numbers `χ_c(C_{2k+1}) = 2 + 1/k`, `χ_c(K_n) = n` and `χ_c(H₈) = 8/3`, and the
lower bounds for `δ_poly` that Theorem 1 gives for these graphs (Remarks 1 and 2).
-/

namespace PolynomialRemovalThresholdsDense

open SimpleGraph Finset

/-! ## Odd cycles -/

theorem val_eq_of_cast {p : ℕ} [NeZero p] (d : ZMod p) : ((d.val : ℕ) : ZMod p) = d :=
  ZMod.natCast_zmod_val d

/-- `C_{2k+1} → K_{(2k+1)/k}`, by `x ↦ k x`. -/
theorem cycle_hom_clique {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (cycleGraph (2 * k + 1) →g circularClique (2 * k + 1) k) := by
  have h2 : (2 * k + 1 : ZMod (2 * k + 1)) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 * k + 1)
  let f : ZMod (2 * k + 1) → ZMod (2 * k + 1) := fun x => k * x
  have key : ∀ x y : ZMod (2 * k + 1), (y - x).val = 1 →
      (circularClique (2 * k + 1) k).Adj (f x) (f y) := by
    intro x y h
    have h1 : y - x = 1 := by rw [← val_eq_of_cast (y - x), h, Nat.cast_one]
    have h3 : (f y - f x) = ((k : ℕ) : ZMod (2 * k + 1)) := by
      simp only [f]; rw [← mul_sub, h1, mul_one]
    rw [circularClique_adj (by omega), h3, ZMod.val_cast_of_lt (by omega)]
    omega
  refine ⟨⟨f, fun {x y} h => ?_⟩⟩
  rcases cycleGraph_adj'.1 h with h | h
  · exact (key y x h).symm
  · exact key x y h

/-- `K_{(2k+1)/k} → C_{2k+1}`, by `x ↦ 2 x`. -/
theorem clique_hom_cycle {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (circularClique (2 * k + 1) k →g cycleGraph (2 * k + 1)) := by
  have h2 : (2 * k + 1 : ZMod (2 * k + 1)) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 * k + 1)
  have hv : (1 : ZMod (2 * k + 1)).val = 1 := by
    have := ZMod.val_cast_of_lt (n := 2 * k + 1) (a := 1) (by omega)
    rwa [Nat.cast_one] at this
  let f : ZMod (2 * k + 1) → ZMod (2 * k + 1) := fun x => 2 * x
  refine ⟨⟨f, fun {x y} h => ?_⟩⟩
  rw [circularClique_adj (by omega)] at h
  have h3 : (y - x).val = k ∨ (y - x).val = k + 1 := by omega
  refine cycleGraph_adj'.2 ?_
  rcases h3 with h3 | h3
  · left
    have h1 : f x - f y = 1 := by
      have := val_eq_of_cast (y - x)
      rw [h3] at this
      simp only [f]
      linear_combination 2 * this - h2
    exact (congrArg ZMod.val h1).trans hv
  · right
    have h1 : f y - f x = 1 := by
      have := val_eq_of_cast (y - x)
      rw [h3] at this
      push_cast at this
      simp only [f]
      linear_combination h2 - 2 * this
    exact (congrArg ZMod.val h1).trans hv

/-- An odd cycle `C_{2k+1}` is not `r`-circular colourable for `r < 2 + 1/k`. -/
theorem cycle_colourable_ge {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    (h : CircularColourable (cycleGraph (2 * k + 1)) r) : ((2 * k + 1 : ℕ) : ℝ) / k ≤ r := by
  obtain ⟨θ, hθ⟩ := h
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  by_contra hlt
  push Not at hlt
  have h1 : (k : ℝ) / (2 * k + 1) < 1 / r := by
    rw [lt_div_iff₀ hk0] at hlt
    push_cast at hlt
    rw [div_lt_div_iff₀ (by positivity) hr]
    linarith
  let t : ZMod (2 * k + 1) → UnitAddCircle := θ
  let s : ZMod (2 * k + 1) → ℝ := fun x => rep (t (x + 1) - t x)
  have hv : (1 : ZMod (2 * k + 1)).val = 1 := by
    have := ZMod.val_cast_of_lt (n := 2 * k + 1) (a := 1) (by omega)
    rwa [Nat.cast_one] at this
  have hs : ∀ x, (k : ℝ) / (2 * k + 1) < s x ∧ s x < (k + 1) / (2 * k + 1) := by
    intro x
    have h2 : (cycleGraph (2 * k + 1)).Adj x (x + 1 : ZMod (2 * k + 1)) := by
      refine cycleGraph_adj'.2 (.inr ?_)
      exact (congrArg ZMod.val (add_sub_cancel_left x (1 : ZMod (2 * k + 1)))).trans hv
    have h3 := hθ _ _ h2
    have h4 := norm_le_rep (t (x + 1) - t x)
    have h5 : ((k : ℝ) + 1) / (2 * k + 1) = 1 - k / (2 * k + 1) := by field_simp; ring
    change 1 / r ≤ ‖t (x + 1) - t x‖ at h3
    exact ⟨by linarith [h4.1], by rw [h5]; linarith [h4.2]⟩
  have hsum : ((∑ x, s x : ℝ) : UnitAddCircle) = 0 := by
    have h2 : ((∑ x, s x : ℝ) : UnitAddCircle) = ∑ x, (t (x + 1) - t x) := by
      refine (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) s univ).trans ?_
      exact sum_congr rfl fun x _ => coe_rep _
    rw [h2, sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun x => rfl
  obtain ⟨n, hn⟩ := coe_eq_zero_iff_int.1 hsum
  have hc : ((univ : Finset (ZMod (2 * k + 1))).card : ℝ) = 2 * k + 1 := by
    rw [card_univ, ZMod.card]; push_cast; ring
  have hne : (univ : Finset (ZMod (2 * k + 1))).Nonempty := univ_nonempty
  have h6 : (k : ℝ) < ∑ x, s x := by
    have := sum_lt_sum_of_nonempty hne fun x _ => (hs x).1
    rw [sum_const, nsmul_eq_mul, hc, mul_div_cancel₀ _ (by positivity)] at this
    exact this
  have h7 : ∑ x, s x < (k : ℝ) + 1 := by
    have := sum_lt_sum_of_nonempty hne fun x _ => (hs x).2
    rw [sum_const, nsmul_eq_mul, hc, mul_div_cancel₀ _ (by positivity)] at this
    exact this
  rw [hn] at h6 h7
  have h8 : (k : ℤ) < n := by exact_mod_cast h6
  have h9 : n < (k : ℤ) + 1 := by exact_mod_cast h7
  omega

/-- `χ_c(C_{2k+1}) = (2k+1)/k`. -/
theorem circularChromaticNumber_cycleGraph {k : ℕ} (hk : 1 ≤ k) :
    circularChromaticNumber (cycleGraph (2 * k + 1)) = (2 * k + 1) / k := by
  have h1 := (hom_circularClique_iff (p := 2 * k + 1) (by omega) (by omega)).1 (cycle_hom_clique hk)
  have h3 := two_le_circularChromaticNumber (cycleGraph (2 * k + 1))
  have h2 := cycle_colourable_ge hk (by linarith) (circularColourable_circularChromaticNumber _)
  push_cast at h1 h2
  exact le_antisymm h1 h2

/-- A graph has a homomorphism to `C_{2k+1}` if and only if `χ_c(H) ≤ (2k+1)/k`. -/
theorem hom_cycleGraph_iff {W : Type*} [Finite W] {H : SimpleGraph W} {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (H →g cycleGraph (2 * k + 1)) ↔ circularChromaticNumber H ≤ (2 * k + 1) / k := by
  have h := hom_circularClique_iff (H := H) (p := 2 * k + 1) (q := k) (by omega) (by omega)
  push_cast at h
  rw [← h]
  obtain ⟨f⟩ := cycle_hom_clique hk
  obtain ⟨g⟩ := clique_hom_cycle hk
  exact ⟨fun ⟨e⟩ => ⟨f.comp e⟩, fun ⟨e⟩ => ⟨g.comp e⟩⟩

theorem not_isBipartite_of_lt {W : Type*} [Finite W] {H : SimpleGraph W}
    (h : 2 < circularChromaticNumber H) : ¬ H.IsBipartite :=
  two_lt_circularChromaticNumber_iff.1 h

/-- Remark 1 for odd cycles: `δ_poly(C_{2k+1}) ≥ 1/(2k+1)`. -/
theorem polyRemovalThreshold_cycleGraph_ge {k : ℕ} (hk : 1 ≤ k) :
    1 / (2 * k + 1) ≤ polyRemovalThreshold (cycleGraph (2 * k + 1)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := circularChromaticNumber_cycleGraph hk
  have h2 : (2 : ℝ) < (2 * k + 1) / k := by rw [lt_div_iff₀ hk0]; linarith
  refine le_trans (le_of_eq ?_) (theorem_1 _ (not_isBipartite_of_lt (h1 ▸ h2)))
  rw [h1]
  field_simp
  ring

/-! ## Complete graphs -/

/-- `χ_c(K_n) = n` for `n ≥ 2`. -/
theorem circularChromaticNumber_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    circularChromaticNumber (completeGraph (Fin n)) = n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : circularChromaticNumber (completeGraph (Fin n)) ≤ n := by
    rw [circularChromaticNumber_le_iff hn', circularColourable_natCast (by omega)]
    simpa using (completeGraph (Fin n)).colorable_of_fintype
  refine le_antisymm hle (le_of_not_gt fun hlt => ?_)
  have hge : ((n - 1 : ℕ) : ℝ) < circularChromaticNumber (completeGraph (Fin n)) := by
    by_contra hge
    push Not at hge
    have h2 := two_le_circularChromaticNumber (completeGraph (Fin n))
    have h1 := (circularColourable_circularChromaticNumber (completeGraph (Fin n))).mono
      (by linarith) hge
    rw [circularColourable_natCast (by exact_mod_cast (by linarith : (1 : ℝ) ≤ (n - 1 : ℕ)))] at h1
    have h3 := chromaticNumber_le_iff_colorable.2 h1
    rw [completeGraph_eq_top, chromaticNumber_top, Fintype.card_fin] at h3
    have : n ≤ n - 1 := by exact_mod_cast h3
    omega
  have h2 : 2 < circularChromaticNumber (completeGraph (Fin n)) := by
    refine lt_of_le_of_ne (two_le_circularChromaticNumber _) fun h => ?_
    rw [← h] at hlt hge
    have h3 : 2 < n := by exact_mod_cast hlt
    have h4 : n - 1 < 2 := by exact_mod_cast hge
    omega
  obtain ⟨ℓ, k, hk, hl, he⟩ := circularChromaticNumber_eq_div h2
  rw [Fintype.card_fin] at hl
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [he] at hlt hge h2
  rw [div_lt_iff₀ hk0] at hlt
  rw [lt_div_iff₀ hk0] at hge
  have h3 : ℓ < n * k := by exact_mod_cast hlt
  have h4 : (n - 1) * k < ℓ := by exact_mod_cast hge
  have h5 : k ≠ 1 := by rintro rfl; omega
  have h6 : (n - 1) * 2 ≤ (n - 1) * k := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Remark 1 for complete graphs: `δ_poly(K_n) ≥ 1 - 2/n`. For `n = 3` this is `1/3` and for `n = 4`
it is `1/2`. -/
theorem polyRemovalThreshold_completeGraph_ge {n : ℕ} (hn : 3 ≤ n) :
    1 - 2 / (n : ℝ) ≤ polyRemovalThreshold (completeGraph (Fin n)) := by
  have h1 := circularChromaticNumber_completeGraph (n := n) (by omega)
  have h2 : (2 : ℝ) < n := by exact_mod_cast hn
  have := theorem_1 (completeGraph (Fin n)) (not_isBipartite_of_lt (h1 ▸ h2))
  rwa [h1] at this

/-! ## The graph `H₈` -/

/-- The 8-cycle `0, 1, …, 7` with the two chords `04` and `26`. -/
def graphH8 : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun x y => y = x + 1 ∨ (x = 0 ∧ y = 4) ∨ (x = 2 ∧ y = 6)

instance : DecidableRel graphH8.Adj := by unfold graphH8; infer_instance

/-- `H₈` has no homomorphism to `C₅`. -/
theorem graphH8_not_hom : ¬ Nonempty (graphH8 →g cycleGraph 5) := by
  rintro ⟨f⟩
  -- each end of `04` has a common neighbour with each end of `26`
  have key : ∀ a b c d : Fin 5, (cycleGraph 5).Adj a b → (cycleGraph 5).Adj c d →
      (∃ x, (cycleGraph 5).Adj a x ∧ (cycleGraph 5).Adj x c) →
      (∃ x, (cycleGraph 5).Adj a x ∧ (cycleGraph 5).Adj x d) →
      (∃ x, (cycleGraph 5).Adj b x ∧ (cycleGraph 5).Adj x c) →
      ¬ ∃ x, (cycleGraph 5).Adj b x ∧ (cycleGraph 5).Adj x d := by decide
  have h : ∀ x y, graphH8.Adj x y → (cycleGraph 5).Adj (f x) (f y) := fun x y h => f.map_adj h
  exact key (f 0) (f 4) (f 2) (f 6) (h _ _ (by decide)) (h _ _ (by decide))
    ⟨f 1, h _ _ (by decide), h _ _ (by decide)⟩ ⟨f 7, h _ _ (by decide), h _ _ (by decide)⟩
    ⟨f 3, h _ _ (by decide), h _ _ (by decide)⟩ ⟨f 5, h _ _ (by decide), h _ _ (by decide)⟩

/-- The map `i ↦ 3 i` is a homomorphism `H₈ → K_{8/3}`. -/
theorem graphH8_hom : Nonempty (graphH8 →g circularClique 8 3) := by
  have h : ∀ x y : Fin 8, graphH8.Adj x y → 3 ≤ (3 * y - 3 * x).val ∧
      (3 * y - 3 * x).val ≤ 8 - 3 := by decide
  exact ⟨⟨fun i : ZMod 8 => 3 * i, fun {x y} hxy =>
    (circularClique_adj (by norm_num)).2 (h x y hxy)⟩⟩

/-- `χ_c(H₈) = 8/3`. -/
theorem circularChromaticNumber_graphH8 : circularChromaticNumber graphH8 = 8 / 3 := by
  have h1 : circularChromaticNumber graphH8 ≤ 8 / 3 := by
    have := (hom_circularClique_iff (p := 8) (q := 3) (by norm_num) (by norm_num)).1 graphH8_hom
    exact_mod_cast this
  have h2 : 5 / 2 < circularChromaticNumber graphH8 := by
    refine lt_of_not_ge fun h => graphH8_not_hom ((hom_cycleGraph_iff (k := 2) (by norm_num)).2 ?_)
    refine h.trans (le_of_eq ?_)
    norm_num
  obtain ⟨ℓ, k, hk, hl, he⟩ := circularChromaticNumber_eq_div (H := graphH8) (by linarith)
  rw [Fintype.card_fin] at hl
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [he] at h1 h2 ⊢
  rw [div_le_div_iff₀ hk0 (by norm_num)] at h1
  rw [div_lt_div_iff₀ (by norm_num) hk0] at h2
  have h3 : ℓ * 3 ≤ 8 * k := by exact_mod_cast h1
  have h4 : 5 * k < ℓ * 2 := by exact_mod_cast h2
  obtain rfl : k = 3 := by omega
  obtain rfl : ℓ = 8 := by omega
  norm_num

/-- Remark 2: `δ_poly(H₈) ≥ 1/4`. -/
theorem polyRemovalThreshold_graphH8_ge : 1 / 4 ≤ polyRemovalThreshold graphH8 := by
  have h1 := circularChromaticNumber_graphH8
  have := theorem_1 graphH8 (not_isBipartite_of_lt (by rw [h1]; norm_num))
  rw [h1] at this
  norm_num at this ⊢
  exact this

end PolynomialRemovalThresholdsDense
