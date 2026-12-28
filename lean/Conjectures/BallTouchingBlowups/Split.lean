import Conjectures.BallTouchingBlowups.Cut

/-!
# The cut property of a graph, and small components

`CutProperty` is property (P) of the written proof for all induced subgraphs of one graph.
`exists_split` is Lemma 3: a few vertices can be deleted so that all components are small.
-/

namespace BallTouchingBlowups

open Real
open scoped Classical

universe u

/-- Property (P) of the written proof for all induced subgraphs `G[U]` of the graph `G`. The
interval of the vertex `v` is `[a v, b v]`. -/
def CutProperty {V : Type*} (G : SimpleGraph V) (p A A₀ σ : ℝ) : Prop :=
  ∀ (U : Finset V) (ν : V → ℝ), (∀ v, 0 ≤ ν v) → (∀ v ∈ U, ν v < (∑ u ∈ U, ν u) / A₀) →
    ∃ a b : V → ℝ, (∀ v ∈ U, 0 ≤ a v ∧ a v ≤ b v ∧ b v ≤ 1) ∧
      (∀ u ∈ U, ∀ v ∈ U, G.Adj u v → a u ≤ b v) ∧
      ∑ v ∈ U, (b v - a v) ^ p ≤ A ^ p ∧
      σ * ∑ v ∈ U, ν v ≤ ∑ v ∈ U with a v ≤ 0, ν v ∧
      σ * ∑ v ∈ U, ν v ≤ ∑ v ∈ U with 1 ≤ b v, ν v

lemma pf_zero : pf 0 = 20 := by simp [pf]

lemma pf_pos (k : ℕ) : 0 < pf k := by unfold pf; positivity

/-- Lemma 3 of the written proof. The set `Y` is deleted. The set `κ v` contains `v` and is the same for
adjacent remaining vertices, so it contains the whole component of `v`. -/
theorem exists_split {ε σ A A₀ : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hσ : 0 < σ) (hσ1 : σ < 1) (hA : 0 < A) (hA₀ : 0 < A₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type u) (G : SimpleGraph V), CutProperty G (1 / ε) A A₀ σ →
      ∀ (U : Finset V) (r : ℝ), 0 < r → ∃ (Y : Finset V) (κ : V → Finset V),
      Y ⊆ U ∧ (∀ v ∈ U \ Y, v ∈ κ v ∧ ((κ v).card : ℝ) ≤ r) ∧
      (∀ u ∈ U \ Y, ∀ v ∈ U \ Y, G.Adj u v → κ u = κ v) ∧ (Y.card : ℝ) ≤ C * U.card * r ^ (-ε) := by
  obtain ⟨K, hK1, hK⟩ := exists_potential hε hε1 hσ hσ1 le_rfl
  obtain ⟨g, hg⟩ := hK K le_rfl
  have hK0 : 0 < K := by linarith
  refine ⟨max (A₀ ^ ε) (80 * A * (2 * K) ^ ε), lt_max_of_lt_left (rpow_pos_of_pos hA₀ _), ?_⟩
  intro V G hG U r hr
  have hrε : 0 < r ^ (-ε) := rpow_pos_of_pos hr _
  rcases lt_or_ge r A₀ with hrA | hrA
  · refine ⟨U, fun _ => ∅, subset_rfl, by simp, by simp, ?_⟩
    have h1 : 1 ≤ A₀ ^ ε * r ^ (-ε) := by
      rw [rpow_neg hr.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact rpow_le_rpow hr.le hrA.le hε.le
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (A₀ ^ ε) (80 * A * (2 * K) ^ ε)) hrε.le
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg (α := ℝ) U.card)
    linarith
  -- the induction over the cut tree
  have main : ∀ (N : ℕ) (U : Finset V), U.card = N → ∃ (Y : Finset V) (κ : V → Finset V),
      Y ⊆ U ∧ (∀ v ∈ U \ Y, v ∈ κ v ∧ ((κ v).card : ℝ) ≤ r) ∧
      (∀ u ∈ U \ Y, ∀ v ∈ U \ Y, G.Adj u v → κ u = κ v) ∧
      (Y.card : ℝ) ≤ 80 * A * (g (K * U.card / r) ^ ε * (U.card : ℝ) ^ (1 - ε)) ∧
      ((U.card : ℝ) ≤ r → Y = ∅) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro U hU
    rcases le_or_gt (U.card : ℝ) r with hUr | hUr
    · refine ⟨∅, fun _ => U, by simp, fun v hv => ⟨by simpa using hv, hUr⟩, by simp, ?_, by simp⟩
      have := rpow_nonneg (hg.nonneg (K * U.card / r)) ε
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    have hU0 : 0 < (U.card : ℝ) := hr.trans hUr
    obtain ⟨a, b, hab, hadj, hpow, h0, h1⟩ := hG U (fun _ => 1) (fun _ => zero_le_one)
      (fun v _ => by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [lt_div_iff₀ hA₀]; linarith)
    obtain ⟨X, D, side, hXU, -, hside, hbal, hS, -, hX⟩ := exists_cut (t := 0) (γ := 1)
      (w := fun _ _ _ => 1) hε hε1 hA one_pos (fun _ => zero_le_one) (fun _ _ _ => zero_le_one)
      (fun v hv => (hab v hv).2.1) hadj hpow h0 h1
    have hX0 : X = ∅ := by
      have : (X.card : ℝ) ≤ 0 := by simpa using hX
      simpa using this
    subst hX0
    simp only [Finset.sdiff_empty] at hside hbal hS
    let P : Bool → Finset V := fun s => U.filter fun v => 1 ≤ D v ∧ side v = s
    let S : Finset V := U.filter fun v => D v = 2 * 0
    have hP : ∀ s, ((P s).card : ℝ) ≤ (1 - σ) * U.card := fun s => by simpa [P] using hbal s
    have hSc : (S.card : ℝ) ≤ 80 * A * (U.card : ℝ) ^ (1 - ε) := by
      have h := hS 0 le_rfl 0
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_rpow, pf_zero] at h
      exact h.trans (le_of_eq (by ring))
    have hdisj : (P true).card + (P false).card ≤ U.card := by
      rw [← Finset.card_union_of_disjoint]
      · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      · refine Finset.disjoint_left.2 fun v hv hv' => ?_
        have h2 := (Finset.mem_filter.1 hv).2.2
        have h3 := (Finset.mem_filter.1 hv').2.2
        rw [h2] at h3; exact absurd h3 (by simp)
    have hcard : ∀ s, (P s).card < N := by
      intro s
      have : ((P s).card : ℝ) < U.card := (hP s).trans_lt (by nlinarith)
      rw [← hU]; exact_mod_cast this
    choose Y κ hYU hκ hκadj hYc _hY0 using fun s => ih _ (hcard s) (P s) rfl
    have hcov : ∀ v ∈ U \ (S ∪ (Y true ∪ Y false)), v ∈ P (side v) \ Y (side v) := by
      intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hv ⊢
      obtain ⟨hv, h2, h3, h4⟩ := hv
      refine ⟨Finset.mem_filter.2 ⟨hv, ?_, rfl⟩, ?_⟩
      · by_contra h5
        exact h2 (Finset.mem_filter.2 ⟨hv, by omega⟩)
      · cases side v <;> assumption
    refine ⟨S ∪ (Y true ∪ Y false), fun v => κ (side v) v, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.union_subset
        ((hYU _).trans (Finset.filter_subset _ _)) ((hYU _).trans (Finset.filter_subset _ _)))
    · exact fun v hv => hκ _ v (hcov v hv)
    · intro u hu v hv huv
      have hu' := hcov u hu
      have hv' := hcov v hv
      have hu2 := Finset.mem_filter.1 (Finset.mem_sdiff.1 hu').1
      have hv2 := Finset.mem_filter.1 (Finset.mem_sdiff.1 hv').1
      have h2 := hside u hu2.1 v hv2.1 huv hu2.2.1 hv2.2.1
      rw [← h2] at hv'
      change κ (side u) u = κ (side v) v
      rw [← h2]
      exact hκadj _ u hu' v hv' huv
    · have hx : K < K * U.card / r := by
        rw [lt_div_iff₀ hr]; exact mul_lt_mul_of_pos_left hUr hK0
      have hy : ∀ s, K * (P s).card / r ≤ (1 - σ / 2) * (K * U.card / r) := by
        intro s
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hr]
        have h2 := mul_le_mul_of_nonneg_left (hP s) hK0.le
        have h3 : 0 ≤ K * (σ / 2 * U.card) := by positivity
        nlinarith
      have hsum : K * (P true).card / r + K * (P false).card / r ≤
          K * U.card / r + 0 * (K * U.card / r) ^ (1 - ε) := by
        rw [zero_mul, add_zero, ← add_div, div_le_div_iff_of_pos_right hr, ← mul_add]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdisj) hK0.le
      have h2 := hg.holder hε hε1 (μ := U.card) hx (hy true) (hy false) hsum
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hdisj)
      have h3 : ((S ∪ (Y true ∪ Y false)).card : ℝ) ≤
          S.card + ((Y true).card + (Y false).card) := by
        exact_mod_cast (Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 80 * A)
      have h5 := hYc true
      have h6 := hYc false
      linarith
    · intro h; exact absurd h (not_le.2 hUr)
  obtain ⟨Y, κ, h1, h2, h3, h4, h5⟩ := main _ U rfl
  refine ⟨Y, κ, h1, h2, h3, ?_⟩
  have hCpos : 0 < max (A₀ ^ ε) (80 * A * (2 * K) ^ ε) :=
    lt_max_of_lt_left (rpow_pos_of_pos hA₀ _)
  rcases le_or_gt (U.card : ℝ) r with hUr | hUr
  · rw [h5 hUr]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  have hU0 : 0 < (U.card : ℝ) := hr.trans hUr
  have hx : K < K * U.card / r := by
    rw [lt_div_iff₀ hr]; exact mul_lt_mul_of_pos_left hUr hK0
  have h6 : g (K * U.card / r) ^ ε * (U.card : ℝ) ^ (1 - ε) ≤ (2 * K) ^ ε * U.card * r ^ (-ε) := by
    have h7 := rpow_le_rpow (hg.nonneg _) (hg.le_two_mul _ hx) hε.le
    have e : (2 * (K * U.card / r)) ^ ε = (2 * K) ^ ε * (U.card : ℝ) ^ ε * r ^ (-ε) := by
      rw [show 2 * (K * U.card / r) = 2 * K * U.card / r by ring, div_rpow (by positivity) hr.le,
        mul_rpow (by positivity) hU0.le, rpow_neg hr.le, div_eq_mul_inv]
    rw [e] at h7
    refine (mul_le_mul_of_nonneg_right h7 (by positivity)).trans (le_of_eq ?_)
    have e2 : (U.card : ℝ) ^ ε * (U.card : ℝ) ^ (1 - ε) = U.card := by
      rw [← rpow_add hU0]; simp
    calc _ = (2 * K) ^ ε * ((U.card : ℝ) ^ ε * (U.card : ℝ) ^ (1 - ε)) * r ^ (-ε) := by ring
      _ = _ := by rw [e2]
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 80 * A)
  have h8 := mul_le_mul_of_nonneg_right (le_max_right (A₀ ^ ε) (80 * A * (2 * K) ^ ε))
    (by positivity : 0 ≤ (U.card : ℝ) * r ^ (-ε))
  linarith

end BallTouchingBlowups
