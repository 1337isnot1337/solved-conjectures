import Conjectures.StrongColorability.Batch
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Iterating the batches

Batches of new colors are used until only a small proportion of every part is uncolored. The number of
uncolored vertices in every part and every neighborhood stays close to proportional.
-/

namespace StrongColorability

open Finset PropertyB
open scoped Classical
noncomputable section

lemma poly_exp {c : ℝ} (hc : 0 < c) (P : ℕ) : ∃ k₀ : ℕ, ∀ k ≥ k₀,
    4 * (((k * k + 1) ^ P * (k + 1) : ℕ) + 1) * Real.exp (-(c * k)) ≤ 1 := by
  have r0 := Real.exp_pos (-c)
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one (2 * P + 2) (r := Real.exp (-c)) (by
    rw [abs_of_pos r0]; exact (Real.exp_lt_exp.2 (neg_neg_of_pos hc)).trans_eq Real.exp_zero)
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1
    (h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < Real.exp (-c) / 4)))
  refine ⟨k₀ + 1, fun k hk => ?_⟩
  have h1 := (hk₀ (k + 1) (by omega)).le
  have e : Real.exp (-(c * k)) = Real.exp (-c) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e]
  have h2 : ((((k * k + 1) ^ P * (k + 1) : ℕ) : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (2 * P + 2) := by
    have a1 : (k * k + 1) ^ P ≤ (k + 1) ^ (2 * P) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by nlinarith) P
    have a2 : 1 ≤ (k + 1) ^ (2 * P) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have a3 : (k * k + 1) ^ P * (k + 1) + 1 ≤ (k + 1) ^ (2 * P + 2) := by
      calc (k * k + 1) ^ P * (k + 1) + 1 ≤ (k + 1) ^ (2 * P) * (k + 1) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ a1) 1
        _ ≤ (k + 1) ^ (2 * P + 2) := by
          rw [pow_add]
          have : 1 ≤ k := by omega
          nlinarith [Nat.mul_le_mul a2 (Nat.mul_le_mul this (Nat.succ_le_succ this))]
    exact_mod_cast a3
  have h3 := mul_le_mul_of_nonneg_right h2 (pow_pos r0 k).le
  rw [pow_succ (Real.exp (-c)) k] at h1
  have h4 : ((k + 1 : ℕ) : ℝ) ^ (2 * P + 2) * Real.exp (-c) ^ k ≤ 1 / 4 := by
    by_contra hc'
    have := mul_lt_mul_of_pos_right (not_le.1 hc') r0
    nlinarith
  nlinarith

/-- The arithmetic of one step. -/
lemma step_num {S S₀ Z k u q e τ α δ : ℝ} (hk : 0 < k) (hτ : 0 < τ) (hu : τ * k ≤ u) (he : 0 ≤ e)
    (hδ : 0 ≤ δ) (hα : 0 ≤ α) (S0 : 0 ≤ S) (Sk : S ≤ k) (hS : S ≤ S₀ * u / k + e * k) (q0 : 0 ≤ q)
    (qu : q ≤ u) (qa : q ≤ α * k)
    (hZ : S * (q * ((1 - δ) / (u + e * k)) - (q / u) ^ 2 / 2) - 2 * δ * q ≤ Z) :
    S - Z ≤ S₀ * (u - q) / k +
      (e + q / k * ((δ / τ + α / (2 * τ ^ 2) + 2 * δ) + e / τ ^ 2)) * k := by
  have t0 : 0 < τ * k := mul_pos hτ hk
  have u0 : 0 < u := t0.trans_le hu
  have ek : 0 ≤ e * k := mul_nonneg he hk.le
  have v0 : 0 < u + e * k := by linarith
  have a1 : q / u - q / (u + e * k) ≤ q / k * (e / τ ^ 2) := by
    have h1 : q / u - q / (u + e * k) = q * (e * k) / (u * (u + e * k)) := by
      field_simp; ring
    have h2 : q / k * (e / τ ^ 2) = q * (e * k) / (τ * k * (τ * k)) := by
      field_simp
    rw [h1, h2]
    exact div_le_div_of_nonneg_left (mul_nonneg q0 ek) (mul_pos t0 t0)
      (mul_le_mul hu (by linarith) t0.le u0.le)
  have a2 : q * δ / (u + e * k) ≤ q / k * (δ / τ) := by
    have h2 : q / k * (δ / τ) = q * δ / (τ * k) := by field_simp
    rw [h2]
    exact div_le_div_of_nonneg_left (mul_nonneg q0 hδ) t0 (by linarith)
  have a3 : (q / u) ^ 2 / 2 ≤ q / k * (α / (2 * τ ^ 2)) := by
    have h1 : q / u ≤ q / (τ * k) := div_le_div_of_nonneg_left q0 t0 hu
    have h2 := pow_le_pow_left₀ (div_nonneg q0 u0.le) h1 2
    have h3 : (q / (τ * k)) ^ 2 / 2 = q / k * ((q / k) / (2 * τ ^ 2)) := by field_simp
    have h4 : q / k ≤ α := (div_le_iff₀ hk).2 qa
    have h5 : q / k * ((q / k) / (2 * τ ^ 2)) ≤ q / k * (α / (2 * τ ^ 2)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4 (by positivity))
        (div_nonneg q0 hk.le)
    linarith
  have a4 : q / u - (q * ((1 - δ) / (u + e * k)) - (q / u) ^ 2 / 2) ≤
      q / k * (δ / τ + α / (2 * τ ^ 2) + e / τ ^ 2) := by
    have : q * ((1 - δ) / (u + e * k)) = q / (u + e * k) - q * δ / (u + e * k) := by ring
    rw [this]
    linarith
  have y0 : 0 ≤ q / k * (δ / τ + α / (2 * τ ^ 2) + e / τ ^ 2) := by positivity
  have a5 := (mul_le_mul_of_nonneg_left a4 S0).trans (mul_le_mul_of_nonneg_right Sk y0)
  have a6 : 0 ≤ 1 - q / u := sub_nonneg.2 ((div_le_one u0).2 qu)
  have a7 := mul_le_mul_of_nonneg_right hS a6
  have a8 : (S₀ * u / k + e * k) * (1 - q / u) = S₀ * (u - q) / k + e * k - e * k * (q / u) := by
    field_simp; ring
  have a9 : 0 ≤ e * k * (q / u) := mul_nonneg ek (div_nonneg q0 u0.le)
  have a10 : (e + q / k * ((δ / τ + α / (2 * τ ^ 2) + 2 * δ) + e / τ ^ 2)) * k =
      e * k + k * (q / k * (δ / τ + α / (2 * τ ^ 2) + e / τ ^ 2)) + 2 * δ * q := by
    field_simp; ring
  rw [a10]
  linarith

/-- The state after some batches: the vertices outside `A` are colored with the colors below `N`, every
part has at least `u` uncolored vertices, and every test has at most a proportion `u / k`, up to the
error `e k`. -/
structure Stg {V ι : Type} [Fintype V] (G : SimpleGraph V) (part : V → ι) (k N u : ℕ) (e : ℝ)
    (A : Finset V) (c : V → ℕ) : Prop where
  few : ∀ v ∉ A, c v < N
  proper : ∀ v ∉ A, ∀ w ∉ A, v ≠ w → (G.Adj v w ∨ part v = part w) → c v ≠ c w
  low : ∀ i, u ≤ (piece part A i).card
  high : ∀ x, ((tst G part A x).card : ℝ) ≤ (tst G part univ x).card * (u : ℝ) / k + e * k

/-- Add the sets of a batch as new colors. -/
lemma Stg.next {V ι : Type} [Fintype V] {G : SimpleGraph V} {part : V → ι}
    {k N u n : ℕ} {e τ α δ : ℝ} {A : Finset V} {c : V → ℕ} (h : Stg G part k N u e A c)
    (hk : 0 < k) (hτ : 0 < τ) (hu : τ * k ≤ u) (he : 0 ≤ e) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hpiece : ∀ i, (piece part univ i).card ≤ k) (hG : ∀ v, (univ.filter (G.Adj v)).card ≤ k)
    (nu : n ≤ u) (na : (n : ℝ) ≤ α * k) {K : Type} [Fintype K] (hn : Fintype.card K = n)
    (T : K → Finset V) (pit : ∀ c, CellPit G (piece part A) (T c))
    (hT : ∀ x, (tst G part A x).card *
      (n * ((1 - δ) / (u + e * k)) - (n / u : ℝ) ^ 2 / 2) - 2 * δ * n ≤
        ((tst G part A x).filter fun v => ∃ c, v ∈ T c).card) :
    ∃ A' c', Stg G part k (N + n) (u - n)
      (e + n / k * ((δ / τ + α / (2 * τ ^ 2) + 2 * δ) + e / τ ^ 2)) A' c' := by
  let num : K ≃ Fin n := Fintype.equivFinOfCardEq hn
  let A' := A.filter fun v => ¬ ∃ c, v ∈ T c
  let c' : V → ℕ := fun v => if H : v ∈ A ∧ ∃ c, v ∈ T c then N + num H.2.choose else c v
  have old : ∀ v ∉ A, c' v = c v := fun v hv => dite_eq_right fun H => hv H.1
  have new : ∀ v ∉ A', v ∈ A → ∃ j, v ∈ T j ∧ c' v = N + num j := fun v hv hA => by
    have H : ∃ c, v ∈ T c := by
      by_contra hc; exact hv (mem_filter.2 ⟨hA, hc⟩)
    exact ⟨H.choose, H.choose_spec, dite_eq_left ⟨hA, H⟩⟩
  have tA : ∀ x, tst G part A' x = (tst G part A x).filter fun v => ¬ ∃ c, v ∈ T c := fun x => by
    rcases x with i | v
    · exact filter_comm _ _ _
    · exact filter_comm _ _ _
  refine ⟨A', c', ⟨fun v hv => ?_, fun v hv w hw hne had => ?_, fun i => ?_, fun x => ?_⟩⟩
  · by_cases hA : v ∈ A
    · obtain ⟨j, -, e⟩ := new v hv hA
      rw [e]; exact Nat.add_lt_add_left (num j).2 N
    · rw [old v hA]; exact (h.few v hA).trans_le (Nat.le_add_right _ _)
  · by_cases hA : v ∈ A <;> by_cases hB : w ∈ A
    · obtain ⟨j, hj, e⟩ := new v hv hA
      obtain ⟨j', hj', e'⟩ := new w hw hB
      rw [e, e']
      intro hc
      have : j = j' := num.injective (Fin.ext (Nat.add_left_cancel hc))
      subst this
      rcases had with had | had
      · exact (pit j).2.2 v hj w hj' had
      · exact hne ((pit j).2.1 (part v) v hj w hj' (mem_piece.2 ⟨hA, rfl⟩) (mem_piece.2 ⟨hB, had.symm⟩))
    · obtain ⟨j, hj, e⟩ := new v hv hA
      rw [e, old w hB]
      have := h.few w hB
      omega
    · obtain ⟨j, hj, e⟩ := new w hw hB
      rw [e, old v hA]
      have := h.few v hA
      omega
    · rw [old v hA, old w hB]
      exact h.proper v hA w hB hne had
  · have e1 : piece part A' i = (piece part A i).filter fun v => ¬ ∃ c, v ∈ T c := tA (Sum.inl i)
    have e2 := card_filter_add_card_filter_not (s := piece part A i) fun v => ∃ c, v ∈ T c
    have e3 : ((piece part A i).filter fun v => ∃ c, v ∈ T c).card ≤ n := by
      have sub : ((piece part A i).filter fun v => ∃ c, v ∈ T c) ⊆
          (univ : Finset K).biUnion fun c => (piece part A i).filter (· ∈ T c) := by
        intro v hv
        obtain ⟨h1, c, h2⟩ := mem_filter.1 hv
        exact mem_biUnion.2 ⟨c, mem_univ _, mem_filter.2 ⟨h1, h2⟩⟩
      refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 1 fun c _ =>
        card_le_one.2 fun v hv w hw => ?_).trans (by rw [card_univ, hn, mul_one]))
      have hv := mem_filter.1 hv
      have hw := mem_filter.1 hw
      exact (pit c).2.1 i v hv.2 w hw.2 hv.1 hw.1
    have := h.low i
    rw [e1]
    omega
  · have e2 := card_filter_add_card_filter_not (s := tst G part A x) fun v => ∃ c, v ∈ T c
    have e3 : ((tst G part A' x).card : ℝ) = (tst G part A x).card -
        ((tst G part A x).filter fun v => ∃ c, v ∈ T c).card := by
      rw [tA x, ← e2]; push_cast; ring
    rw [e3, Nat.cast_sub nu]
    exact step_num (Nat.cast_pos.2 hk) hτ hu he hδ hα (Nat.cast_nonneg _)
      (Nat.cast_le.2 (tst_card hpiece hG x)) (h.high x) (Nat.cast_nonneg _) (Nat.cast_le.2 nu) na (hT x)

end
end StrongColorability
