import Conjectures.YanPengLinearPerfection
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Ordinary Turán density from Lagrangian perfection

A balanced multipartite construction on a multiple of the number of parts
embeds in every larger construction with the same number of parts.
This supplies lower bounds on every order, even between two multiples.
-/

open Finset Filter Topology

namespace YanPengLinearPerfection

/-- Uniform hosts on a prescribed vertex set that avoid a copy of the forbidden family. -/
noncomputable def freeHosts (r n : ℕ) {t : ℕ} (F : Finset (Finset (Fin t))) :
    Finset (Finset (Finset (Fin n))) := by
  classical
  exact univ.filter (fun G => IsUniform r G ∧ ¬ Embeds F G)

theorem mem_freeHosts {r n t : ℕ} {F : Finset (Finset (Fin t))}
    {G : Finset (Finset (Fin n))} : G ∈ freeHosts r n F ↔ IsUniform r G ∧ ¬ Embeds F G := by
  classical
  simp [freeHosts]

/-- The extremal edge count. We use zero for the empty family of admissible hosts. -/
noncomputable def turanNumber (r n : ℕ) {t : ℕ} (F : Finset (Finset (Fin t))) : ℕ :=
  (freeHosts r n F).sup Finset.card

/-- Initial segments preserve all residue classes, hence every admissible edge. -/
theorem multipartite_mono (r q : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    (completeMultipartite r m q).card ≤ (completeMultipartite r n q).card := by
  let f : Fin m → Fin n := Fin.castLE hmn
  have hf : Function.Injective f := by
    intro a b h
    exact Fin.ext (congrArg (fun z : Fin n => z.val) h)
  rw [← card_image_of_injective _ (Finset.image_injective hf)]
  apply card_le_card
  intro e he
  obtain ⟨a, ha, rfl⟩ := mem_image.mp he
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
  · rw [card_image_of_injective _ hf]
    exact completeMultipartite_uniform r m q a ha
  · intro i hi j hj hij
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
    exact congrArg f ((mem_filter.mp ha).2 u hu v hv hij)

/-- The number of complete blocks suffices for a lower bound on every order. -/
theorem turanNumber_lb {t : ℕ} (r n : ℕ) (ht : 2 ≤ t)
    {F : Finset (Finset (Fin t))} (hc : IsPairCovering F) :
    (t - 1).choose r * (n / (t - 1)) ^ r ≤ turanNumber r n F := by
  apply (completeMultipartite_card_ge r (n / (t - 1)) (t - 1)).trans
  apply (multipartite_mono r (t - 1) (Nat.div_mul_le_self n (t - 1))).trans
  exact Finset.le_sup (f := Finset.card) (mem_freeHosts.mpr
    ⟨completeMultipartite_uniform r n (t - 1), not_embeds_pairCovering_completeMultipartite ht hc⟩)

theorem turanNumber_ub {r t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n)
    {F : Finset (Finset (Fin t))} (hc : IsPairCovering F) :
    (r.factorial : ℝ) * (turanNumber r n F : ℝ) / (n : ℝ)^r ≤ lagrangianDensity r t F := by
  have hne : (freeHosts r n F).Nonempty :=
    ⟨_, mem_freeHosts.mpr ⟨completeMultipartite_uniform r n (t - 1),
      not_embeds_pairCovering_completeMultipartite ht hc⟩⟩
  obtain ⟨G, hG, hcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [turanNumber, hcard]
  exact uniform_edge_density_le_lagrangianDensity hn (mem_freeHosts.mp hG).1 (mem_freeHosts.mp hG).2

theorem dval_tendsto_one (r : ℕ) :
    Tendsto (fun n : ℕ => dval r n) atTop (𝓝 1) := by
  have hprod : ∀ n : ℕ, 1 ≤ n → r ≤ n →
      dval r n = ∏ i ∈ range r, (1 - (i : ℝ) / (n : ℝ)) := by
    intro n hn hrn
    unfold dval
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hdesc : (n.descFactorial r : ℝ) = ∏ i ∈ range r, ((n : ℝ) - (i : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine prod_congr rfl fun i hi => ?_
      have hi' : i ≤ n := le_trans (le_of_lt (mem_range.mp hi)) hrn
      rw [Nat.cast_sub hi']
    rw [hdesc]
    have hpow : (n : ℝ) ^ r = ∏ _i ∈ range r, (n : ℝ) := by rw [prod_const, card_range]
    rw [hpow, ← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    field_simp [hnR]
  have hlim : Tendsto (fun n : ℕ => ∏ i ∈ range r, (1 - (i : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    have : (1 : ℝ) = ∏ _i ∈ range r, (1 : ℝ) := by simp
    rw [this]
    refine tendsto_finsetProd (range r) fun i _ => ?_
    have h0 : Tendsto (fun n : ℕ => (i : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 r)] with n hn
  exact (hprod n (le_trans (le_max_left _ _) hn) (le_trans (le_max_right _ _) hn)).symm

/-- `((n / q : ℕ) : ℝ) / (n : ℝ) → 1 / q` as `n → ∞`. -/
theorem nat_div_tendsto {q : ℕ} (hq : 1 ≤ q) :
    Tendsto (fun n : ℕ => ((n / q : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / (q : ℝ))) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => (1 : ℝ) / (q : ℝ) - (1 : ℝ) / (n : ℝ))
    (h := fun _ : ℕ => (1 : ℝ) / (q : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hmod : n < q * (n / q) + q := by
      have := Nat.div_add_mod n q
      have := Nat.mod_lt n (by omega : 0 < q)
      omega
    have hmodR : (n : ℝ) ≤ (q : ℝ) * ((n / q : ℕ) : ℝ) + (q : ℝ) := by
      exact_mod_cast hmod.le
    have h1 : (n : ℝ) - (q : ℝ) ≤ (q : ℝ) * ((n / q : ℕ) : ℝ) := by linarith
    have h2 : (n : ℝ) / ((q : ℝ) * (n : ℝ)) - (q : ℝ) / ((q : ℝ) * (n : ℝ)) ≤
        ((n / q : ℕ) : ℝ) / (n : ℝ) := by
      rw [← sub_div, div_le_iff₀ (by positivity)]
      calc (n : ℝ) - (q : ℝ) ≤ (q : ℝ) * ((n / q : ℕ) : ℝ) := h1
        _ = ((n / q : ℕ) : ℝ) / (n : ℝ) * ((q : ℝ) * (n : ℝ)) := by field_simp
    have h3 : (1 : ℝ) / (q : ℝ) - (1 : ℝ) / (n : ℝ) =
        (n : ℝ) / ((q : ℝ) * (n : ℝ)) - (q : ℝ) / ((q : ℝ) * (n : ℝ)) := by
      field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle : (q : ℝ) * ((n / q : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.mul_div_le n q
    rw [div_le_div_iff₀ hnR hqR, one_mul]
    linarith

/-- The limiting lower bound follows by rounding each of the part sizes down. -/
theorem normalized_turan_limit {r t : ℕ} (ht : 2 ≤ t)
    {F : Finset (Finset (Fin t))} (hc : IsPairCovering F)
    (hperf : lagrangianDensity r t F = dval r (t - 1)) :
    Tendsto (fun n : ℕ => (r.factorial : ℝ) * (turanNumber r n F : ℝ) / (n : ℝ)^r)
      atTop (𝓝 (dval r (t - 1))) := by
  let q := t - 1
  have hq : 1 ≤ q := by dsimp [q]; omega
  let lo := fun n : ℕ => ((q.descFactorial r : ℕ) : ℝ) * (((n / q : ℕ) : ℝ) / (n : ℝ)) ^ r
  have hlow : Tendsto lo atTop (𝓝 (dval r q)) := by
    have h := ((nat_div_tendsto hq).pow r).const_mul (q.descFactorial r : ℝ)
    simpa only [lo, dval, div_pow, one_pow, mul_one_div] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · apply Eventually.of_forall
    intro n
    have hb : (q.choose r : ℝ) * ((n / q : ℕ) : ℝ) ^ r ≤ (turanNumber r n F : ℝ) := by
      exact_mod_cast turanNumber_lb r n ht hc
    dsimp only [lo]
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_pow, ← mul_div_assoc, mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (turanNumber_ub (r := r) ht hn hc).trans hperf.le

/-- The usual Turán density of a pair-covering family, assuming the Lagrangian equality. -/
theorem steiner_turan_density_of_perfection {r t : ℕ} (ht : 2 ≤ t)
    {F : Finset (Finset (Fin t))} (hc : IsPairCovering F)
    (hperf : lagrangianDensity r t F = dval r (t - 1)) :
    Tendsto (fun n : ℕ => (turanNumber r n F : ℝ) / (n.choose r : ℝ))
      atTop (𝓝 (dval r (t - 1))) := by
  have h := (normalized_turan_limit ht hc hperf).div (dval_tendsto_one r) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp only [Pi.div_apply, dval]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hf : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  rw [div_div_div_cancel_right₀ (pow_ne_zero r hn'), mul_div_mul_left _ _ hf]

end YanPengLinearPerfection
