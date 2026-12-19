import Conjectures.YanPengSparsePerfection.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Optimal weightings: existence, the first-order condition, and the reduction
-/

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace YanPengSparsePerfection

section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem simplex_subset_Icc : simplex V ⊆ Set.Icc (0 : V → ℝ) 1 := by
  intro x hx
  refine ⟨fun i => hx.1 i, fun i => ?_⟩
  show x i ≤ 1
  rw [← hx.2]
  exact single_le_sum (fun j _ => hx.1 j) (mem_univ i)

theorem simplex_closed : IsClosed (simplex V) := by
  have : simplex V = (⋂ i, {x : V → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i = 1} := by
    ext x; simp [simplex]
  rw [this]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
    (isClosed_eq (by fun_prop) continuous_const)

theorem simplex_compact : IsCompact (simplex V) :=
  IsCompact.of_isClosed_subset isCompact_Icc simplex_closed simplex_subset_Icc

theorem lagPoly_continuous (r : ℕ) (G : Finset (Finset V)) : Continuous (lagPoly r G) := by
  unfold lagPoly; fun_prop

theorem simplex_nonempty [Nonempty V] : (simplex V).Nonempty := by
  refine ⟨fun _ => 1 / (Fintype.card V : ℝ), fun i => by positivity, ?_⟩
  rw [sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem exists_maximizer [Nonempty V] (r : ℕ) (G : Finset (Finset V)) :
    ∃ x ∈ simplex V, IsMaxOn (lagPoly r G) (simplex V) x ∧ lagrangian r G = lagPoly r G x := by
  obtain ⟨x, hx, hmax⟩ := simplex_compact.exists_isMaxOn simplex_nonempty
    (lagPoly_continuous r G).continuousOn
  refine ⟨x, hx, hmax, ?_⟩
  apply IsGreatest.csSup_eq
  exact ⟨Set.mem_image_of_mem _ hx, fun y ⟨z, hz, hzy⟩ => hzy ▸ hmax hz⟩

theorem lagPoly_le_lagrangian (r : ℕ) (G : Finset (Finset V)) {x : V → ℝ} (hx : x ∈ simplex V) :
    lagPoly r G x ≤ lagrangian r G :=
  le_csSup ((simplex_compact.image (lagPoly_continuous r G)).bddAbove) (Set.mem_image_of_mem _ hx)

/-- The link identity `L = ∑ x_i L_i`. -/
theorem sum_mul_link {r : ℕ} (hr : 1 ≤ r) {G : Finset (Finset V)} (hG : IsUniform r G)
    (x : V → ℝ) : ∑ i, x i * link r G i x = lagPoly r G x := by
  unfold link lagPoly
  have hfac : (r.factorial : ℝ) = r * ((r - 1).factorial : ℝ) := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    simp [Nat.factorial_succ]
  have hswap : ∑ i, x i * ∑ e ∈ G.filter (fun e => i ∈ e), ∏ k ∈ e.erase i, x k =
      ∑ e ∈ G, ∑ i ∈ e, x i * ∏ k ∈ e.erase i, x k := by
    simp_rw [mul_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_filter]
    congr 1
    ext i; simp
  calc ∑ i, x i * (((r - 1).factorial : ℝ) * ∑ e ∈ G.filter (fun e => i ∈ e), ∏ k ∈ e.erase i, x k)
      = ((r - 1).factorial : ℝ) * ∑ i, x i * ∑ e ∈ G.filter (fun e => i ∈ e), ∏ k ∈ e.erase i, x k := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
    _ = ((r - 1).factorial : ℝ) * ∑ e ∈ G, ∑ i ∈ e, x i * ∏ k ∈ e.erase i, x k := by rw [hswap]
    _ = ((r - 1).factorial : ℝ) * ∑ e ∈ G, (r : ℝ) * ∏ k ∈ e, x k := by
        congr 1
        refine sum_congr rfl fun e he => ?_
        rw [sum_congr rfl fun i hi => mul_prod_erase e x hi, sum_const, hG e he, nsmul_eq_mul]
    _ = (r.factorial : ℝ) * ∑ e ∈ G, ∏ i ∈ e, x i := by
        rw [hfac, ← mul_sum]; ring

/-- Derivative of the Lagrangian along a direction. -/
theorem hasDerivAt_lagPoly {r : ℕ} (hr : 1 ≤ r) {G : Finset (Finset V)} (hG : IsUniform r G)
    (x c : V → ℝ) :
    HasDerivAt (fun ε : ℝ => lagPoly r G (fun k => x k + ε * c k))
      ((r : ℝ) * ∑ k, c k * link r G k x) 0 := by
  have hfac : (r.factorial : ℝ) = r * ((r - 1).factorial : ℝ) := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    simp [Nat.factorial_succ]
  have he : ∀ e ∈ G, HasDerivAt (fun ε : ℝ => ∏ k ∈ e, (x k + ε * c k))
      (∑ k ∈ e, (∏ l ∈ e.erase k, (x l + 0 * c l)) * c k) 0 := by
    intro e _
    have := HasDerivAt.finsetProd (u := e) (f := fun k ε => x k + ε * c k) (f' := fun k => c k)
      (x := 0) (fun k _ => by
        have h1 := (hasDerivAt_id (0 : ℝ)).mul_const (c k)
        have h2 := h1.const_add (x k)
        simpa using h2)
    convert this using 1
    · ext ε; simp [Finset.prod_apply]
  have hs := HasDerivAt.sum (u := G) (A := fun e ε => ∏ k ∈ e, (x k + ε * c k)) he
  have hs2 := hs.const_mul (r.factorial : ℝ)
  unfold lagPoly
  convert hs2 using 1
  · ext ε; simp [Finset.sum_apply]
  · simp only [zero_mul, add_zero]
    unfold link
    rw [hfac]
    have hswap : ∑ e ∈ G, ∑ k ∈ e, (∏ l ∈ e.erase k, x l) * c k =
        ∑ k, c k * ∑ e ∈ G.filter (fun e => k ∈ e), ∏ l ∈ e.erase k, x l := by
      simp_rw [mul_sum, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_filter]
      have : univ.filter (fun k => k ∈ e) = e := by ext; simp
      rw [this]
      refine sum_congr rfl fun k _ => by ring
    rw [hswap, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => by ring

/-- First-order condition at a maximizer. -/
theorem link_le_of_max {r : ℕ} (hr : 1 ≤ r) {G : Finset (Finset V)} (hG : IsUniform r G)
    {x : V → ℝ} (hx : x ∈ simplex V) (hmax : IsMaxOn (lagPoly r G) (simplex V) x) {i : V}
    (hi : 0 < x i) (j : V) : link r G j x ≤ link r G i x := by
  by_cases hij : j = i
  · rw [hij]
  set c : V → ℝ := fun k => (if k = j then 1 else 0) - (if k = i then 1 else 0) with hc
  have hd := hasDerivAt_lagPoly hr hG x c
  have hsumc : ∑ k, c k * link r G k x = link r G j x - link r G i x := by
    simp only [hc, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
      ite_true]
  rw [hsumc] at hd
  by_contra hcon
  push Not at hcon
  have hpos : 0 < (r : ℝ) * (link r G j x - link r G i x) := by
    have : (0 : ℝ) < r := by exact_mod_cast hr
    exact mul_pos this (by linarith)
  have ht := hd.tendsto_slope_zero_right
  have hev1 := ht.eventually (lt_mem_nhds hpos)
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (x i) := Ioo_mem_nhdsGT hi
  obtain ⟨ε, h1, h2⟩ := (hev1.and hev2).exists
  have hmem : (fun k => x k + ε * c k) ∈ simplex V := by
    refine ⟨fun k => ?_, ?_⟩
    · simp only [hc]
      by_cases hk : k = i
      · subst hk; simp [Ne.symm hij]; linarith [h2.2]
      · by_cases hk2 : k = j
        · subst hk2; simp [hk]; linarith [hx.1 k, h2.1]
        · simp [hk, hk2]; exact hx.1 k
    · rw [sum_add_distrib, hx.2, ← mul_sum]
      simp [hc, sum_sub_distrib]
  have hle : lagPoly r G (fun k => x k + ε * c k) ≤ lagPoly r G x := hmax hmem
  have hx0 : (fun k => x k + 0 * c k) = x := by ext k; simp
  simp only [zero_add, smul_eq_mul, hx0] at h1
  have hεpos : 0 < ε := h2.1
  have : 0 < lagPoly r G (fun k => x k + ε * c k) - lagPoly r G x := by
    have := mul_pos hεpos h1
    rwa [← mul_assoc, mul_inv_cancel₀ hεpos.ne', one_mul] at this
  linarith

theorem lagPoly_le_link_of_max {r : ℕ} (hr : 1 ≤ r) {G : Finset (Finset V)} (hG : IsUniform r G)
    {x : V → ℝ} (hx : x ∈ simplex V) (hmax : IsMaxOn (lagPoly r G) (simplex V) x) {i : V}
    (hi : 0 < x i) : lagPoly r G x ≤ link r G i x := by
  rw [← sum_mul_link hr hG x]
  calc ∑ k, x k * link r G k x ≤ ∑ k, x k * link r G i x :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (link_le_of_max hr hG hx hmax hi k) (hx.1 k)
    _ = link r G i x := by rw [← sum_mul, hx.2, one_mul]

end

/-! ## Complete graphs and the reduction to the link criterion -/

theorem complete_uniform (r n : ℕ) : IsUniform r (complete r n) :=
  fun _ he => (mem_powersetCard.1 he).2

theorem lagrangian_complete {r q : ℕ} (hr : 2 ≤ r) (hq : 1 ≤ q) :
    lagrangian r (complete r q) = dval r q := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x, hx, hmax, heq⟩ := exists_maximizer r (complete r q)
  rw [heq]
  apply le_antisymm
  · calc lagPoly r (complete r q) x ≤ _ := lagPoly_le_complete (complete_uniform r q) hx.1
      _ ≤ dval r (univ.filter (fun i => 0 < x i)).card := clique_bound hr hx.1 hx.2
      _ ≤ dval r q := by
          apply dval_mono
          · rw [card_pos]
            by_contra hc
            rw [not_nonempty_iff_eq_empty] at hc
            have : ∀ i, x i = 0 := fun i => by
              have : i ∉ univ.filter (fun i => 0 < x i) := by rw [hc]; exact notMem_empty i
              simp only [mem_filter, mem_univ, true_and, not_lt] at this
              exact le_antisymm this (hx.1 i)
            have h2 := hx.2
            simp [this] at h2
          · calc _ ≤ (univ : Finset (Fin q)).card := card_filter_le _ _
              _ = q := by simp
  · set u : Fin q → ℝ := fun _ => 1 / (q : ℝ)
    have hu : u ∈ simplex (Fin q) := by
      refine ⟨fun _ => by positivity, ?_⟩
      simp only [u, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      field_simp
    have hval : lagPoly r (complete r q) u = dval r q := by
      unfold lagPoly complete dval
      have := esym_uniform r (univ : Finset (Fin q)) (1 / (q : ℝ))
      unfold esym at this
      rw [this, Nat.descFactorial_eq_factorial_mul_choose, card_univ, Fintype.card_fin]
      push_cast
      rw [div_pow, one_pow]; ring
    rw [← hval]
    exact hmax hu

theorem not_embeds_complete {r t : ℕ} (ht : 1 ≤ t) (F : Finset (Finset (Fin t))) :
    ¬ Embeds F (complete r (t - 1)) := by
  rintro ⟨φ, hφ, _⟩
  have := Fintype.card_le_of_injective φ hφ
  simp at this
  omega

/-- Reduction of perfection to the link criterion. -/
theorem perfect_of_link_criterion {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) (F : Finset (Finset (Fin t)))
    (hcrit : ∀ (n : ℕ) (G : Finset (Finset (Fin n))) (x : Fin n → ℝ), IsUniform r G →
      x ∈ simplex (Fin n) → t ≤ (univ.filter (fun i => 0 < x i)).card →
      (∀ i, 0 < x i → dval r (t - 1) ≤ link r G i x) → Embeds F G) :
    lagrangianDensity r t F = dval r (t - 1) := by
  unfold lagrangianDensity
  apply IsGreatest.csSup_eq
  refine ⟨⟨t - 1, complete r (t - 1), complete_uniform r _, not_embeds_complete (by omega) F,
    lagrangian_complete hr (by omega)⟩, ?_⟩
  rintro l ⟨n, G, hG, hfree, rfl⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : simplex (Fin 0) = ∅ := by
      ext x; simp [simplex]
    unfold lagrangian
    rw [this, Set.image_empty, Real.sSup_empty]
    exact dval_nonneg r _
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x, hx, hmax, heq⟩ := exists_maximizer r G
  rw [heq]
  by_contra hcon
  push Not at hcon
  have hlink : ∀ i, 0 < x i → dval r (t - 1) ≤ link r G i x := fun i hi =>
    (hcon.le).trans (lagPoly_le_link_of_max (by omega) hG hx hmax hi)
  by_cases hs : t ≤ (univ.filter (fun i => 0 < x i)).card
  · exact hfree (hcrit n G x hG hx hs hlink)
  · push Not at hs
    have hspos : 0 < (univ.filter (fun i => 0 < x i)).card := by
      rw [card_pos]
      by_contra hc
      rw [not_nonempty_iff_eq_empty] at hc
      have : ∀ i, x i = 0 := fun i => by
        have : i ∉ univ.filter (fun i => 0 < x i) := by rw [hc]; exact notMem_empty i
        simp only [mem_filter, mem_univ, true_and, not_lt] at this
        exact le_antisymm this (hx.1 i)
      have h2 := hx.2
      simp [this] at h2
    have := (lagPoly_le_complete hG hx.1).trans ((clique_bound hr hx.1 hx.2).trans
      (dval_mono hspos (by omega : (univ.filter (fun i => 0 < x i)).card ≤ t - 1)))
    linarith

theorem isLagrangianPerfect_of_link_criterion {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t)
    (F : Finset (Finset (Fin t)))
    (hcrit : ∀ (n : ℕ) (G : Finset (Finset (Fin n))) (x : Fin n → ℝ), IsUniform r G →
      x ∈ simplex (Fin n) → t ≤ (univ.filter (fun i => 0 < x i)).card →
      (∀ i, 0 < x i → dval r (t - 1) ≤ link r G i x) → Embeds F G) :
    IsLagrangianPerfect r t F := by
  unfold IsLagrangianPerfect
  rw [perfect_of_link_criterion hr ht F hcrit, lagrangian_complete hr (by omega)]

end YanPengSparsePerfection
