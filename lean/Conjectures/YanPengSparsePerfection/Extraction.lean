import Conjectures.YanPengSparsePerfection.Lagrange
import Conjectures.YanPengSparsePerfection.Sampling

/-!
# Extraction of a nearly complete host from a weighting with large links
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengSparsePerfection

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weight of the missing `r`-sets. -/
noncomputable def missW (r : ℕ) (G : Finset (Finset V)) (x : V → ℝ) : ℝ :=
  ∑ M ∈ (powersetCard r (univ : Finset V)).filter (fun S => S ∉ G), ∏ i ∈ M, x i

/-- The missing `r`-subsets of a host set `T`. -/
def missIn (r : ℕ) (G : Finset (Finset V)) (T : Finset V) : Finset (Finset V) :=
  (T.powersetCard r).filter (fun S => S ∉ G)

theorem missW_nonneg (r : ℕ) (G : Finset (Finset V)) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ missW r G x := sum_nonneg fun _ _ => prod_nonneg fun i _ => hx i

theorem analytic_bounds {r t : ℕ} (hr : 3 ≤ r) (ht : r + 2 ≤ t) {G : Finset (Finset V)}
    (hG : IsUniform r G) {x : V → ℝ} (hx : x ∈ simplex V)
    (hlink : ∀ i, 0 < x i → dval r (t - 1) ≤ link r G i x) :
    (∀ i, x i ≤ 1 - dval r (t - 1)) ∧ ((t : ℝ) - 1) * (1 - dval r (t - 1)) ≤ (r : ℝ) * (r - 1) / 2 ∧
    (t : ℝ) ^ 2 * ((r.factorial : ℝ) * missW r G x) + (r : ℝ) * (r - 1) / 2 * t ^ 2 * ∑ i, x i ^ 2
      ≤ (r : ℝ) * (r - 1) / 2 * t + (2 * ((r : ℝ) * (r - 1) / 2) +
        4 * (r : ℝ) ^ 4 * ((r : ℝ) * (r - 1) / 2) ^ 2) := by
  set b : ℝ := (r : ℝ) * (r - 1) / 2 with hb
  set μ := 1 - dval r (t - 1) with hμ
  have ht1 : (0 : ℝ) < (t - 1 : ℕ) := by exact_mod_cast (by omega : 0 < t - 1)
  have htc : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hμb : μ ≤ b / ((t - 1 : ℕ) : ℝ) := one_sub_dval_le (by omega) (by omega)
  have hμb' : ((t : ℝ) - 1) * μ ≤ b := by
    rw [← htc]; rw [le_div_iff₀ ht1] at hμb; linarith
  have hμ0 : 0 ≤ μ := by rw [hμ]; linarith [dval_le_one (r := r) (by omega : 0 < t - 1)]
  have hxμ : ∀ i, x i ≤ μ := by
    intro i
    rcases lt_or_ge 0 (x i) with h | h
    · have := x_le_one_sub_link (by omega) hG i hx.1 hx.2
      linarith [hlink i h]
    · linarith [hx.1 i]
  refine ⟨hxμ, hμb', ?_⟩
  have hb0 : 0 ≤ b := by rw [hb]; have : (3:ℝ) ≤ r := by exact_mod_cast hr
                         nlinarith
  have htr : (r : ℝ) + 2 ≤ t := by exact_mod_cast ht
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hlag : dval r (t - 1) ≤ lagPoly r G x := by
    rw [← sum_mul_link (by omega) hG x]
    calc dval r (t - 1) = ∑ i, x i * dval r (t - 1) := by rw [← sum_mul, hx.2, one_mul]
      _ ≤ ∑ i, x i * link r G i x := by
          refine sum_le_sum fun i _ => ?_
          rcases lt_or_ge 0 (x i) with h | h
          · exact mul_le_mul_of_nonneg_left (hlink i h) (hx.1 i)
          · have : x i = 0 := le_antisymm h (hx.1 i)
            simp [this]
  have hinj := injSum_le r hx.1 hx.2 hxμ
  have hR := injSum_sub_lagPoly hG x
  have hS2 : ∑ i, x i ^ 2 ≤ μ := by
    calc ∑ i, x i ^ 2 ≤ ∑ i, x i * μ := sum_le_sum fun i _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_left (hxμ i) (hx.1 i)
      _ = μ := by rw [← sum_mul, hx.2, one_mul]
  have hS20 : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hkey : (r.factorial : ℝ) * missW r G x + b * ∑ i, x i ^ 2 ≤ μ + (r : ℝ) ^ 4 * μ ^ 2 := by
    unfold missW
    have : (r : ℝ) ^ 4 * μ * ∑ i, x i ^ 2 ≤ (r : ℝ) ^ 4 * μ ^ 2 := by
      rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hS2 (by positivity)
    rw [hb] at *
    linarith
  have htμ : (t : ℝ) * μ ≤ 2 * b := by nlinarith
  have ht2μ : (t : ℝ) ^ 2 * μ ≤ ((t : ℝ) + 2) * b := by nlinarith
  have ht2μ2 : (t : ℝ) ^ 2 * μ ^ 2 ≤ 4 * b ^ 2 := by
    have h0 : 0 ≤ (t : ℝ) * μ := by positivity
    nlinarith
  have htt : (0 : ℝ) ≤ (t : ℝ) ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left hkey htt
  have h5 : (r : ℝ) ^ 4 * ((t : ℝ) ^ 2 * μ ^ 2) ≤ (r : ℝ) ^ 4 * (4 * b ^ 2) :=
    mul_le_mul_of_nonneg_left ht2μ2 (by positivity)
  have e1 : (t : ℝ) ^ 2 * (μ + (r : ℝ) ^ 4 * μ ^ 2) = (t : ℝ) ^ 2 * μ + (r : ℝ) ^ 4 * ((t : ℝ) ^ 2 * μ ^ 2) := by ring
  have e2 : (t : ℝ) ^ 2 * ((r.factorial : ℝ) * missW r G x + b * ∑ i, x i ^ 2) =
      (t : ℝ) ^ 2 * ((r.factorial : ℝ) * missW r G x) + b * (t : ℝ) ^ 2 * ∑ i, x i ^ 2 := by ring
  have e3 : ((t : ℝ) + 2) * b = b * t + 2 * b := by ring
  linarith

theorem cs_heavy (H : Finset V) (x : V → ℝ) :
    (∑ i ∈ H, x i) ^ 2 ≤ (H.card : ℝ) * ∑ i ∈ H, x i ^ 2 := by
  have := sum_mul_sq_le_sq_mul_sq H (fun _ => (1 : ℝ)) x
  simpa using this

theorem missIn_card_eq_sum (r : ℕ) (G : Finset (Finset V)) {T T' : Finset V} (h : T ⊆ T') :
    ((missIn r G T).card : ℝ) = ∑ M ∈ missIn r G T', (if M ⊆ T then (1 : ℝ) else 0) := by
  have : missIn r G T = (missIn r G T').filter (fun M => M ⊆ T) := by
    ext M
    simp only [missIn, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1.trans h, h2⟩, h3⟩, h1⟩
    · rintro ⟨⟨⟨_, h2⟩, h3⟩, h4⟩; exact ⟨⟨h4, h2⟩, h3⟩
  rw [this, card_filter]; push_cast; rfl

theorem one_le_prod_of_one_le {s : Finset V} {f : V → ℝ} (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  have := prod_le_prod₀ (s := s) (f := fun _ => (1 : ℝ)) (g := f) (fun _ _ => zero_le_one) h
  simpa using this

/-- The sampling case of the extraction. -/
theorem sample_host {r : ℕ} (hr : 2 ≤ r) (G : Finset (Finset V)) {x : V → ℝ}
    (hx : ∀ i, 0 ≤ x i) {H Lt : Finset V} (hdisj : Disjoint H Lt) {t : ℕ} (ht : 0 < t)
    (hH : ∀ i ∈ H, 1 / (4 * (t : ℝ)) ≤ x i) (hL : ∀ i ∈ Lt, x i < 1 / (4 * (t : ℝ)))
    {α : ℝ} (hα : 0 < α)
    (hE : 0 < (H.card : ℝ) + 4 * t * (∑ i ∈ Lt, x i) - t + 1 - α * 4 ^ r * t ^ 2 * missW r G x) :
    ∃ T : Finset V, t ≤ T.card ∧
      ((missIn r G T).card : ℝ) ≤ 1 / α * ((T.card : ℝ) - t + 1) * (t : ℝ) ^ (r - 2) := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  set p : V → ℝ := fun i => 4 * t * x i with hp
  have hp0 : ∀ i ∈ Lt, 0 ≤ p i := fun i _ => by simp only [hp]; have := hx i; positivity
  have hp1 : ∀ i ∈ Lt, p i ≤ 1 := by
    intro i hi
    have := hL i hi
    simp only [hp]
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have htr : (0 : ℝ) < (t : ℝ) ^ (r - 2) := by positivity
  set Ψ : Finset V → ℝ := fun Q => ((H.card : ℝ) + Q.card) - t + 1 -
    α * ((missIn r G (H ∪ Q)).card : ℝ) / (t : ℝ) ^ (r - 2) with hΨ
  -- expected missing count
  have hEmiss : ∑ Q ∈ Lt.powerset, ωt Lt p Q * ((missIn r G (H ∪ Q)).card : ℝ) ≤
      (4 * (t : ℝ)) ^ r * missW r G x := by
    have h1 : ∀ Q ∈ Lt.powerset, ωt Lt p Q * ((missIn r G (H ∪ Q)).card : ℝ) =
        ∑ M ∈ missIn r G (H ∪ Lt), (if M.filter (fun i => i ∈ Lt) ⊆ Q then ωt Lt p Q else 0) := by
      intro Q hQ
      have hQL := mem_powerset.1 hQ
      rw [missIn_card_eq_sum r G (union_subset_union (subset_refl H) hQL), mul_sum]
      refine sum_congr rfl fun M hM => ?_
      have hMsub : M ⊆ H ∪ Lt := (mem_powersetCard.1 (mem_filter.1 hM).1).1
      have hiff : M ⊆ H ∪ Q ↔ M.filter (fun i => i ∈ Lt) ⊆ Q := by
        constructor
        · intro h i hi
          rw [mem_filter] at hi
          rcases mem_union.1 (h hi.1) with h' | h'
          · exact absurd hi.2 (disjoint_left.1 hdisj h')
          · exact h'
        · intro h i hi
          rcases mem_union.1 (hMsub hi) with h' | h'
          · exact mem_union_left _ h'
          · exact mem_union_right _ (h (mem_filter.2 ⟨hi, h'⟩))
      by_cases hc : M ⊆ H ∪ Q
      · rw [iteT hc, iteT (hiff.1 hc), mul_one]
      · rw [iteF hc, iteF (fun h => hc (hiff.2 h)), mul_zero]
    rw [sum_congr rfl h1, sum_comm]
    calc ∑ M ∈ missIn r G (H ∪ Lt), ∑ Q ∈ Lt.powerset,
          (if M.filter (fun i => i ∈ Lt) ⊆ Q then ωt Lt p Q else 0)
        = ∑ M ∈ missIn r G (H ∪ Lt), ∏ i ∈ M.filter (fun i => i ∈ Lt), p i := by
          refine sum_congr rfl fun M _ => ?_
          exact sum_ωt_subset Lt p (fun i hi => (mem_filter.1 hi).2)
      _ ≤ ∑ M ∈ missIn r G (H ∪ Lt), (4 * (t : ℝ)) ^ r * ∏ i ∈ M, x i := by
          refine sum_le_sum fun M hM => ?_
          have hMsub : M ⊆ H ∪ Lt := (mem_powersetCard.1 (mem_filter.1 hM).1).1
          have hMc : M.card = r := (mem_powersetCard.1 (mem_filter.1 hM).1).2
          have e1 : (4 * (t : ℝ)) ^ r * ∏ i ∈ M, x i = ∏ i ∈ M, p i := by
            simp only [hp]; rw [prod_mul_distrib, prod_const, hMc]
          rw [e1, ← prod_filter_mul_prod_filter_not M (fun i => i ∈ Lt)]
          have h2 : 1 ≤ ∏ i ∈ M.filter (fun i => i ∉ Lt), p i := by
            apply one_le_prod_of_one_le
            intro i hi
            rw [mem_filter] at hi
            have hiH : i ∈ H := by
              rcases mem_union.1 (hMsub hi.1) with h' | h'
              · exact h'
              · exact absurd h' hi.2
            have := hH i hiH
            simp only [hp]
            rw [div_le_iff₀ (by positivity)] at this
            linarith
          have h3 : 0 ≤ ∏ i ∈ M.filter (fun i => i ∈ Lt), p i :=
            prod_nonneg fun i hi => hp0 i (mem_filter.1 hi).2
          nlinarith
      _ = (4 * (t : ℝ)) ^ r * ∑ M ∈ missIn r G (H ∪ Lt), ∏ i ∈ M, x i := by rw [mul_sum]
      _ ≤ (4 * (t : ℝ)) ^ r * missW r G x := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_le_sum_of_subset_of_nonneg
          · intro M hM
            simp only [missIn, mem_filter, mem_powersetCard] at hM ⊢
            exact ⟨⟨subset_univ _, hM.1.2⟩, hM.2⟩
          · intro M _ _; exact prod_nonneg fun i _ => hx i
  have hEΨ : ∑ Q ∈ Lt.powerset, ωt Lt p Q * Ψ Q =
      (H.card : ℝ) - t + 1 + ∑ i ∈ Lt, p i -
        α / (t : ℝ) ^ (r - 2) * ∑ Q ∈ Lt.powerset, ωt Lt p Q * ((missIn r G (H ∪ Q)).card : ℝ) := by
    have : ∀ Q ∈ Lt.powerset, ωt Lt p Q * Ψ Q = ωt Lt p Q * ((H.card : ℝ) - t + 1) +
        ωt Lt p Q * (Q.card : ℝ) -
        α / (t : ℝ) ^ (r - 2) * (ωt Lt p Q * ((missIn r G (H ∪ Q)).card : ℝ)) := by
      intro Q _; simp only [hΨ]; ring
    rw [sum_congr rfl this, sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_ωt, one_mul,
      sum_ωt_card]
    simp only [mul_sum]
  have hpos : 0 < ∑ Q ∈ Lt.powerset, ωt Lt p Q * Ψ Q := by
    rw [hEΨ]
    have hsp : ∑ i ∈ Lt, p i = 4 * t * ∑ i ∈ Lt, x i := by simp only [hp]; rw [mul_sum]
    have h4 : α / (t : ℝ) ^ (r - 2) *
        ∑ Q ∈ Lt.powerset, ωt Lt p Q * ((missIn r G (H ∪ Q)).card : ℝ) ≤
        α * 4 ^ r * t ^ 2 * missW r G x := by
      calc _ ≤ α / (t : ℝ) ^ (r - 2) * ((4 * (t : ℝ)) ^ r * missW r G x) :=
            mul_le_mul_of_nonneg_left hEmiss (by positivity)
        _ = α * 4 ^ r * t ^ 2 * missW r G x := by
            have : (t : ℝ) ^ r = (t : ℝ) ^ (r - 2) * t ^ 2 := by
              rw [← pow_add]; congr 1; omega
            rw [mul_pow, this]; field_simp
    linarith
  obtain ⟨Q, hQ, hQge⟩ := exists_ge_sum_ωt Lt hp0 hp1 Ψ
  have hQL := mem_powerset.1 hQ
  have hΨQ : 0 < Ψ Q := lt_of_lt_of_le hpos hQge
  have hcardT : ((H ∪ Q).card : ℝ) = (H.card : ℝ) + Q.card := by
    rw [card_union_of_disjoint (disjoint_of_subset_right hQL hdisj)]; push_cast; ring
  refine ⟨H ∪ Q, ?_, ?_⟩
  · have hm0 : 0 ≤ α * ((missIn r G (H ∪ Q)).card : ℝ) / (t : ℝ) ^ (r - 2) := by positivity
    have : (t : ℝ) - 1 < ((H ∪ Q).card : ℝ) := by
      rw [hcardT]; simp only [hΨ] at hΨQ; linarith
    have : (t : ℝ) < ((H ∪ Q).card : ℝ) + 1 := by linarith
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  · simp only [hΨ] at hΨQ
    rw [← hcardT] at hΨQ
    have h1 : α * ((missIn r G (H ∪ Q)).card : ℝ) / (t : ℝ) ^ (r - 2) <
        ((H ∪ Q).card : ℝ) - t + 1 := by linarith
    rw [div_lt_iff₀ htr] at h1
    have e : 1 / α * (((H ∪ Q).card : ℝ) - t + 1) * (t : ℝ) ^ (r - 2) =
        ((((H ∪ Q).card : ℝ) - t + 1) * (t : ℝ) ^ (r - 2)) / α := by ring
    rw [e, le_div_iff₀ hα]
    linarith [mul_comm α ((missIn r G (H ∪ Q)).card : ℝ)]

/-- The case of few heavy vertices and little light mass: take `t` vertices. -/
theorem small_host_bound {r : ℕ} (hr : 3 ≤ r) {G : Finset (Finset V)} (hG : IsUniform r G)
    {x : V → ℝ} (hx : x ∈ simplex V) {t : ℕ} (ht : 0 < t) {H P : Finset V} (hdisj : Disjoint H P)
    (hT : (H ∪ P).card = t)
    (hH : ∀ i ∈ H, 1 / (4 * (t : ℝ)) ≤ x i) {μ : ℝ}
    (hP : ∀ i ∈ P, 1 - link r G i x ≤ μ) :
    ((missIn r G (H ∪ P)).card : ℝ) ≤ (4 * (t : ℝ)) ^ r * missW r G x +
      (P.card : ℝ) * ((4 * (t : ℝ)) ^ (r - 1) * μ) + (P.card : ℝ) ^ 2 * (t : ℝ) ^ (r - 2) := by
  classical
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  set X0 := missIn r G H with hX0
  set X1 := P.biUnion (fun i => (((H.powersetCard (r - 1)).filter
    (fun S => insert i S ∉ G)).image (insert i))) with hX1
  set X2 := (P ×ˢ P).biUnion (fun ij => ((H ∪ P).powersetCard r).filter
    (fun M => ij.1 ≠ ij.2 ∧ ij.1 ∈ M ∧ ij.2 ∈ M)) with hX2
  have hsub : missIn r G (H ∪ P) ⊆ X0 ∪ X1 ∪ X2 := by
    intro M hM
    simp only [missIn, mem_filter, mem_powersetCard] at hM
    obtain ⟨⟨hMsub, hMc⟩, hMG⟩ := hM
    by_cases h0 : ∀ i ∈ M, i ∉ P
    · apply mem_union_left; apply mem_union_left
      simp only [hX0, missIn, mem_filter, mem_powersetCard]
      refine ⟨⟨fun i hi => ?_, hMc⟩, hMG⟩
      rcases mem_union.1 (hMsub hi) with h | h
      · exact h
      · exact absurd h (h0 i hi)
    push Not at h0
    obtain ⟨i, hiM, hiP⟩ := h0
    by_cases h1 : ∀ j ∈ M.erase i, j ∉ P
    · apply mem_union_left; apply mem_union_right
      simp only [hX1, mem_biUnion, mem_image, mem_filter, mem_powersetCard]
      refine ⟨i, hiP, M.erase i, ⟨⟨fun j hj => ?_, ?_⟩, ?_⟩, insert_erase hiM⟩
      · rcases mem_union.1 (hMsub (mem_of_mem_erase hj)) with h | h
        · exact h
        · exact absurd h (h1 j hj)
      · rw [card_erase_of_mem hiM, hMc]
      · rw [insert_erase hiM]; exact hMG
    · push Not at h1
      obtain ⟨j, hjM, hjP⟩ := h1
      apply mem_union_right
      simp only [hX2, mem_biUnion, mem_product, mem_filter, mem_powersetCard]
      exact ⟨(i, j), ⟨hiP, hjP⟩, ⟨hMsub, hMc⟩, (ne_of_mem_erase hjM).symm, hiM,
        mem_of_mem_erase hjM⟩
  have hc0 : (X0.card : ℝ) ≤ (4 * (t : ℝ)) ^ r * missW r G x := by
    have hle : (X0.card : ℝ) * (1 / (4 * (t : ℝ))) ^ r ≤ ∑ M ∈ X0, ∏ i ∈ M, x i := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun M hM => ?_
      simp only [hX0, missIn, mem_filter, mem_powersetCard] at hM
      rw [← hM.1.2, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => by positivity) (fun i hi => hH i (hM.1.1 hi))
    have hle2 : ∑ M ∈ X0, ∏ i ∈ M, x i ≤ missW r G x := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro M hM
        simp only [hX0, missIn, mem_filter, mem_powersetCard] at hM ⊢
        exact ⟨⟨subset_univ _, hM.1.2⟩, hM.2⟩
      · intro M _ _; exact prod_nonneg fun i _ => hx.1 i
    have h4 : (0 : ℝ) < (4 * (t : ℝ)) ^ r := by positivity
    have e : (1 / (4 * (t : ℝ))) ^ r * (4 * (t : ℝ)) ^ r = 1 := by
      rw [← mul_pow]; field_simp; simp
    have := mul_le_mul_of_nonneg_right (hle.trans hle2) h4.le
    calc (X0.card : ℝ) = (X0.card : ℝ) * (1 / (4 * (t : ℝ))) ^ r * (4 * (t : ℝ)) ^ r := by
          rw [mul_assoc, e, mul_one]
      _ ≤ missW r G x * (4 * (t : ℝ)) ^ r := this
      _ = _ := by ring
  have hc1 : (X1.card : ℝ) ≤ (P.card : ℝ) * ((4 * (t : ℝ)) ^ (r - 1) * μ) := by
    have hcard := card_biUnion_le (s := P) (t := fun i => (((H.powersetCard (r - 1)).filter
      (fun S => insert i S ∉ G)).image (insert i)))
    have hper : ∀ i ∈ P, ((((H.powersetCard (r - 1)).filter
        (fun S => insert i S ∉ G)).image (insert i)).card : ℝ) ≤
        (4 * (t : ℝ)) ^ (r - 1) * μ := by
      intro i hi
      have hiH : i ∉ H := fun h => disjoint_left.1 hdisj h hi
      have hc := card_image_le (s := (H.powersetCard (r - 1)).filter (fun S => insert i S ∉ G))
        (f := insert i)
      have hmiss := link_add_miss_le hG i hx.1 hx.2
      have hxi : 0 ≤ x i := hx.1 i
      have hpow : (1 - x i) ^ (r - 1) ≤ 1 := pow_le_one₀ (by
        have : x i ≤ 1 := by rw [← hx.2]; exact single_le_sum (fun j _ => hx.1 j) (mem_univ i)
        linarith) (by linarith)
      set Y := (H.powersetCard (r - 1)).filter (fun S => insert i S ∉ G) with hY
      have hYsub : Y ⊆ (powersetCard (r - 1) (univ : Finset V)).filter
          (fun S => i ∉ S ∧ insert i S ∉ G) := by
        intro S hS
        simp only [hY, mem_filter, mem_powersetCard] at hS ⊢
        exact ⟨⟨subset_univ _, hS.1.2⟩, fun h => hiH (hS.1.1 h), hS.2⟩
      have hYw : (Y.card : ℝ) * (1 / (4 * (t : ℝ))) ^ (r - 1) ≤ ∑ S ∈ Y, ∏ k ∈ S, x k := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun S hS => ?_
        simp only [hY, mem_filter, mem_powersetCard] at hS
        rw [← hS.1.2, ← prod_const]
        exact prod_le_prod₀ (fun _ _ => by positivity) (fun k hk => hH k (hS.1.1 hk))
      have hYw2 : ∑ S ∈ Y, ∏ k ∈ S, x k ≤ ∑ S ∈ (powersetCard (r - 1) (univ : Finset V)).filter
          (fun S => i ∉ S ∧ insert i S ∉ G), ∏ k ∈ S, x k :=
        sum_le_sum_of_subset_of_nonneg hYsub (fun S _ _ => prod_nonneg fun k _ => hx.1 k)
      have hfac : (1 : ℝ) ≤ ((r - 1).factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
      have hS0 : 0 ≤ ∑ S ∈ (powersetCard (r - 1) (univ : Finset V)).filter
          (fun S => i ∉ S ∧ insert i S ∉ G), ∏ k ∈ S, x k :=
        sum_nonneg fun S _ => prod_nonneg fun k _ => hx.1 k
      have hbound : ∑ S ∈ (powersetCard (r - 1) (univ : Finset V)).filter
          (fun S => i ∉ S ∧ insert i S ∉ G), ∏ k ∈ S, x k ≤ μ := by
        have := hP i hi
        nlinarith
      have h4 : (0 : ℝ) < (4 * (t : ℝ)) ^ (r - 1) := by positivity
      have e : (1 / (4 * (t : ℝ))) ^ (r - 1) * (4 * (t : ℝ)) ^ (r - 1) = 1 := by
        rw [← mul_pow]; field_simp; simp
      have hYc : (Y.card : ℝ) ≤ (4 * (t : ℝ)) ^ (r - 1) * μ := by
        have := mul_le_mul_of_nonneg_right ((hYw.trans hYw2).trans hbound) h4.le
        calc (Y.card : ℝ) = (Y.card : ℝ) * (1 / (4 * (t : ℝ))) ^ (r - 1) * (4 * (t : ℝ)) ^ (r - 1) := by
              rw [mul_assoc, e, mul_one]
          _ ≤ μ * (4 * (t : ℝ)) ^ (r - 1) := this
          _ = _ := by ring
      exact le_trans (by exact_mod_cast hc) hYc
    calc (X1.card : ℝ) ≤ ∑ i ∈ P, ((((H.powersetCard (r - 1)).filter
          (fun S => insert i S ∉ G)).image (insert i)).card : ℝ) := by exact_mod_cast hcard
      _ ≤ ∑ i ∈ P, (4 * (t : ℝ)) ^ (r - 1) * μ := sum_le_sum hper
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hc2 : (X2.card : ℝ) ≤ (P.card : ℝ) ^ 2 * (t : ℝ) ^ (r - 2) := by
    have hcard := card_biUnion_le (s := P ×ˢ P) (t := fun ij => ((H ∪ P).powersetCard r).filter
      (fun M => ij.1 ≠ ij.2 ∧ ij.1 ∈ M ∧ ij.2 ∈ M))
    have hper : ∀ ij ∈ P ×ˢ P, (((H ∪ P).powersetCard r).filter
        (fun M => ij.1 ≠ ij.2 ∧ ij.1 ∈ M ∧ ij.2 ∈ M)).card ≤ t ^ (r - 2) := by
      intro ij _
      calc _ ≤ ((H ∪ P).powersetCard (r - 2)).card := by
            apply card_le_card_of_injOn (fun M => (M.erase ij.1).erase ij.2)
            · intro M hM
              simp only [coe_filter, mem_powersetCard] at hM
              simp only [mem_coe, mem_powersetCard]
              refine ⟨(erase_subset _ _).trans ((erase_subset _ _).trans hM.1.1), ?_⟩
              rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hM.2.1, hM.2.2.2⟩),
                card_erase_of_mem hM.2.2.1, hM.1.2]
              omega
            · intro M hM N hN hMN
              simp only [coe_filter, mem_powersetCard] at hM hN
              have hM' := insert_erase hM.2.2.1
              have hM'' := insert_erase (mem_erase.2 ⟨Ne.symm hM.2.1, hM.2.2.2⟩)
              have hN' := insert_erase hN.2.2.1
              have hN'' := insert_erase (mem_erase.2 ⟨Ne.symm hN.2.1, hN.2.2.2⟩)
              simp only at hMN
              rw [← hM', ← hM'', hMN, hN'', hN']
        _ = t.choose (r - 2) := by rw [card_powersetCard, hT]
        _ ≤ t ^ (r - 2) := Nat.choose_le_pow _ _
    have h1 : X2.card ≤ (P ×ˢ P).card * t ^ (r - 2) := by
      calc X2.card ≤ ∑ ij ∈ P ×ˢ P, (((H ∪ P).powersetCard r).filter
            (fun M => ij.1 ≠ ij.2 ∧ ij.1 ∈ M ∧ ij.2 ∈ M)).card := hcard
        _ ≤ ∑ ij ∈ P ×ˢ P, t ^ (r - 2) := sum_le_sum hper
        _ = _ := by rw [sum_const, smul_eq_mul]
    rw [card_product] at h1
    calc (X2.card : ℝ) ≤ ((P.card * P.card * t ^ (r - 2) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = _ := by push_cast; ring
  calc ((missIn r G (H ∪ P)).card : ℝ) ≤ ((X0 ∪ X1 ∪ X2).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ (X0.card : ℝ) + X1.card + X2.card := by
        have := card_union_le (X0 ∪ X1) X2
        have := card_union_le X0 X1
        exact_mod_cast (by omega : (X0 ∪ X1 ∪ X2).card ≤ X0.card + X1.card + X2.card)
    _ ≤ _ := by linarith

end

theorem arith_caseA {a t w b C Y : ℝ} (hb : 0 < b) (hC : 0 < C)
    (hY : Y ≤ b * (a - t) + 2 * b * w + C) (hat : t ≤ a) (hw : 0 ≤ w) :
    0 < a + 4 * w - t + 1 - Y / (2 * b + 2 * C) := by
  have hD : 0 < 2 * b + 2 * C := by positivity
  have h1 : Y / (2 * b + 2 * C) ≤ (b * (a - t) + 2 * b * w + C) / (2 * b + 2 * C) :=
    div_le_div_of_nonneg_right hY hD.le
  have h2 : (b * (a - t) + 2 * b * w + C) / (2 * b + 2 * C) ≤ (a - t) / 2 + w + 1 / 2 := by
    rw [div_le_iff₀ hD]
    nlinarith [mul_nonneg hC.le (sub_nonneg.2 hat), mul_nonneg hC.le hw]
  nlinarith

theorem arith_caseB {a t w b C Y : ℝ} (hb : 0 < b) (hC : 0 < C)
    (hY : Y ≤ b * (a - t) + 2 * b * w + C) (h3 : t - a ≤ 2 * w + C / b) (hwC : C / b < w)
    (hw : 0 ≤ w) :
    0 < a + 4 * w - t + 1 - Y / (2 * b + 2 * C) := by
  rcases le_or_gt t a with hat | hat
  · exact arith_caseA hb hC hY hat hw
  have hD : 0 < 2 * b + 2 * C := by positivity
  have h1 : Y / (2 * b + 2 * C) ≤ (b * (a - t) + 2 * b * w + C) / (2 * b + 2 * C) :=
    div_le_div_of_nonneg_right hY hD.le
  have h2 : (b * (a - t) + 2 * b * w + C) / (2 * b + 2 * C) ≤ w + 1 / 2 := by
    rw [div_le_iff₀ hD]
    have : b * (a - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le (by linarith)
    nlinarith [mul_nonneg hC.le hw]
  linarith

/-- Extraction lemma: a weighting whose links are all at least `d_{t-1}` yields a host set
`T` of at least `t` vertices with `O((|T|-t+1) t^{r-2})` missing edges. -/
theorem extraction {r : ℕ} (hr : 3 ≤ r) : ∃ A : ℝ, 0 < A ∧ ∀ t : ℕ, r + 2 ≤ t →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Finset (Finset V)) (x : V → ℝ),
      IsUniform r G → x ∈ simplex V → t ≤ (univ.filter (fun i => 0 < x i)).card →
      (∀ i, 0 < x i → dval r (t - 1) ≤ link r G i x) →
      ∃ T : Finset V, t ≤ T.card ∧
        ((missIn r G T).card : ℝ) ≤ A * ((T.card : ℝ) - t + 1) * (t : ℝ) ^ (r - 2) := by
  set b : ℝ := (r : ℝ) * (r - 1) / 2 with hb
  set C₂ : ℝ := 2 * b + 4 * (r : ℝ) ^ 4 * b ^ 2 with hC₂
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hbpos : 0 < b := by rw [hb]; nlinarith
  have hC₂pos : 0 < C₂ := by rw [hC₂]; positivity
  set α : ℝ := (r.factorial : ℝ) / (4 ^ r * (2 * b + 2 * C₂)) with hα
  have hαpos : 0 < α := by rw [hα]; positivity
  set P₀ : ℝ := 3 * C₂ / b with hP₀
  set A₂ : ℝ := 4 ^ r * 3 * C₂ + P₀ * (2 * b * 4 ^ (r - 1)) + P₀ ^ 2 with hA₂
  have hA₂pos : 0 < A₂ := by rw [hA₂, hP₀]; positivity
  refine ⟨max (1 / α) A₂, lt_max_of_lt_right hA₂pos, ?_⟩
  intro t ht V _ _ G x hG hx hsupp hlink
  obtain ⟨hxμ, hμb', hstar⟩ := analytic_bounds hr ht hG hx hlink
  rw [← hb, ← hC₂] at hstar
  rw [← hb] at hμb'
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have htr : (r : ℝ) + 2 ≤ t := by exact_mod_cast ht
  set θ : ℝ := 1 / (4 * t) with hθ
  have hθpos : 0 < θ := by rw [hθ]; positivity
  set H := univ.filter (fun i => θ ≤ x i) with hH
  set Lt := univ.filter (fun i => 0 < x i ∧ x i < θ) with hLt
  set a : ℝ := (H.card : ℝ) with ha
  set z : ℝ := ∑ i ∈ Lt, x i with hz
  set S2 : ℝ := ∑ i, x i ^ 2 with hS2
  set R : ℝ := (r.factorial : ℝ) * missW r G x with hRdef
  have hdisj : Disjoint H Lt := by
    rw [disjoint_left]; intro i hi hi'
    rw [hH, mem_filter] at hi; rw [hLt, mem_filter] at hi'
    linarith [hi.2, hi'.2.2]
  have hsuppeq : univ.filter (fun i => 0 < x i) = H ∪ Lt := by
    ext i
    simp only [hH, hLt, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro h; by_cases h2 : θ ≤ x i
      · exact Or.inl h2
      · exact Or.inr ⟨h, lt_of_not_ge h2⟩
    · rintro (h | h)
      · linarith
      · exact h.1
  have hHz : ∑ i ∈ H, x i + z = 1 := by
    rw [hz, ← sum_union hdisj, ← hsuppeq, ← hx.2]
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp only [mem_filter, mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hx.1 i)
  have hz0 : 0 ≤ z := sum_nonneg fun i _ => hx.1 i
  have hR0 : 0 ≤ R := mul_nonneg (by positivity) (missW_nonneg r G hx.1)
  have hS2H : ∑ i ∈ H, x i ^ 2 ≤ S2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
  have hcs := cs_heavy H x
  rw [← ha] at hcs
  have hS20 : 0 ≤ S2 := sum_nonneg fun i _ => sq_nonneg _
  have hlow : 2 * t * (1 - z) - a ≤ (t : ℝ) ^ 2 * S2 := by
    rcases Nat.eq_zero_or_pos H.card with h0 | h0
    · have hHe : H = ∅ := card_eq_zero.1 h0
      rw [hHe, sum_empty] at hHz
      have hz1 : z = 1 := by linarith
      have ha0 : a = 0 := by rw [ha, h0]; simp
      rw [hz1, ha0]
      have : (0 : ℝ) ≤ (t : ℝ) ^ 2 * S2 := mul_nonneg (by positivity) hS20
      linarith
    · have ha0 : 0 < a := by rw [ha]; exact_mod_cast h0
      have e : ∑ i ∈ H, x i = 1 - z := by linarith
      have h1 : (1 - z) ^ 2 ≤ a * S2 := by
        rw [← e]; exact hcs.trans (mul_le_mul_of_nonneg_left hS2H ha0.le)
      have h2 : a * (2 * t * (1 - z) - a) ≤ a * ((t : ℝ) ^ 2 * S2) := by
        have h3 : (t : ℝ) ^ 2 * (1 - z) ^ 2 ≤ (t : ℝ) ^ 2 * (a * S2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h4 := sq_nonneg ((t : ℝ) * (1 - z) - a)
        have e1 : a * (2 * t * (1 - z) - a) = (t : ℝ) ^ 2 * (1 - z) ^ 2 - ((t : ℝ) * (1 - z) - a) ^ 2 := by ring
        have e2 : a * ((t : ℝ) ^ 2 * S2) = (t : ℝ) ^ 2 * (a * S2) := by ring
        linarith
      exact le_of_mul_le_mul_left h2 ha0
  have h2star : (t : ℝ) ^ 2 * R ≤ b * (a - t) + 2 * b * (t * z) + C₂ := by
    have h1 := mul_le_mul_of_nonneg_left hlow hbpos.le
    have e1 : b * (2 * t * (1 - z) - a) = 2 * b * t - 2 * b * (t * z) - b * a := by ring
    have e2 : b * ((t : ℝ) ^ 2 * S2) = b * t ^ 2 * S2 := by ring
    have e3 : b * (a - t) = b * a - b * t := by ring
    linarith
  have h3star : (t : ℝ) - a ≤ 2 * (t * z) + C₂ / b := by
    have h1 : b * ((t : ℝ) - a) ≤ b * (2 * (t * z) + C₂ / b) := by
      have hR2 : 0 ≤ (t : ℝ) ^ 2 * R := mul_nonneg (by positivity) hR0
      have e1 : b * (2 * (t * z) + C₂ / b) = 2 * b * (t * z) + C₂ := by field_simp
      have e3 : b * ((t : ℝ) - a) = -(b * (a - t)) := by ring
      linarith
    exact le_of_mul_le_mul_left h1 hbpos
  have hw0 : 0 ≤ (t : ℝ) * z := mul_nonneg htpos.le hz0
  have hpow : ∀ k : ℕ, 2 ≤ k → (t : ℝ) ^ k = (t : ℝ) ^ (k - 2) * t ^ 2 := by
    intro k hk; rw [← pow_add]; congr 1; omega
  have htr2 : (0 : ℝ) < (t : ℝ) ^ (r - 2) := by positivity
  set D : ℝ := 2 * b + 2 * C₂ with hD
  have hDpos : 0 < D := by rw [hD]; positivity
  have hfac1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hmW0 : 0 ≤ missW r G x := missW_nonneg r G hx.1
  by_cases hcase : (t : ℝ) ≤ a ∨ C₂ / b < t * z
  · have hE : 0 < (H.card : ℝ) + 4 * t * (∑ i ∈ Lt, x i) - t + 1 - α * 4 ^ r * t ^ 2 * missW r G x := by
      have eα : α * 4 ^ r * (t : ℝ) ^ 2 * missW r G x = (t : ℝ) ^ 2 * R / D := by
        rw [hα, hRdef, hD]; field_simp
      rw [eα, ← ha, ← hz, hD]
      have e4 : (a : ℝ) + 4 * t * z - t + 1 = a + 4 * (t * z) - t + 1 := by ring
      rw [e4]
      rcases hcase with hc | hc
      · exact arith_caseA hbpos hC₂pos h2star hc hw0
      · exact arith_caseB hbpos hC₂pos h2star h3star hc hw0
    obtain ⟨T, hT1, hT2⟩ := sample_host (by omega) G hx.1 hdisj (by omega)
      (fun i hi => (mem_filter.1 hi).2) (fun i hi => (mem_filter.1 hi).2.2) hαpos hE
    refine ⟨T, hT1, hT2.trans ?_⟩
    have hT0 : (0 : ℝ) ≤ (T.card : ℝ) - t + 1 := by
      have : (t : ℝ) ≤ T.card := by exact_mod_cast hT1
      linarith
    gcongr
    exact le_max_left _ _
  · push Not at hcase
    obtain ⟨hat, hwz⟩ := hcase
    have hHt : H.card < t := by
      have : (H.card : ℝ) < t := hat
      exact_mod_cast this
    have hLcard : t - H.card ≤ Lt.card := by
      have := hsupp
      rw [hsuppeq, card_union_of_disjoint hdisj] at this
      omega
    obtain ⟨P, hPL, hPc⟩ := exists_subset_card_eq hLcard
    have hdisjP : Disjoint H P := disjoint_of_subset_right hPL hdisj
    have hTc : (H ∪ P).card = t := by rw [card_union_of_disjoint hdisjP, hPc]; omega
    have hbnd := small_host_bound hr hG hx (by omega) hdisjP hTc
      (fun i hi => (mem_filter.1 hi).2) (μ := 1 - dval r (t - 1)) (fun i hi => by
        have hpos : 0 < x i := (mem_filter.1 (hPL hi)).2.1
        linarith [hlink i hpos])
    refine ⟨H ∪ P, hTc.ge, ?_⟩
    rw [hTc]
    have hP0 : (P.card : ℝ) ≤ P₀ := by
      have : (P.card : ℝ) = t - a := by rw [hPc, ha, Nat.cast_sub hHt.le]
      rw [this, hP₀]
      have : C₂ / b + 2 * (C₂ / b) = 3 * C₂ / b := by ring
      linarith
    have hPc0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    have hμ0 : 0 ≤ 1 - dval r (t - 1) := by linarith [dval_le_one (r := r) (by omega : 0 < t - 1)]
    have htμ : (t : ℝ) * (1 - dval r (t - 1)) ≤ 2 * b := by
      have : 1 - dval r (t - 1) ≤ b := by
        have h1 : (1 : ℝ) ≤ (t : ℝ) - 1 := by linarith
        have := mul_le_mul_of_nonneg_right h1 hμ0
        linarith
      linarith
    have hm1 : (4 * (t : ℝ)) ^ r * missW r G x ≤ (t : ℝ) ^ (r - 2) * (4 ^ r * (3 * C₂)) := by
      have h1 : (t : ℝ) ^ 2 * missW r G x ≤ 3 * C₂ := by
        have h2 : (t : ℝ) ^ 2 * missW r G x ≤ (t : ℝ) ^ 2 * R := by
          rw [hRdef]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := mul_le_mul_of_nonneg_right hfac1 hmW0
          linarith
        have h3 : b * (a - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hbpos.le (by linarith)
        have h4 : 2 * b * (t * z) ≤ 2 * C₂ := by
          have := (le_div_iff₀ hbpos).1 hwz
          linarith [mul_comm (t * z) b]
        linarith
      rw [mul_pow, hpow r (by omega)]
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 4 ^ r * (t : ℝ) ^ (r - 2))
      have e1 : 4 ^ r * ((t : ℝ) ^ (r - 2) * t ^ 2) * missW r G x =
          4 ^ r * (t : ℝ) ^ (r - 2) * ((t : ℝ) ^ 2 * missW r G x) := by ring
      have e2 : (t : ℝ) ^ (r - 2) * (4 ^ r * (3 * C₂)) = 4 ^ r * (t : ℝ) ^ (r - 2) * (3 * C₂) := by ring
      rw [e1, e2]; exact this
    have hm2 : (P.card : ℝ) * ((4 * (t : ℝ)) ^ (r - 1) * (1 - dval r (t - 1))) ≤
        (t : ℝ) ^ (r - 2) * (P₀ * (2 * b * 4 ^ (r - 1))) := by
      have e : (4 * (t : ℝ)) ^ (r - 1) * (1 - dval r (t - 1)) =
          4 ^ (r - 1) * (t : ℝ) ^ (r - 2) * ((t : ℝ) * (1 - dval r (t - 1))) := by
        rw [mul_pow, show r - 1 = (r - 2) + 1 by omega, pow_succ, pow_succ]; ring
      rw [e]
      have h1 : 4 ^ (r - 1) * (t : ℝ) ^ (r - 2) * ((t : ℝ) * (1 - dval r (t - 1))) ≤
          4 ^ (r - 1) * (t : ℝ) ^ (r - 2) * (2 * b) :=
        mul_le_mul_of_nonneg_left htμ (by positivity)
      have h2 : 0 ≤ 4 ^ (r - 1) * (t : ℝ) ^ (r - 2) * ((t : ℝ) * (1 - dval r (t - 1))) := by
        positivity
      calc (P.card : ℝ) * (4 ^ (r - 1) * (t : ℝ) ^ (r - 2) * ((t : ℝ) * (1 - dval r (t - 1))))
          ≤ P₀ * (4 ^ (r - 1) * (t : ℝ) ^ (r - 2) * (2 * b)) := by
            apply mul_le_mul hP0 h1 h2 (by rw [hP₀]; positivity)
        _ = _ := by ring
    have hm3 : (P.card : ℝ) ^ 2 * (t : ℝ) ^ (r - 2) ≤ (t : ℝ) ^ (r - 2) * P₀ ^ 2 := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ htr2.le
      exact pow_le_pow_left₀ hPc0 hP0 2
    have hfinal : ((missIn r G (H ∪ P)).card : ℝ) ≤ A₂ * (t : ℝ) ^ (r - 2) := by
      have e : A₂ * (t : ℝ) ^ (r - 2) = (t : ℝ) ^ (r - 2) * (4 ^ r * (3 * C₂)) +
          (t : ℝ) ^ (r - 2) * (P₀ * (2 * b * 4 ^ (r - 1))) + (t : ℝ) ^ (r - 2) * P₀ ^ 2 := by
        rw [hA₂]; ring
      rw [e]; linarith
    calc ((missIn r G (H ∪ P)).card : ℝ) ≤ A₂ * (t : ℝ) ^ (r - 2) := hfinal
      _ ≤ max (1 / α) A₂ * ((t : ℝ) - t + 1) * (t : ℝ) ^ (r - 2) := by
          rw [sub_self, zero_add, mul_one]
          gcongr
          exact le_max_right _ _

end YanPengSparsePerfection
