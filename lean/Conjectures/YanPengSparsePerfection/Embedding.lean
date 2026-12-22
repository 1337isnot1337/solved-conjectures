import Conjectures.YanPengSparsePerfection.Finish
import Conjectures.YanPengSparsePerfection.Extraction

/-!
# The embedding lemma with explicit asymptotic hypotheses
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengSparsePerfection

/-- The embedding lemma in the form used by the link criterion: a host with few missing
`r`-sets relative to its number of spare vertices contains every sparse pattern. -/
theorem embed_main {r : ℕ} (hr : 3 ≤ r) {A : ℝ} (hA : 0 < A) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℕ, 4 * r ≤ t →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Finset (Finset V)) (T : Finset V)
        (F : Finset (Finset (Fin t))), IsUniform r F → t ≤ T.card →
        ((missIn r G T).card : ℝ) ≤ A * ((T.card : ℝ) - t + 1) * (t : ℝ) ^ (r - 2) →
        (F.card : ℝ) ^ (r - 1) ≤ c₀ ^ (r - 1) * (t : ℝ) ^ r →
        (F.card : ℝ) ≤ δ * (t : ℝ) ^ 2 → Embeds F G := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (r : ℝ) ^ r * 2 ^ r := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 2 * (8 * r : ℝ) ^ r * c := ⟨_, rfl⟩
  have h8r1 : (1 : ℝ) ≤ (8 * r : ℝ) ^ r := one_le_pow₀ (by linarith)
  have hβc : c ≤ β := by rw [hβ]; nlinarith
  obtain ⟨β', hβ'⟩ : ∃ b : ℝ, b = β + c := ⟨_, rfl⟩
  have hβ'0 : 0 < β' := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 16 * (A ^ r + 1) := ⟨_, rfl⟩
  have hAr : 0 < A ^ r := by positivity
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 1 / (8 * r * β' * X) := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by rw [hc₀]; have : 0 < X := by linarith
                           positivity
  obtain ⟨Dn, hDn⟩ : ∃ D : ℝ, D = 8 * (4 * r ^ 2 + 1) * β' * A + 2 * c * A := ⟨_, rfl⟩
  have hDn0 : 0 < Dn := by rw [hDn]; positivity
  refine ⟨c₀, hc₀0, 1 / Dn, by positivity, ?_⟩
  intro t ht V _ _ G T F hF htT hmiss hm1 hm2
  -- notation
  obtain ⟨N, hN⟩ : ∃ N, N = T.card := ⟨_, rfl⟩
  rw [← hN] at htT hmiss
  obtain ⟨Miss, hMissd⟩ : ∃ M, M = missIn r G T := ⟨_, rfl⟩
  rw [← hMissd] at hmiss
  have hM : ∀ M ∈ Miss, M ⊆ T ∧ M.card = r := by
    intro M hM'
    rw [hMissd] at hM'
    exact mem_powersetCard.1 (mem_filter.1 hM').1
  have hMiss : ∀ M, M ⊆ T → M.card = r → M ∉ G → M ∈ Miss := by
    intro M h1 h2 h3
    rw [hMissd]
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨h1, h2⟩, h3⟩
  have htpos : 0 < t := by omega
  have hNpos : 0 < N := by omega
  have htR : (0 : ℝ) < t := by exact_mod_cast htpos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have htN : (t : ℝ) ≤ N := by exact_mod_cast htT
  obtain ⟨y₀, hy₀⟩ : T.Nonempty := by rw [← card_pos, ← hN]; exact hNpos
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = qv r N Miss ∅ := ⟨_, rfl⟩
  have hρe : ρ = Miss.card / (N : ℝ) ^ r := by
    rw [hρ]; unfold qv cnt
    rw [filter_true_of_mem (fun M _ => empty_subset M), card_empty, Nat.sub_zero]
  have hρ0 : 0 ≤ ρ := by rw [hρe]; positivity
  have hNr : (0 : ℝ) < (N : ℝ) ^ r := by positivity
  have hpowt : (t : ℝ) ^ r = (t : ℝ) ^ (r - 2) * t ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hpowN : (N : ℝ) ^ r = (N : ℝ) ^ (r - 2) * N ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have htr2 : (t : ℝ) ^ (r - 2) ≤ (N : ℝ) ^ (r - 2) := pow_le_pow_left₀ htR.le htN _
  have hD1 : (0 : ℝ) ≤ (N : ℝ) - t + 1 := by linarith
  have hDN : (N : ℝ) - t + 1 ≤ N := by have : (1 : ℝ) ≤ t := by exact_mod_cast htpos
                                       linarith
  have hmc0 : (0 : ℝ) ≤ Miss.card := by positivity
  -- three bounds on ρ
  have hρ1 : ρ * t ^ 2 ≤ A * ((N : ℝ) - t + 1) := by
    rw [hρe, div_mul_eq_mul_div, div_le_iff₀ hNr]
    calc (Miss.card : ℝ) * t ^ 2 ≤ A * ((N : ℝ) - t + 1) * (t : ℝ) ^ (r - 2) * t ^ 2 :=
          mul_le_mul_of_nonneg_right hmiss (by positivity)
      _ = A * ((N : ℝ) - t + 1) * (t : ℝ) ^ r := by rw [hpowt]; ring
      _ ≤ A * ((N : ℝ) - t + 1) * (N : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htR.le htN _) (by positivity)
  have hρ2 : ρ * N ≤ A := by
    rw [hρe, div_mul_eq_mul_div, div_le_iff₀ hNr]
    calc (Miss.card : ℝ) * N ≤ A * ((N : ℝ) - t + 1) * (t : ℝ) ^ (r - 2) * N :=
          mul_le_mul_of_nonneg_right hmiss hNR.le
      _ ≤ A * N * (N : ℝ) ^ (r - 2) * N := by
          apply mul_le_mul_of_nonneg_right _ hNR.le
          apply mul_le_mul (mul_le_mul_of_nonneg_left hDN hA.le) htr2 (by positivity)
            (by positivity)
      _ = A * (N : ℝ) ^ r := by rw [hpowN]; ring
  have hρ3 : ρ * t ≤ A := by
    have : ρ * t ≤ ρ * N := mul_le_mul_of_nonneg_left htN hρ0
    linarith
  -- small cases by the union bound
  by_cases hsmall : (F.card : ℝ) * r ^ r * 2 ^ r * qv r N Miss ∅ < 1
  · exact finish_union (by omega) hM hMiss hN.symm hNpos hF (by omega)
      (by rw [Fintype.card_fin]; exact htT) hsmall y₀
  push Not at hsmall
  rw [← hρ] at hsmall
  have hmcρ : 1 ≤ c * (F.card * ρ) := by rw [hc]; linarith
  have hm0 : (0 : ℝ) ≤ F.card := by positivity
  -- the clique size
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈β * (F.card * ρ)⌉₊ := ⟨_, rfl⟩
  have hKlo : β * (F.card * ρ) ≤ K := by rw [hK]; exact Nat.le_ceil _
  have hβ0 : 0 ≤ β := by linarith
  have hx0 : (0 : ℝ) ≤ F.card * ρ := mul_nonneg hm0 hρ0
  have hβx : c * (F.card * ρ) ≤ β * (F.card * ρ) := mul_le_mul_of_nonneg_right hβc hx0
  have hKhi : (K : ℝ) ≤ β' * (F.card * ρ) := by
    have := Nat.ceil_lt_add_one (mul_nonneg hβ0 hx0)
    rw [← hK] at this
    have e : β' * (F.card * ρ) = β * (F.card * ρ) + c * (F.card * ρ) := by rw [hβ']; ring
    linarith
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  -- t ρ * δ-bounds
  have p1 : 0 < c * A := by positivity
  have p2 : 0 ≤ (r : ℝ) ^ 2 * β' * A := by positivity
  have p3 : 0 ≤ β' * A := by positivity
  have hδ1 : (4 * r ^ 2 + 1) * β' * A * (1 / Dn) ≤ 1 / 8 := by
    rw [mul_one_div, div_le_iff₀ hDn0, hDn]; linarith
  have hδ2 : 8 * r ^ 2 * β' * A * (1 / Dn) ≤ 1 := by
    rw [mul_one_div, div_le_iff₀ hDn0, hDn]; linarith
  have hδ3 : c * A * (1 / Dn) < 1 := by
    rw [mul_one_div, div_lt_iff₀ hDn0, hDn]; linarith
  have hmρ : F.card * ρ ≤ 1 / Dn * A * ((N : ℝ) - t + 1) := by
    calc (F.card : ℝ) * ρ ≤ 1 / Dn * (t : ℝ) ^ 2 * ρ := mul_le_mul_of_nonneg_right hm2 hρ0
      _ = 1 / Dn * (ρ * t ^ 2) := by ring
      _ ≤ 1 / Dn * (A * ((N : ℝ) - t + 1)) := mul_le_mul_of_nonneg_left hρ1 (by positivity)
      _ = _ := by ring
  have hmρ' : F.card * ρ ≤ 1 / Dn * A * N := by
    calc (F.card : ℝ) * ρ ≤ 1 / Dn * (t : ℝ) ^ 2 * ρ := mul_le_mul_of_nonneg_right hm2 hρ0
      _ ≤ 1 / Dn * (N : ℝ) ^ 2 * ρ := by
          apply mul_le_mul_of_nonneg_right _ hρ0
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htR.le htN 2) (by positivity)
      _ = 1 / Dn * N * (ρ * N) := by ring
      _ ≤ 1 / Dn * N * A := mul_le_mul_of_nonneg_left hρ2 (by positivity)
      _ = _ := by ring
  -- there are spare vertices
  have hspare : (t : ℝ) + 1 ≤ N := by
    by_contra hlt
    push Not at hlt
    have hNt : (N : ℝ) - t + 1 < 2 := by linarith
    have : c * (F.card * ρ) < 1 := by
      calc c * (F.card * ρ) ≤ c * (1 / Dn * A * ((N : ℝ) - t + 1)) :=
            mul_le_mul_of_nonneg_left hmρ hc0.le
        _ = c * A * (1 / Dn) * ((N : ℝ) - t + 1) := by ring
        _ ≤ c * A * (1 / Dn) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have : N ≤ t := by
              have : (N : ℝ) < t + 1 := by linarith
              have : N < t + 1 := by exact_mod_cast this
              omega
            have : (N : ℝ) ≤ t := by exact_mod_cast this
            linarith
        _ < 1 := by linarith
    linarith
  have hK4 : 4 * r ^ 2 * K + Fintype.card (Fin t) ≤ N := by
    rw [Fintype.card_fin]
    have : (4 * r ^ 2 * K : ℝ) ≤ N - t := by
      calc (4 * r ^ 2 * K : ℝ) ≤ 4 * r ^ 2 * (β' * (F.card * ρ)) :=
            mul_le_mul_of_nonneg_left hKhi (by positivity)
        _ ≤ 4 * r ^ 2 * (β' * (1 / Dn * A * ((N : ℝ) - t + 1))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hmρ hβ'0.le
        _ = (8 * r ^ 2 * β' * A * (1 / Dn)) * (((N : ℝ) - t + 1) / 2) := by ring
        _ ≤ 1 * (((N : ℝ) - t + 1) / 2) := mul_le_mul_of_nonneg_right hδ2 (by positivity)
        _ ≤ N - t := by linarith
    have : (4 * r ^ 2 * K + t : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have h1 : ((4 * r ^ 2 + 1) * K : ℝ) ≤ N / 8 := by
      calc ((4 * r ^ 2 + 1) * K : ℝ) ≤ (4 * r ^ 2 + 1) * (β' * (F.card * ρ)) :=
            mul_le_mul_of_nonneg_left hKhi (by positivity)
        _ ≤ (4 * r ^ 2 + 1) * (β' * (1 / Dn * A * N)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hmρ' hβ'0.le
        _ = ((4 * r ^ 2 + 1) * β' * A * (1 / Dn)) * N := by ring
        _ ≤ 1 / 8 * N := mul_le_mul_of_nonneg_right hδ1 hNR.le
        _ = N / 8 := by ring
  have hK3 : ((4 * r ^ 2 + 1) * K + r : ℝ) ≤ N / 2 := by
    have h2 : (4 * r : ℝ) ≤ N := by
      have : 4 * r ≤ N := by omega
      exact_mod_cast this
    linarith
  have h8K : 8 * K ≤ N := by
    have : (8 * K : ℝ) ≤ N := by
      have hK0 : (0 : ℝ) ≤ K := by positivity
      have h9 : (3 : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hr3 2
      have h8 : (8 : ℝ) ≤ 4 * r ^ 2 + 1 := by linarith
      have := mul_le_mul_of_nonneg_right h8 hK0
      linarith
    exact_mod_cast this
  have hQ0 : (8 * r * K : ℝ) ^ (r - 1) * qv r N Miss ∅ ≤ 1 / 16 := by
    rw [← hρ]
    have hK8 : (8 * r * K : ℝ) ≤ 8 * r * β' * (F.card * ρ) := by
      have := mul_le_mul_of_nonneg_left hKhi (by positivity : (0 : ℝ) ≤ 8 * r)
      linarith
    have hpow1 : (t : ℝ) ^ r = (t : ℝ) ^ (r - 1) * t := by
      rw [← pow_succ]; congr 1; omega
    have hρpow : ρ ^ (r - 1) * ρ = ρ ^ r := by
      rw [← pow_succ]; congr 1; omega
    have hApow : A ^ (r - 1) * A = A ^ r := by
      rw [← pow_succ]; congr 1; omega
    have e1 : 8 * r * β' * c₀ = 1 / X := by
      rw [hc₀]; have : 0 < X := by linarith
      field_simp
    calc (8 * r * K : ℝ) ^ (r - 1) * ρ ≤ (8 * r * β' * (F.card * ρ)) ^ (r - 1) * ρ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK8 _) hρ0
      _ = (8 * r * β') ^ (r - 1) * (F.card : ℝ) ^ (r - 1) * (ρ ^ (r - 1) * ρ) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ (8 * r * β') ^ (r - 1) * (c₀ ^ (r - 1) * (t : ℝ) ^ r) * (ρ ^ (r - 1) * ρ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ = (8 * r * β' * c₀) ^ (r - 1) * ((ρ * t) ^ (r - 1) * (ρ * t)) := by
          rw [hpow1, mul_pow, mul_pow, mul_pow]; ring
      _ ≤ (8 * r * β' * c₀) ^ (r - 1) * (A ^ (r - 1) * A) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) hρ3 _) hρ3 (by positivity)
            (by positivity)
      _ = (1 / X) ^ (r - 1) * A ^ r := by rw [e1, hApow]
      _ ≤ 1 / X * A ^ r := by
          apply mul_le_mul_of_nonneg_right _ hAr.le
          apply pow_le_of_le_one (by positivity) _ (by omega)
          rw [div_le_one (by linarith)]; exact hX1
      _ ≤ 1 / 16 := by
          have hX0 : 0 < X := by linarith
          rw [one_div_mul_eq_div, div_le_iff₀ hX0, hX]; linarith
  have hK1' : 2 * ((8 * r : ℝ) ^ r * F.card * qv r N Miss ∅) ≤
      K * (8 * r) * (1 / (8 * r * r ^ r * 2 ^ r)) := by
    rw [← hρ]
    have e1 : (K : ℝ) * (8 * r) * (1 / (8 * r * r ^ r * 2 ^ r)) = K / c := by
      rw [hc]; field_simp
    rw [e1, le_div_iff₀ hc0]
    have : 2 * ((8 * r : ℝ) ^ r * F.card * ρ) * c = β * (F.card * ρ) := by rw [hβ]; ring
    linarith
  obtain ⟨U, f₀, hinj, hT, hcl, hk, hP, hload⟩ :=
    greedy (by omega) hM hN.symm hNpos hF hK1 h8K (by positivity) hK1' hQ0 y₀
  exact finish_lll hr hM hMiss hN.symm hNpos hF hK1' hK3 hK4 hinj hT hcl hk hP hload

end YanPengSparsePerfection
