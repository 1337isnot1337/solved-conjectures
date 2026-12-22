import Conjectures.YanPengSparsePerfection.Embedding
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Yan and Peng's sparse hypergraph conjecture

For fixed `r ≥ 3` there are `c > 0` and `t₀` such that every `r`-uniform hypergraph `F` on
`t ≥ t₀` vertices with at most `c * t ^ (r / (r - 1))` edges is Lagrangian-perfect: the
supremum of the Lagrangians of the `F`-free `r`-graphs equals the Lagrangian of the
complete `r`-graph on `t - 1` vertices.  Here the Lagrangian of `G` is the supremum over
the probability simplex of `r! * ∑_{e ∈ G} ∏_{i ∈ e} x i`.  As a corollary we obtain
Yan and Peng's Conjecture 1.12 (arXiv:2209.13250v1).

The proof follows `results/yan-peng-sparse-perfection`: the maximizer and link bounds
(`Lagrange.lean`), the extraction of a nearly complete host (`Extraction.lean`), and the
embedding lemma (`Greedy.lean`, `Injection.lean`, `LLL.lean`, `Finish.lean`,
`Embedding.lean`).
-/

open Finset

namespace YanPengSparsePerfection

theorem rpow_pow_aux {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    (t ^ ((r : ℝ) / (r - 1))) ^ (r - 1) = t ^ r := by
  have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hne : (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht, hr1, div_mul_cancel₀ _ hne, Real.rpow_natCast]

/-- **Main theorem.** Sparse `r`-graphs are Lagrangian-perfect. -/
theorem yan_peng_sparse_perfection (r : ℕ) (hr : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ F : Finset (Finset (Fin t)),
      IsUniform r F → (F.card : ℝ) ≤ c * (t : ℝ) ^ ((r : ℝ) / (r - 1)) →
      IsLagrangianPerfect r t F ∧ lagrangianDensity r t F = dval r (t - 1) := by
  obtain ⟨A, hA, hext⟩ := extraction hr
  obtain ⟨c₀, hc₀, δ, hδ, hemb⟩ := embed_main hr hA
  refine ⟨c₀, hc₀, max (4 * r) (⌈(c₀ / δ) ^ (r - 1)⌉₊ + 1), ?_⟩
  intro t ht F hF hm
  have ht1 : 4 * r ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : ⌈(c₀ / δ) ^ (r - 1)⌉₊ + 1 ≤ t := le_trans (le_max_right _ _) ht
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have hm0 : (0 : ℝ) ≤ F.card := by positivity
  have hm1 : (F.card : ℝ) ^ (r - 1) ≤ c₀ ^ (r - 1) * (t : ℝ) ^ r := by
    calc (F.card : ℝ) ^ (r - 1) ≤ (c₀ * (t : ℝ) ^ ((r : ℝ) / (r - 1))) ^ (r - 1) :=
          pow_le_pow_left₀ hm0 hm _
      _ = c₀ ^ (r - 1) * (t : ℝ) ^ r := by
          rw [mul_pow, rpow_pow_aux (by omega) (by positivity)]
  have hm2 : (F.card : ℝ) ≤ δ * (t : ℝ) ^ 2 := by
    by_contra hlt
    push Not at hlt
    have h1 : (δ * (t : ℝ) ^ 2) ^ (r - 1) < (F.card : ℝ) ^ (r - 1) :=
      pow_lt_pow_left₀ hlt (by positivity) (by omega)
    have h2 : (c₀ / δ) ^ (r - 1) ≤ t := by
      have := Nat.le_ceil ((c₀ / δ) ^ (r - 1))
      have h3 : ((⌈(c₀ / δ) ^ (r - 1)⌉₊ : ℕ) : ℝ) ≤ t := by exact_mod_cast (by omega : ⌈(c₀ / δ) ^ (r - 1)⌉₊ ≤ t)
      linarith
    have h4 : c₀ ^ (r - 1) ≤ δ ^ (r - 1) * t := by
      rw [div_pow, div_le_iff₀ (by positivity)] at h2
      linarith
    have h5 : (t : ℝ) ≤ (t : ℝ) ^ (r - 2) := by
      calc (t : ℝ) = (t : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (t : ℝ) ^ (r - 2) := pow_le_pow_right₀ htR (by omega)
    have h6 : (δ * (t : ℝ) ^ 2) ^ (r - 1) = δ ^ (r - 1) * (t : ℝ) ^ (r - 2) * (t : ℝ) ^ r := by
      rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
      congr 2; omega
    have h7 : c₀ ^ (r - 1) * (t : ℝ) ^ r ≤ (δ * (t : ℝ) ^ 2) ^ (r - 1) := by
      rw [h6]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc c₀ ^ (r - 1) ≤ δ ^ (r - 1) * t := h4
        _ ≤ δ ^ (r - 1) * (t : ℝ) ^ (r - 2) := mul_le_mul_of_nonneg_left h5 (by positivity)
    linarith
  have hcrit : ∀ (n : ℕ) (G : Finset (Finset (Fin n))) (x : Fin n → ℝ), IsUniform r G →
      x ∈ simplex (Fin n) → t ≤ (univ.filter (fun i => 0 < x i)).card →
      (∀ i, 0 < x i → dval r (t - 1) ≤ link r G i x) → Embeds F G := by
    intro n G x hG hx hsupp hlink
    obtain ⟨T, hT1, hT2⟩ := hext t (by omega) G x hG hx hsupp hlink
    exact hemb t ht1 G T F hF hT1 hT2 hm1 hm2
  exact ⟨isLagrangianPerfect_of_link_criterion (by omega) (by omega) F hcrit,
    perfect_of_link_criterion (by omega) (by omega) F hcrit⟩

/-- **Yan–Peng Conjecture 1.12.** For `r ≥ 3` and all sufficiently large `m`, every
`r`-graph with `m` edges on `t ≥ (r - 1) m + 1` vertices is Lagrangian-perfect. -/
theorem yan_peng_conjecture_1_12 (r : ℕ) (hr : 3 ≤ r) :
    ∃ m₀ : ℕ, ∀ t : ℕ, ∀ F : Finset (Finset (Fin t)), IsUniform r F → m₀ ≤ F.card →
      (r - 1) * F.card + 1 ≤ t → IsLagrangianPerfect r t F := by
  obtain ⟨c, hc, t₀, hmain⟩ := yan_peng_sparse_perfection r hr
  refine ⟨t₀ + ⌈1 / c ^ (r - 1)⌉₊ + 1, ?_⟩
  intro t F hF hm ht
  have hmt : F.card ≤ t := by
    have : F.card ≤ (r - 1) * F.card := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hmt2 : t₀ + ⌈1 / c ^ (r - 1)⌉₊ + 1 ≤ t := by omega
  apply (hmain t (by omega) F hF ?_).1
  have htR : (0 : ℝ) ≤ t := by positivity
  have hm0 : (0 : ℝ) ≤ F.card := by positivity
  have hct : 1 ≤ c ^ (r - 1) * t := by
    have h1 := Nat.le_ceil (1 / c ^ (r - 1))
    have h2 : ((⌈1 / c ^ (r - 1)⌉₊ : ℕ) : ℝ) ≤ t := by
      exact_mod_cast (by omega : ⌈1 / c ^ (r - 1)⌉₊ ≤ t)
    have h3 : 1 / c ^ (r - 1) ≤ t := by linarith
    rw [div_le_iff₀ (by positivity)] at h3
    linarith
  rw [← pow_le_pow_iff_left₀ hm0 (by positivity) (by omega : r - 1 ≠ 0), mul_pow,
    rpow_pow_aux (by omega) htR]
  have hmtR : (F.card : ℝ) ≤ t := by exact_mod_cast hmt
  calc (F.card : ℝ) ^ (r - 1) ≤ (t : ℝ) ^ (r - 1) := pow_le_pow_left₀ hm0 hmtR _
    _ = (t : ℝ) ^ (r - 1) * 1 := by ring
    _ ≤ (t : ℝ) ^ (r - 1) * (c ^ (r - 1) * t) := mul_le_mul_of_nonneg_left hct (by positivity)
    _ = c ^ (r - 1) * (t : ℝ) ^ r := by
        rw [show (t : ℝ) ^ r = (t : ℝ) ^ (r - 1) * t by rw [← pow_succ]; congr 1; omega]
        ring

end YanPengSparsePerfection

