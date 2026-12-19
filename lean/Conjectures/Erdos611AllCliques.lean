import Conjectures.Erdos611Closure

/-! # Erdős 611 with all maximal cliques

The source contract uses clique transversals meeting maximal cliques of
size at least two. The written catalogue uses every maximal clique.
The constructions work directly with this latter convention, including
in the definition of the least threshold.
-/

namespace JSP496

open Filter
open scoped Asymptotics

def meetsEvery {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), Maximal (fun A : Finset (Fin n) => G.IsClique (A : Set (Fin n))) S →
    ∃ v ∈ S, v ∈ T

private theorem hits_of_meetsEvery {n : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)}
    (h : meetsEvery Gᶜ T) : Hits G T :=
  fun S hs => h S ((mis_iff_maximal_compl_clique G S).mp hs)

theorem linear_transversals (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * n) ∧
      ∀ T, meetsEvery G T → δ * n ≤ (T.card : ℝ) := by
  obtain ⟨δ, s, hδ, _, hv⟩ := O04_linear_all_c c hc hc1
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hv] with n hn
  obtain ⟨G, _, hG, hT⟩ := hn
  exact ⟨Gᶜ, (misLower_iff_allMaximalCliques G _).mp hG,
    fun T ht => hT T (hits_of_meetsEvery ht)⟩

def forcesSmall (c : ℝ) (n k : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), AllMaximalCliquesAtLeast G k →
    ∃ T, meetsEvery G T ∧ (T.card : ℝ) < (1 - c) * n

noncomputable def allThreshold (c : ℝ) (n : ℕ) : ℕ := sInf {k | forcesSmall c n k}

private theorem high_enough (c : ℝ) (n : ℕ) : forcesSmall c n (n + 1) := by
  intro G hg
  obtain ⟨k, hk, hl⟩ := exists_clique_size G
  have hi : n + 1 ≤ k := by exact_mod_cast hg k hk
  omega

/-- The written threshold with singleton cliques included has linear order. -/
theorem all_threshold_order (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    (fun n : ℕ => (allThreshold c n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) := by
  obtain ⟨ε, hε, he⟩ := T07_threshold_witness O04_linear_all_c c hc hc1
  constructor
  · refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have ht : allThreshold c n ≤ n + 1 := Nat.sInf_le (s := {k | forcesSmall c n k})
      (high_enough c n)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (by omega : allThreshold c n ≤ 2 * n)
  · refine Asymptotics.isBigO_iff.mpr ⟨ε⁻¹, ?_⟩
    filter_upwards [he] with n hn
    obtain ⟨G, hG, _, ht⟩ := hn
    have hs : forcesSmall c n (allThreshold c n) :=
      Nat.sInf_mem (show Set.Nonempty {k | forcesSmall c n k} from ⟨_, high_enough c n⟩)
    have hbound : ε * n ≤ (allThreshold c n : ℝ) := by
      by_contra! h
      obtain ⟨T, hmeet, hcT⟩ := hs Gᶜ (fun k hk =>
        h.le.trans ((misLower_iff_allMaximalCliques G _).mp hG k hk))
      exact (ht T (hits_of_meetsEvery hmeet)).asymm hcT
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc (n : ℝ) = ε⁻¹ * (ε * n) := by field_simp
      _ ≤ ε⁻¹ * (allThreshold c n : ℝ) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)

end JSP496
