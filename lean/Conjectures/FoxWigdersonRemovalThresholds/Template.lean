import Conjectures.FoxWigdersonRemovalThresholds.Rate
import Mathlib.Data.Fintype.Sigma

/-!
# Lower bounds for the linear removal threshold from weighted graphs

Let `T` be a finite graph with weights `θ` of sum one in which every vertex, also one of weight zero,
has a neighbourhood of weight at least `ρ`. If `H` has a homomorphism to `T`, and every such
homomorphism sends at least three vertices of `H` to vertices of weight zero, then the linear removal
threshold of `H` is at least `ρ`. The graphs that show this are blow-ups of `T`.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph PolynomialRemovalThresholdsDense

section Blowup

variable {τ : Type} [Fintype τ] (T : SimpleGraph τ) (s : τ → ℕ)

/-- The blow-up of `T` in which the vertex `v` becomes an independent set of size `s v`. -/
def blowup : SimpleGraph (Σ v : τ, Fin (s v)) := T.comap Sigma.fst

open Classical in
theorem blowup_degree (x : Σ v : τ, Fin (s v)) :
    (blowup T s).degree x = ∑ w with T.Adj x.1 w, s w := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have h1 : (univ.filter fun y : Σ v : τ, Fin (s v) => (blowup T s).Adj x y) =
      (univ.filter fun w => T.Adj x.1 w).sigma fun _ => univ := by
    ext y
    simp [blowup]
  rw [h1, card_sigma]
  simp

omit [Fintype τ] in
theorem blowup_contains {W : Type*} [Fintype W] {H : SimpleGraph W} (f : H →g T)
    (hs : ∀ v, Fintype.card W ≤ s v) : H ⊑ blowup T s := by
  let e := Fintype.equivFin W
  refine ⟨⟨⟨fun u => ⟨f u, Fin.castLE (hs _) (e u)⟩, fun {u v} huv => f.map_adj huv⟩,
    fun u v huv => e.injective ?_⟩⟩
  have h1 := congrArg (fun x : Σ v : τ, Fin (s v) => (x.2 : ℕ)) huv
  exact Fin.ext h1

end Blowup

open Classical in
/-- Few maps send three or more elements into a small set. -/
theorem card_three_le {W V : Type*} [Fintype W] [Fintype V] (Z : Finset V) :
    (univ.filter fun ψ : W → V => 3 ≤ (univ.filter fun u => ψ u ∈ Z).card).card ≤
      Fintype.card W ^ 3 * (Z.card ^ 3 * Fintype.card V ^ (Fintype.card W - 3)) := by
  have h1 : (univ.filter fun ψ : W → V => 3 ≤ (univ.filter fun u => ψ u ∈ Z).card) ⊆
      (univ.filter fun i : Fin 3 → W => Function.Injective i).biUnion fun i =>
        univ.filter fun ψ : W → V => ψ ∘ i ∈ Fintype.piFinset fun _ => Z := by
    intro ψ hψ
    obtain ⟨S, hS, hS3⟩ := exists_subset_card_eq (mem_filter.1 hψ).2
    let e := (S.equivFinOfCardEq hS3).symm
    refine mem_biUnion.2 ⟨fun j => e j, mem_filter.2 ⟨mem_univ _, fun a b hab =>
      e.injective (Subtype.ext hab)⟩, mem_filter.2 ⟨mem_univ _, Fintype.mem_piFinset.2 fun j => ?_⟩⟩
    exact (mem_filter.1 (hS (e j).2)).2
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ (Z.card ^ 3 * Fintype.card V ^ (Fintype.card W - 3))
    fun i hi => ?_).trans ?_
  · rw [card_filter_comp i (mem_filter.1 hi).2 fun y => y ∈ Fintype.piFinset fun _ => Z,
      filter_mem_eq_inter, univ_inter, Fintype.card_piFinset_const, Fintype.card_fin]
  · rw [smul_eq_mul]
    gcongr
    refine (card_filter_le _ _).trans ?_
    simp

open Classical in
/-- The number of copies of `H` in a blow-up, if every homomorphism sends three vertices to `Z`. -/
theorem blowup_copies_le {W : Type*} [Fintype W] {H : SimpleGraph W} {τ : Type} [Fintype τ]
    (T : SimpleGraph τ) (s : τ → ℕ) (Z : Finset τ)
    (h3 : ∀ f : H →g T, 3 ≤ (univ.filter fun u => f u ∈ Z).card) :
    (blowup T s).labelledCopyCount H ≤ Fintype.card W ^ 3 * ((∑ v ∈ Z, s v) ^ 3 *
      Fintype.card (Σ v : τ, Fin (s v)) ^ (Fintype.card W - 3)) := by
  let Z' : Finset (Σ v : τ, Fin (s v)) := Z.sigma fun _ => univ
  have hZ : Z'.card = ∑ v ∈ Z, s v := by simp [Z', card_sigma]
  rw [← hZ]
  refine le_trans ?_ (card_three_le Z')
  rw [labelledCopyCount_eq, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun f : Copy H (blowup T s) =>
    ⟨f, mem_filter.2 ⟨mem_univ _, ?_⟩⟩) fun f g hfg => ?_
  · refine (h3 ⟨fun u => (f u).1, fun {u v} huv => f.toHom.map_adj huv⟩).trans
      (card_le_card fun u hu => ?_)
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    exact mem_sigma.2 ⟨hu, mem_univ _⟩
  · exact DFunLike.coe_injective (Subtype.ext_iff.1 hfg)

open Classical in
/-- The lower bound from a weighted graph. -/
theorem le_linRemovalThreshold_of_template {W : Type*} [Fintype W] {H : SimpleGraph W} {τ : Type}
    [Fintype τ] (T : SimpleGraph τ) (θ : τ → ℝ) (hθ0 : ∀ v, 0 ≤ θ v) (hθ1 : ∑ v, θ v = 1) {ρ : ℝ}
    (hρ : ∀ v, ρ ≤ ∑ w with T.Adj v w, θ w) (f₀ : H →g T)
    (h3 : ∀ f : H →g T, 3 ≤ (univ.filter fun u => θ (f u) = 0).card) :
    ρ ≤ linRemovalThreshold H := by
  refine le_linRemovalThreshold fun γ hγ0 hγ c hc hrate => ?_
  have hW : 3 ≤ Fintype.card W := (h3 f₀).trans (card_le_univ _)
  set h := Fintype.card W with hh
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have : Nonempty τ := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp at hθ1
  set t := Fintype.card τ with ht
  have ht0 : (0 : ℝ) < t := by exact_mod_cast Fintype.card_pos
  have hρ1 : ρ ≤ 1 := by
    refine (hρ (Classical.arbitrary τ)).trans ?_
    rw [← hθ1]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hθ0 v
  obtain ⟨ω₀, hω₀, hθω⟩ : ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ v, θ v ≠ 0 → ω₀ ≤ θ v := by
    obtain ⟨v, -, hv⟩ := exists_min_image univ (fun v => if θ v = 0 then 1 else θ v) univ_nonempty
    refine ⟨if θ v = 0 then 1 else θ v, ?_, fun w hw => by simpa [hw] using hv w (mem_univ _)⟩
    split_ifs with h
    · exact one_pos
    · exact lt_of_le_of_ne (hθ0 v) (Ne.symm h)
  set ω : ℝ := min (min ω₀ (1 / (2 * t))) (min ((ρ - γ) / t) (c / (16 * h ^ 5 * t ^ 3))) with hω
  have hρ' : 0 < ρ - γ := by linarith
  have hω0 : 0 < ω := by positivity
  have ω1 : ω ≤ ω₀ := (min_le_left _ _).trans (min_le_left _ _)
  have ω2 : t * ω ≤ 1 / 2 := by
    have : ω ≤ 1 / (2 * t) := (min_le_left _ _).trans (min_le_right _ _)
    calc t * ω ≤ t * (1 / (2 * t)) := by gcongr
      _ = 1 / 2 := by field_simp
  have ω3 : t * ω ≤ ρ - γ := by
    have : ω ≤ (ρ - γ) / t := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ ht0] at this
    linarith
  have ω4 : ω * (16 * h ^ 5 * t ^ 3) ≤ c := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  set n : ℝ := h / ω with hn
  have hn0 : 0 < n := by positivity
  have hωn : ω * n = h := by rw [hn]; field_simp
  let s : τ → ℕ := fun v => if θ v = 0 then h else ⌈θ v * n⌉₊
  have hs1 : ∀ v, θ v * n ≤ s v := by
    intro v
    by_cases hv : θ v = 0
    · rw [hv, zero_mul]; exact Nat.cast_nonneg _
    · simp only [s, hv, ite_false]; exact Nat.le_ceil _
  have hs2 : ∀ v, h ≤ s v := by
    intro v
    by_cases hv : θ v = 0
    · simp only [s, hv, ite_true]; exact le_rfl
    · have h1 : (h : ℝ) ≤ s v := by
        refine le_trans ?_ (hs1 v)
        rw [← hωn]
        gcongr
        exact ω1.trans (hθω v hv)
      exact_mod_cast h1
  have hs3 : ∀ v, (s v : ℝ) ≤ θ v * n + h := by
    intro v
    by_cases hv : θ v = 0
    · simp only [s, hv, ite_true, zero_mul, zero_add]; exact le_rfl
    · simp only [s, hv, ite_false]
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ θ v * n from mul_nonneg (hθ0 v) hn0.le)
      have h2 : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
      linarith
  set N : ℝ := (Fintype.card (Σ v : τ, Fin (s v)) : ℝ) with hN
  have hN' : N = ∑ v, (s v : ℝ) := by rw [hN, Fintype.card_sigma]; simp
  have hN1 : n ≤ N := by
    rw [hN']
    calc n = ∑ v, θ v * n := by rw [← sum_mul, hθ1, one_mul]
      _ ≤ _ := sum_le_sum fun v _ => hs1 v
  have hN2 : N ≤ n * (1 + t * ω) := by
    rw [hN']
    refine (sum_le_sum fun v _ => hs3 v).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← sum_mul, hθ1, sum_const, card_univ, nsmul_eq_mul, ← hωn, ← ht]
    ring
  have hN0 : 0 < N := hn0.trans_le hN1
  set ε : ℝ := ω ^ 2 / (8 * h ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  have hωh : ω ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card τ)
    nlinarith
  have hε1 : ε < 1 := by
    rw [hε, div_lt_one (by positivity)]
    have h2 : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
    nlinarith
  have hεN : ε * N ^ 2 < 1 := by
    have h1 : N ≤ n * (3 / 2) := hN2.trans (by gcongr; linarith)
    calc ε * N ^ 2 ≤ ε * (n * (3 / 2)) ^ 2 := by gcongr
      _ = 9 / 32 := by rw [hε, hn]; field_simp; norm_num
      _ < 1 := by norm_num
  -- the rate fails for the blow-up
  have h1 := hrate ε hε0 hε1 _ (blowup T s) (by
    have : Nonempty (Σ v : τ, Fin (s v)) := by
      rw [← Fintype.card_pos_iff]
      exact Nat.cast_pos.1 hN0
    obtain ⟨x, hx⟩ := (blowup T s).exists_minimal_degree_vertex
    rw [hx, blowup_degree]
    push_cast
    calc γ * N ≤ γ * (n * (1 + t * ω)) := by gcongr
      _ ≤ ρ * n := by
        have h4 : γ * (1 + t * ω) ≤ ρ := by
          have : γ * (t * ω) ≤ 1 * (t * ω) := by gcongr; linarith
          linarith
        nlinarith
      _ ≤ ∑ w with T.Adj x.1 w, θ w * n := by
        rw [← sum_mul]
        gcongr
        exact hρ _
      _ ≤ _ := sum_le_sum fun w _ => hs1 w) (by
    obtain ⟨f⟩ := blowup_contains T s f₀ hs2
    exact not_canRemove_of_disjointCopies ⟨{f}, by simp, by simp⟩ hεN)
  let Z : Finset τ := univ.filter fun v => θ v = 0
  have hZ : ((∑ v ∈ Z, s v : ℕ) : ℝ) ≤ t * ω * N := by
    have h4 : ∑ v ∈ Z, s v ≤ t * h := by
      rw [← smul_eq_mul, ht, ← card_univ]
      refine (sum_le_card_nsmul _ _ h fun v hv => ?_).trans ?_
      · simp only [s, (mem_filter.1 hv).2, ite_true]; exact le_rfl
      · gcongr
        exact filter_subset _ _
    calc ((∑ v ∈ Z, s v : ℕ) : ℝ) ≤ t * h := by exact_mod_cast h4
      _ = t * ω * n := by rw [← hωn]; ring
      _ ≤ _ := by gcongr
  have h2 : ((blowup T s).labelledCopyCount H : ℝ) ≤
      h ^ 3 * ((t * ω * N) ^ 3 * N ^ (h - 3)) := by
    have h5 := blowup_copies_le T s Z fun f => (h3 f).trans (le_of_eq (by simp [Z]))
    calc _ ≤ (h : ℝ) ^ 3 * (((∑ v ∈ Z, s v : ℕ) : ℝ) ^ 3 * N ^ (h - 3)) := by
          rw [hN, hh]; exact_mod_cast h5
      _ ≤ _ := by gcongr
  have h4 : N ^ h = N ^ 3 * N ^ (h - 3) := by rw [← pow_add]; congr 1; omega
  have h5 := h1.trans h2
  rw [← hN, h4] at h5
  have h6 : c * ε * (N ^ 3 * N ^ (h - 3)) ≤ h ^ 3 * (t * ω) ^ 3 * (N ^ 3 * N ^ (h - 3)) := by
    refine h5.trans (le_of_eq ?_)
    ring
  have h7 := le_of_mul_le_mul_right h6 (by positivity)
  rw [hε, mul_div_assoc', div_le_iff₀ (by positivity)] at h7
  have h8 : c * ω ^ 2 ≤ (8 * h ^ 5 * t ^ 3 * ω) * ω ^ 2 := by
    refine h7.trans (le_of_eq ?_)
    ring
  have h9 := le_of_mul_le_mul_right h8 (by positivity)
  linarith

end FoxWigdersonRemovalThresholds
