import Conjectures.ZakGraphPacking.Limit
import Conjectures.ZakGraphPacking.SizeShape
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.FinCases

/-!
# The sharp size bound away from maximum degree `n`

The limiting part of the size theorem: along a sequence of pairs that do not pack, the supported
profiles are the three pairs of a triple on one side and two singletons on the other.
-/

open Finset Filter

namespace ZakGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ## Sequences -/

lemma exists_antitone {n : ℕ} (F : SimpleGraph (Fin n)) :
    ∃ F' : SimpleGraph (Fin n), Nonempty (F ≃g F') ∧
      ∀ i j : Fin n, i ≤ j → F'.degree j ≤ F'.degree i := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort fun v => OrderDual.toDual (F.degree v)
  have h := Tuple.monotone_sort fun v => OrderDual.toDual (F.degree v)
  obtain ⟨F', hF'⟩ : ∃ F', F' = F.comap σ := ⟨_, rfl⟩
  let e : F' ≃g F := ⟨σ, by rw [hF']; exact Iff.rfl⟩
  refine ⟨F', ⟨e.symm⟩, fun i j hij => ?_⟩
  have h1 : ∀ i, F'.degree i = F.degree (σ i) := fun i => (e.degree_eq i).symm
  rw [h1, h1]
  exact h hij

/-- A property of pairs of graphs, invariant under isomorphism, fails for all large orders once
it is refuted along sequences with ordered degrees and an ultrafilter. -/
lemma eventually_not_of_seq (p : ∀ n, SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop)
    (iso : ∀ n G G' H H', Nonempty (G ≃g G') → Nonempty (H ≃g H') → p n G H → p n G' H')
    (hlim : ∀ (U : Ultrafilter ℕ) (n : ℕ → ℕ) (G H : ∀ k, SimpleGraph (Fin (n k))),
      (∀ N, ∀ᶠ k in U, N ≤ n k) →
      (∀ k (i j : Fin (n k)), i ≤ j → (G k).degree j ≤ (G k).degree i) →
      (∀ k (i j : Fin (n k)), i ≤ j → (H k).degree j ≤ (H k).degree i) →
      (∀ k, p (n k) (G k) (H k)) → False) :
    ∃ N, ∀ n, N ≤ n → ∀ G H : SimpleGraph (Fin n), ¬ p n G H := by
  by_contra hc
  push Not at hc
  have h1 : ∀ N, ∃ n, N ≤ n ∧ ∃ G H : SimpleGraph (Fin n),
      (∀ i j : Fin n, i ≤ j → G.degree j ≤ G.degree i) ∧
      (∀ i j : Fin n, i ≤ j → H.degree j ≤ H.degree i) ∧ p n G H := by
    intro N
    obtain ⟨n, hn, G, H, hp⟩ := hc N
    obtain ⟨G', e, hG⟩ := exists_antitone G
    obtain ⟨H', e', hH⟩ := exists_antitone H
    exact ⟨n, hn, G', H', hG, hH, iso n G G' H H' e e' hp⟩
  choose n hn G H hG hH hp using h1
  refine hlim (hyperfilter ℕ) n G H (fun N => ?_) hG hH hp
  have h2 : ∀ᶠ k in (atTop : Filter ℕ), N ≤ n k := by
    filter_upwards [eventually_ge_atTop N] with k hk
    exact hk.trans (hn k)
  exact Nat.hyperfilter_le_atTop h2

/-! ## Supported profiles -/

variable {U : Ultrafilter ℕ} {n : ℕ → ℕ} {F G H : ∀ k, SimpleGraph (Fin (n k))}

lemma Good.pos (h : Good U n F) : ∀ᶠ k in U, 0 < n k := h.big 1

lemma prof_subset {m : ℕ} (F : SimpleGraph (Fin m)) {L L' : ℕ} (h : L ≤ L') (v : Fin m) :
    prof F L v ⊆ prof F L' v := fun i hi => by
  simp only [prof, mem_filter, mem_range] at hi ⊢
  exact ⟨by omega, hi.2⟩

lemma supp_of_cls {X : ℕ → ∀ k, Finset (Fin (n k))} {I : Finset ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ L, ∀ᶠ k in U, ρ * n k ≤ (cls (F k) (X L k) L I).card) : Supp U n F I :=
  ⟨ρ, hρ, fun L => (h L).mono fun _ hk => hk.trans (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ (subset_univ _))))⟩

/-- A property of the profiles in a linear family is inherited by a supported profile. -/
lemma Good.exists_supp_prop (h : Good U n F) (X : ℕ → ∀ k, Finset (Fin (n k)))
    (hX : ∀ k L L', L ≤ L' → X L' k ⊆ X L k) {c : ℝ} (hc : 0 < c)
    (hl : ∀ L, ∀ᶠ k in U, c * n k ≤ (X L k).card) :
    ∃ I, Supp U n F I ∧ ∀ L, (∀ i ∈ I, i < L) → ∃ k, ∃ v ∈ X L k, prof (F k) L v = I := by
  obtain ⟨I, ρ, hρ, hI⟩ := h.exists_supp X hX hc hl
  refine ⟨I, supp_of_cls hρ hI, fun L hL => ?_⟩
  obtain ⟨k, h1, h2⟩ := ((hI L).and h.pos).exists
  have h3 : 0 < (cls (F k) (X L k) L I).card := by
    have : (0 : ℝ) < n k := by exact_mod_cast h2
    have : (0 : ℝ) < (cls (F k) (X L k) L I).card := lt_of_lt_of_le (by positivity) h1
    exact_mod_cast this
  obtain ⟨v, hv⟩ := card_pos.mp h3
  obtain ⟨h4, h5⟩ := mem_filter.mp hv
  exact ⟨k, v, h4, by rw [h5]; exact filter_true_of_mem hL⟩

/-- No index belongs to all supported profiles. -/
lemma Good.exists_supp_avoid (h : Good U n F) {γ : ℝ} (h0 : 0 < γ)
    (hd : ∀ᶠ k in U, ∀ x, ((F k).degree x : ℝ) ≤ (1 - γ) * n k) (i : ℕ) :
    ∃ I, Supp U n F I ∧ i ∉ I := by
  obtain ⟨I, hI, h1⟩ := h.exists_supp_prop (fun _ k => univ.filter fun v => ¬ AdjN (F k) i v)
    (fun _ _ _ _ => subset_rfl) h0 (fun L => by
      filter_upwards [hd, h.big (i + 1)] with k hk hi
      have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n k))))
        (fun v => AdjN (F k) i v)
      rw [card_adjN, card_univ, Fintype.card_fin, degN, dite_eq_left (by omega : i < n k)] at h2
      have h3 := hk ⟨i, by omega⟩
      have h4 : (((F k).degree ⟨i, by omega⟩ : ℕ) : ℝ) +
        (univ.filter fun v => ¬ AdjN (F k) i v).card = n k := by exact_mod_cast h2
      linarith)
  refine ⟨I, hI, fun hi => ?_⟩
  obtain ⟨k, v, hv, e⟩ := h1 (I.sup id + 1) fun j hj => Nat.lt_succ_of_le (le_sup (f := id) hj)
  rw [← e] at hi
  exact (mem_filter.mp hv).2 (mem_filter.mp hi).2

/-- When all supported profiles have at least `j` elements, few vertices see fewer than `j`
of the first `L` vertices, for large `L`. -/
lemma Good.few_low (h : Good U n F) {j : ℕ} (hj : ∀ I, Supp U n F I → j ≤ I.card) {ε : ℝ}
    (hε : 0 < ε) : ∃ L₀, ∀ L, L₀ ≤ L → ∀ᶠ k in U,
      ((univ.filter fun v => (prof (F k) L v).card < j).card : ℝ) ≤ ε * n k := by
  have hmono : ∀ k L L', L ≤ L' → (univ.filter fun v => (prof (F k) L' v).card < j) ⊆
      univ.filter fun v => (prof (F k) L v).card < j := fun k L L' hL v hv =>
    mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (card_le_card (prof_subset _ hL v))
      (mem_filter.mp hv).2⟩
  suffices h : ∃ L, ∀ᶠ k in U,
      ((univ.filter fun v => (prof (F k) L v).card < j).card : ℝ) ≤ ε * n k by
    obtain ⟨L, hL⟩ := h
    exact ⟨L, fun L' hL' => hL.mono fun k hk =>
      (Nat.cast_le.mpr (card_le_card (hmono k L L' hL'))).trans hk⟩
  by_contra hc
  push Not at hc
  obtain ⟨I, hI, h1⟩ := h.exists_supp_prop
    (fun L k => univ.filter fun v => (prof (F k) L v).card < j) hmono hε
    fun L => (hc L).mono fun k hk => hk.le
  obtain ⟨k, v, hv, e⟩ := h1 (I.sup id + 1) fun j hj => Nat.lt_succ_of_le (le_sup (f := id) hj)
  have h2 := (mem_filter.mp hv).2
  rw [e] at h2
  exact absurd (hj I hI) (not_le.mpr h2)

lemma card_prof {m : ℕ} (F : SimpleGraph (Fin m)) (L : ℕ) (v : Fin m) :
    (prof F L v).card = ((ctr m L).filter fun a => F.Adj v a).card := by
  symm
  refine card_bij (fun a _ => a.val) (fun a ha => ?_) (fun a _ b _ e => Fin.ext e) fun i hi => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp h1).2, a.2, h2.symm⟩
  · obtain ⟨h1, h2, h3⟩ := mem_filter.mp hi
    exact ⟨⟨i, h2⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, mem_range.mp h1⟩, h3.symm⟩, rfl⟩

lemma sum_prof_le {m : ℕ} (F : SimpleGraph (Fin m)) (L : ℕ) :
    ∑ v, (prof F L v).card ≤ F.edgeFinset.card + L * L := by
  have h1 := two_mul_edges F (ctr m L)
  have h2 : ∑ v, (prof F L v).card = ∑ v ∈ ctr m L, (prof F L v).card + cross F (ctr m L) := by
    unfold cross
    rw [← sum_filter_add_sum_filter_not univ (· ∈ ctr m L)]
    congr 1
    · congr 1; ext; simp
    · exact sum_congr (by ext; simp) fun v _ => card_prof F L v
  have h3 : ∑ v ∈ ctr m L, (prof F L v).card ≤ L * L := by
    refine (sum_le_card_nsmul _ _ L fun v _ => ?_).trans ?_
    · exact (card_filter_le _ _).trans (by simp)
    · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_ctr_le _ _)
  omega

/-- The edge count forced by the sizes of the supported profiles. -/
lemma Good.edges_ge (h : Good U n F) {j : ℕ} (hj : ∀ I, Supp U n F I → j ≤ I.card) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ k in U, (j - ε) * n k ≤ (F k).edgeFinset.card := by
  obtain ⟨L, hL⟩ := h.few_low hj (ε := ε / (2 * (j + 1))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (L * L / (ε / 2))
  filter_upwards [hL L le_rfl, h.big N] with k h1 h2
  have h3 := sum_prof_le (F k) L
  have h4 : ∀ v, j ≤ (prof (F k) L v).card + if (prof (F k) L v).card < j then j else 0 := by
    intro v; split_ifs with h <;> omega
  have h5 := sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin (n k)))) => h4 v
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul] at h5
  have h6 : ((n k * j : ℕ) : ℝ) ≤ (((F k).edgeFinset.card + L * L +
    (univ.filter fun v => (prof (F k) L v).card < j).card * j : ℕ) : ℝ) := by
    exact_mod_cast h5.trans (Nat.add_le_add_right h3 _)
  push_cast at h6
  have h7 : (N : ℝ) ≤ n k := by exact_mod_cast h2
  have h8 : (L * L : ℝ) ≤ ε / 2 * n k := by
    have : L * L / (ε / 2) ≤ (n k : ℝ) := hN.trans h7
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have h9 : ((univ.filter fun v => (prof (F k) L v).card < j).card : ℝ) * j ≤ ε / 2 * n k := by
    calc ((univ.filter fun v => (prof (F k) L v).card < j).card : ℝ) * j
        ≤ (ε / (2 * (j + 1)) * n k) * (j + 1) := by gcongr; linarith
      _ = ε / 2 * n k := by field_simp
  linarith

/-- A larger supported profile raises the edge count. -/
lemma Good.edges_ge_of_large (h : Good U n F) {j : ℕ} (hj : ∀ I, Supp U n F I → j ≤ I.card)
    {J : Finset ℕ} (hJ : Supp U n F J) (hJj : j < J.card) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in U, (j + ρ) * n k ≤ (F k).edgeFinset.card := by
  obtain ⟨ρ, hρ, hJ⟩ := hJ
  obtain ⟨L₀, hL⟩ := h.few_low hj (ε := ρ / (4 * (j + 1))) (by positivity)
  set L := max L₀ (J.sup id + 1)
  obtain ⟨N, hN⟩ := exists_nat_ge (L * L / (ρ / 4))
  refine ⟨ρ / 2, by positivity, ?_⟩
  filter_upwards [hL L (le_max_left _ _), h.big N, hJ L] with k h1 h2 h0
  have h3 := sum_prof_le (F k) L
  have h4 : ∀ v, j + (if v ∈ cls (F k) univ L J then 1 else 0) ≤
      (prof (F k) L v).card + if (prof (F k) L v).card < j then j else 0 := by
    intro v
    by_cases hv : v ∈ cls (F k) univ L J
    · have e := (mem_filter.mp hv).2
      have e' : J.filter (· < L) = J := filter_true_of_mem fun i hi =>
        lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f := id) hi)) (le_max_right _ _)
      rw [e'] at e
      rw [e, ite_eq_left hv]; omega
    · rw [ite_eq_right hv]; split_ifs with h <;> omega
  have h5 := sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin (n k)))) => h4 v
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter (fun v => (prof (F k) L v).card < j),
    sum_const, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul, sum_boole,
    filter_mem_eq_inter, univ_inter] at h5
  have h6 : ((n k * j + (cls (F k) univ L J).card : ℕ) : ℝ) ≤ (((F k).edgeFinset.card + L * L +
    (univ.filter fun v => (prof (F k) L v).card < j).card * j : ℕ) : ℝ) := by
    refine Nat.cast_le.mpr (le_trans ?_ (Nat.add_le_add_right h3 _))
    simpa using h5
  push_cast at h6
  have h7 : (N : ℝ) ≤ n k := by exact_mod_cast h2
  have h8 : (L * L : ℝ) ≤ ρ / 4 * n k := by
    have : L * L / (ρ / 4) ≤ (n k : ℝ) := hN.trans h7
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have h9 : ((univ.filter fun v => (prof (F k) L v).card < j).card : ℝ) * j ≤ ρ / 4 * n k := by
    calc ((univ.filter fun v => (prof (F k) L v).card < j).card : ℝ) * j
        ≤ (ρ / (4 * (j + 1)) * n k) * (j + 1) := by gcongr; linarith
      _ = ρ / 4 * n k := by field_simp
  linarith

end

end ZakGraphPacking
