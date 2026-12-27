import Mathlib.Tactic
import Mathlib.Data.Sym.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Expect

/-!
# Shared definitions and counting lemmas for exact edge independence in colorable graphs

Edge sets are finite sets of unordered pairs `Sym2 V`. `verts A` is the set of endpoints of `A`
and `allPairs W` the set of non-diagonal pairs inside `W`.
-/

open Finset

namespace KVWXColorability

variable {V : Type*} [DecidableEq V]

/-- The endpoints of an edge set. -/
def verts (A : Finset (Sym2 V)) : Finset V := A.biUnion Sym2.toFinset

@[simp] lemma mem_verts {A : Finset (Sym2 V)} {v : V} : v ∈ verts A ↔ ∃ e ∈ A, v ∈ e := by
  simp [verts]

/-- All non-diagonal unordered pairs inside `W`. -/
def allPairs (W : Finset V) : Finset (Sym2 V) := W.offDiag.image Sym2.mk.uncurry

lemma mem_allPairs {W : Finset V} {e : Sym2 V} :
    e ∈ allPairs W ↔ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ W := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [allPairs, mem_image, mem_offDiag, Prod.exists, Function.uncurry_apply_pair,
      Sym2.mk_isDiag_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨x, y, ⟨hx, hy, hxy⟩, h⟩
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hxy, hx, hy⟩
      · exact ⟨Ne.symm hxy, hy, hx⟩
    · rintro ⟨h, ha, hb⟩
      exact ⟨a, b, ⟨ha, hb, h⟩, rfl⟩

lemma card_allPairs (W : Finset V) : (allPairs W).card = W.card.choose 2 :=
  Sym2.card_image_offDiag W

lemma subset_allPairs_verts {A : Finset (Sym2 V)} (h : ∀ e ∈ A, ¬ e.IsDiag) :
    A ⊆ allPairs (verts A) := fun e he =>
  mem_allPairs.2 ⟨h e he, fun _ hv => mem_verts.2 ⟨e, he, hv⟩⟩

lemma verts_mono {A B : Finset (Sym2 V)} (h : A ⊆ B) : verts A ⊆ verts B :=
  biUnion_subset_biUnion_of_subset_left _ h

lemma two_le_card_verts {A : Finset (Sym2 V)} (hA : A.Nonempty) (h : ∀ e ∈ A, ¬ e.IsDiag) :
    2 ≤ (verts A).card := by
  obtain ⟨e, he⟩ := hA
  have hd := h e he
  induction e using Sym2.ind with
  | _ a b =>
    exact one_lt_card.2 ⟨a, mem_verts.2 ⟨_, he, Sym2.mem_mk_left a b⟩, b,
      mem_verts.2 ⟨_, he, Sym2.mem_mk_right a b⟩, by simpa using hd⟩

lemma card_verts_le (A : Finset (Sym2 V)) : (verts A).card ≤ 2 * A.card := by
  rw [mul_comm]
  refine card_biUnion_le_card_mul A _ 2 (fun e _ => ?_)
  rw [Sym2.card_toFinset]
  split <;> omega

lemma card_le_sq_verts {A : Finset (Sym2 V)} (h : ∀ e ∈ A, ¬ e.IsDiag) :
    2 * A.card ≤ (verts A).card ^ 2 := by
  have h1 := card_le_card (subset_allPairs_verts h)
  rw [card_allPairs, Nat.choose_two_right] at h1
  have h2 : (verts A).card * ((verts A).card - 1) ≤ (verts A).card ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega

/-- The number of endpoints times `√m` bounds the number of edges, for edge sets with at most
`m` edges. -/
lemma card_le_verts_sqrt {A : Finset (Sym2 V)} (h : ∀ e ∈ A, ¬ e.IsDiag) {m : ℕ}
    (hm : A.card ≤ m) : (A.card : ℝ) ≤ (verts A).card * Real.sqrt m := by
  have h1 : (A.card : ℝ) * A.card ≤ ((verts A).card : ℝ) ^ 2 * m := by
    have h2 := card_le_sq_verts h
    have : A.card * A.card ≤ (verts A).card ^ 2 * m := Nat.mul_le_mul (by omega) hm
    exact_mod_cast this
  have h3 : ((verts A).card * Real.sqrt m) ^ 2 = ((verts A).card : ℝ) ^ 2 * m := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [h3, sq]; exact h1

/-- The number of graphs with at most `m` edges on a fixed vertex set. -/
lemma card_graphs_le (W : Finset V) (m : ℕ) :
    (((allPairs W).powerset.filter (fun H => H.card ≤ m)).card : ℝ)
      ≤ Real.exp (2 * W.card * Real.sqrt m) := by
  classical
  set N := (allPairs W).card with hN
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : (allPairs W).powerset.filter (fun H => H.card ≤ 0) = {∅} := by
      ext H
      rw [mem_filter, mem_powerset, mem_singleton, Nat.le_zero, card_eq_zero]
      exact ⟨fun h => h.2, fun h => ⟨by simp [h], h⟩⟩
    rw [this]; simp
  rcases Nat.eq_zero_or_pos W.card with hW | hW
  · have : N = 0 := by rw [hN, card_allPairs, hW]; rfl
    rw [card_eq_zero] at this
    rw [this, hW]
    have h0 : (((∅ : Finset (Sym2 V)).powerset.filter (fun H => H.card ≤ m)).card : ℝ) ≤ 1 := by
      have := card_filter_le (∅ : Finset (Sym2 V)).powerset (fun H => H.card ≤ m)
      rw [card_powerset, card_empty, pow_zero] at this
      exact_mod_cast this
    simpa using h0
  have hsm : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hWr : (0 : ℝ) < W.card := by exact_mod_cast hW
  set x : ℝ := min 1 (Real.sqrt m / W.card) with hx
  have hx0 : 0 < x := lt_min one_pos (div_pos hsm hWr)
  have hx1 : x ≤ 1 := min_le_left _ _
  have key : (((allPairs W).powerset.filter (fun H => H.card ≤ m)).card : ℝ) * x ^ m
      ≤ (x + 1) ^ N := by
    rw [hN, ← prod_const (x + 1), prod_add]
    simp only [prod_const, one_pow, mul_one]
    calc (((allPairs W).powerset.filter (fun H => H.card ≤ m)).card : ℝ) * x ^ m
        = ∑ _H ∈ (allPairs W).powerset.filter (fun H => H.card ≤ m), x ^ m := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ H ∈ (allPairs W).powerset.filter (fun H => H.card ≤ m), x ^ H.card :=
          sum_le_sum fun H hH => pow_le_pow_of_le_one hx0.le hx1 (mem_filter.1 hH).2
      _ ≤ ∑ H ∈ (allPairs W).powerset, x ^ H.card :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  have hNr : (N : ℝ) ≤ (W.card : ℝ) ^ 2 / 2 := by
    rw [hN, card_allPairs, Nat.cast_choose_two]
    nlinarith
  have h1 : (x + 1) ^ N ≤ Real.exp (x * N) := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) N
  have h2 : Real.exp (x * N) ≤ Real.exp (2 * W.card * Real.sqrt m) * x ^ m := by
    have hxm : x ^ m = Real.exp (m * Real.log x) := by
      rw [Real.exp_nat_mul, Real.exp_log hx0]
    rw [hxm, ← Real.exp_add, Real.exp_le_exp]
    have hxN : x * N ≤ W.card * Real.sqrt m / 2 := by
      have : x ≤ Real.sqrt m / W.card := min_le_right _ _
      calc x * N ≤ (Real.sqrt m / W.card) * ((W.card : ℝ) ^ 2 / 2) :=
            mul_le_mul this hNr (Nat.cast_nonneg _) (by positivity)
        _ = W.card * Real.sqrt m / 2 := by field_simp
    have hlog : -(W.card * Real.sqrt m) ≤ m * Real.log x := by
      rcases le_total 1 (Real.sqrt m / W.card) with h | h
      · rw [hx, min_eq_left h, Real.log_one, mul_zero]
        have : 0 ≤ W.card * Real.sqrt m := by positivity
        linarith
      · rw [hx, min_eq_right h]
        have hinv : 1 - (Real.sqrt m / W.card)⁻¹ ≤ Real.log (Real.sqrt m / W.card) :=
          Real.one_sub_inv_le_log_of_pos (div_pos hsm hWr)
        have h4 : (m : ℝ) * (Real.sqrt m / W.card)⁻¹ = W.card * Real.sqrt m := by
          rw [inv_div]
          field_simp
          rw [Real.sq_sqrt (Nat.cast_nonneg m)]
        have h5 := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg (α := ℝ) m)
        rw [mul_sub, mul_one, h4] at h5
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
    have : 0 ≤ W.card * Real.sqrt m := by positivity
    linarith
  have h3 := key.trans (h1.trans h2)
  exact le_of_mul_le_mul_right h3 (pow_pos hx0 m)

/-- Functions with a small image are few. -/
lemma card_small_image_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Nonempty β] (k : ℕ) :
    (univ.filter (fun φ : α → β => (univ.image φ).card ≤ k)).card
      ≤ Fintype.card α ^ Fintype.card α * Fintype.card β ^ k := by
  classical
  have hβ : 0 < Fintype.card β := Fintype.card_pos
  rcases isEmpty_or_nonempty α with hα | hα
  · calc (univ.filter (fun φ : α → β => (univ.image φ).card ≤ k)).card
        ≤ Fintype.card (α → β) := card_le_univ _
      _ = 1 := by rw [Fintype.card_fun, Fintype.card_eq_zero (α := α), pow_zero]
      _ ≤ _ := by
          have h0 : Fintype.card α = 0 := Fintype.card_eq_zero
          rw [h0]
          simpa using Nat.one_le_pow k _ hβ
  set k' := min k (Fintype.card α) with hk'
  have hsub : univ.filter (fun φ : α → β => (univ.image φ).card ≤ k)
      ⊆ (univ : Finset ((α → Fin k') × (Fin k' → β))).image (fun p => p.2 ∘ p.1) := by
    intro φ hφ
    have h1 : (univ.image φ).card ≤ k' :=
      le_min (mem_filter.1 hφ).2 (card_image_le.trans_eq card_univ)
    obtain ⟨ι⟩ : Nonempty (↥(univ.image φ) ↪ Fin k') :=
      Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_coe, Fintype.card_fin])
    let h : α → Fin k' := fun a => ι ⟨φ a, mem_image_of_mem _ (mem_univ a)⟩
    let g : Fin k' → β := fun j =>
      if hj : ∃ a, h a = j then φ hj.choose else Classical.arbitrary β
    refine mem_image.2 ⟨(h, g), mem_univ _, funext fun a => ?_⟩
    have hj : ∃ a', h a' = h a := ⟨a, rfl⟩
    simp only [Function.comp_apply, g, dite_eq_left hj]
    have := ι.injective hj.choose_spec
    exact Subtype.ext_iff.1 this
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
  refine Nat.mul_le_mul (Nat.pow_le_pow_left (min_le_right _ _) _) ?_
  exact Nat.pow_le_pow_right hβ (min_le_left _ _)

lemma sum_inv_image_le {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 0 < n) :
    ∑ φ : α → Fin n, ((n : ℝ) ^ (univ.image φ).card)⁻¹
      ≤ (Fintype.card α + 1) * (Fintype.card α : ℝ) ^ Fintype.card α := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  have hmap : ∀ φ ∈ (univ : Finset (α → Fin n)),
      (univ.image φ).card ∈ range (Fintype.card α + 1) := fun φ _ =>
    mem_range.2 (Nat.lt_succ_of_le (card_image_le.trans_eq card_univ))
  rw [← sum_fiberwise_of_maps_to hmap]
  have : ∀ k ∈ range (Fintype.card α + 1),
      (∑ φ ∈ univ.filter (fun φ : α → Fin n => (univ.image φ).card = k),
        ((n : ℝ) ^ (univ.image φ).card)⁻¹) ≤ (Fintype.card α : ℝ) ^ Fintype.card α := by
    intro k _
    have hn' : (0 : ℝ) < (n : ℝ) ^ k := by positivity
    rw [sum_congr rfl (g := fun _ => ((n : ℝ) ^ k)⁻¹)
      (fun φ hφ => by rw [(mem_filter.1 hφ).2]), sum_const, nsmul_eq_mul,
      ← div_eq_mul_inv, div_le_iff₀ hn']
    have h1 : (univ.filter (fun φ : α → Fin n => (univ.image φ).card = k)).card
        ≤ Fintype.card α ^ Fintype.card α * n ^ k := by
      refine (card_le_card (monotone_filter_right _ fun φ _ h => h.le)).trans ?_
      simpa using card_small_image_le (α := α) (β := Fin n) k
    exact_mod_cast h1
  refine (sum_le_sum this).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  exact le_rfl

/-- A polynomial in `log x` is eventually below a positive power of `x`. -/
lemma eventually_log_pow_le (C : ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, C * Real.log n ^ k ≤ (n : ℝ) ^ c := by
  have h := isLittleO_log_rpow_rpow_atTop (k : ℝ) hc
  have h' := h.def (c := (|C| + 1)⁻¹) (by positivity)
  have := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h'
  filter_upwards [this, Filter.eventually_ge_atTop 1] with n hn h1
  have h0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h1)
  have hp : (0 : ℝ) ≤ (n : ℝ) ^ c := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hp, Real.rpow_natCast] at hn
  have hC : (0 : ℝ) < |C| + 1 := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hC] at hn
  have h2 : C * Real.log n ^ k ≤ Real.log n ^ k * (|C| + 1) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((le_abs_self C).trans (by linarith)) (pow_nonneg h0 k)
  exact h2.trans hn

end KVWXColorability
