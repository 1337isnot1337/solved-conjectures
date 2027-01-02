import Conjectures.ChromaticTuranSecondLayer.Density
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The repeated classes

A dense graph with the properties `Good` has exactly `r` repeated twin classes, all of them of
size `n/r + o(n)`, and only `o(n)` further vertices.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset Filter
open scoped Classical Topology

variable {V : Type*} [Fintype V]

/-- The edge density `(r-1)/r`. -/
noncomputable def dens (r : ℕ) : ℝ := ((r : ℝ) - 1) / r

/-- The size of the twin class of `v`. -/
noncomputable def classCard (G : SimpleGraph V) (v : V) : ℕ := #(univ.filter fun u => Twin G u v)

lemma two_mul_edges_eq (G : SimpleGraph V) :
    2 * (edges G : ℝ) = ∑ v, (#(univ.filter fun w => G.Adj v w) : ℝ) := by
  rw [← quad_one]
  simp [quad, nsum]

/-- A clique indexed by `Fin r`. -/
def IsFrame {V : Type*} {r : ℕ} (G : SimpleGraph V) (c : Fin r → V) : Prop :=
  ∀ i j, i ≠ j → G.Adj (c i) (c j)

/-- The repeated classes, for a bound `u` on the number of vertices without twins. -/
theorem exists_classes {r s : ℕ} (hr : 1 ≤ r) {G : SimpleGraph V} (hG : Good r s G) {A δ u : ℝ}
    (hn : 0 < Fintype.card V)
    (he : dens r * (Fintype.card V : ℝ) ^ 2 / 2 - A * Fintype.card V ≤ edges G)
    (hu : (#(univ.filter fun v => ¬ Repeated G v) : ℝ) ≤ u)
    (hδ : 2 * A * Fintype.card V + 2 * u * Fintype.card V ≤ (δ * Fintype.card V) ^ 2)
    (hδ0 : 0 ≤ δ) (hδ1 : δ * r < 1) :
    ∃ c : Fin r → V, IsFrame G c ∧ (∀ i, Repeated G (c i)) ∧
      (∀ v, Repeated G v → ∃ i, Twin G v (c i)) ∧
      ∀ i, |(classCard G (c i) : ℝ) - Fintype.card V / r| ≤ δ * Fintype.card V := by
  let st : Setoid V := ⟨Twin G, Twin.refl G, Twin.symm, Twin.trans⟩
  let rep : V → V := fun v => (Quotient.mk st v).out
  have hrep : ∀ v, Twin G (rep v) v := fun v => Quotient.exact (Quotient.out_eq (Quotient.mk st v))
  have hrepeq : ∀ u v, Twin G u v → rep u = rep v := fun u v h => by
    have : Quotient.mk st u = Quotient.mk st v := Quotient.sound h
    simp only [rep, this]
  have hrepR : ∀ v, Repeated G v → Repeated G (rep v) := by
    rintro v ⟨w, hw, ht⟩
    by_cases h : rep v = w
    · exact ⟨v, fun h' => hw (by rw [← h, ← h']), hrep v⟩
    · exact ⟨w, Ne.symm h, (hrep v).trans ht⟩
  set R := univ.filter fun v => Repeated G v with hR
  set X := R.image rep with hX
  set n : ℝ := (Fintype.card V : ℝ) with hn'
  have hnpos : 0 < n := by rw [hn']; exact_mod_cast hn
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hXrep : ∀ x ∈ X, rep x = x ∧ Repeated G x := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
    exact ⟨hrepeq _ _ (hrep v), hrepR v (mem_filter.1 hv).2⟩
  have hXclique : G.IsNClique #X X := by
    refine ⟨fun a ha b hb hab => hG.joined a b (hXrep a ha).2 (hXrep b hb).2 fun h => hab ?_, rfl⟩
    rw [← (hXrep a ha).1, ← (hXrep b hb).1]; exact hrepeq _ _ h
  have hXr : #X ≤ r := by
    by_contra h
    exact (hG.adm.1.mono (show r + 1 ≤ #X by omega)) X hXclique
  have hfib : ∀ x ∈ X, R.filter (fun v => rep v = x) = univ.filter fun u => Twin G u x := by
    intro x hx
    ext v
    simp only [mem_filter, mem_univ, true_and, hR]
    constructor
    · rintro ⟨-, rfl⟩; exact (hrep v).symm
    · intro h
      obtain ⟨h1, h2⟩ := hXrep x hx
      refine ⟨?_, by rw [hrepeq _ _ h, h1]⟩
      obtain ⟨w, hw, ht⟩ := h2
      by_cases h3 : w = v
      · exact ⟨x, by rw [← h3]; exact hw.symm, h⟩
      · exact ⟨w, h3, h.trans ht⟩
  have hsum1 : ∑ x ∈ X, (classCard G x : ℝ) = n - #(univ.filter fun v => ¬ Repeated G v) := by
    have h1 : #R = ∑ x ∈ X, classCard G x := by
      rw [card_eq_sum_card_fiberwise (f := rep) (t := X) fun v hv => mem_image_of_mem _ hv]
      exact sum_congr rfl fun x hx => by rw [hfib x hx]; rfl
    have h2 : #R + #(univ.filter fun v => ¬ Repeated G v) = Fintype.card V := by
      rw [hR, card_filter_add_card_filter_not, card_univ]
    have h3 : (#R : ℝ) + #(univ.filter fun v => ¬ Repeated G v) = n := by
      rw [hn']; exact_mod_cast h2
    rw [← h3, h1]; push_cast; ring
  have hsum2 : 2 * (edges G : ℝ) ≤ n ^ 2 - ∑ x ∈ X, (classCard G x : ℝ) ^ 2 := by
    have h1 : ∀ v, (#(univ.filter fun w => G.Adj v w) : ℝ)
        ≤ n - if Repeated G v then (classCard G (rep v) : ℝ) else 0 := by
      intro v
      split_ifs with h
      · have h2 : #(univ.filter fun w => G.Adj v w) + classCard G (rep v) ≤ Fintype.card V := by
          rw [classCard, ← card_union_of_disjoint, ← card_univ]
          · exact card_le_card (subset_univ _)
          · rw [disjoint_filter]
            intro w _ hvw ht
            exact (((hrep v).symm.trans ht.symm)).not_adj hvw
        have : (#(univ.filter fun w => G.Adj v w) : ℝ) + classCard G (rep v) ≤ n := by
          rw [hn']; exact_mod_cast h2
        linarith
      · rw [sub_zero]
        rw [hn']; exact_mod_cast card_le_univ _
    rw [two_mul_edges_eq]
    refine (sum_le_sum fun v _ => h1 v).trans (le_of_eq ?_)
    rw [sum_sub_distrib, ← sum_filter]
    congr 1
    · simp [sq, hn']
    · rw [← sum_fiberwise_of_maps_to (s := univ.filter fun v => Repeated G v) (t := X) (g := rep)
        fun v hv => mem_image_of_mem _ hv]
      refine sum_congr rfl fun x hx => ?_
      rw [sum_congr rfl (g := fun _ => (classCard G x : ℝ)) fun v hv => by rw [(mem_filter.1 hv).2],
        sum_const, nsmul_eq_mul, hfib x hx]
      simp [classCard, sq]
  have hu0 : 0 ≤ u := (Nat.cast_nonneg _).trans hu
  have hmain : ∑ x ∈ X, ((classCard G x : ℝ) - n / r) ^ 2 + (r - #X : ℝ) * (n / r) ^ 2
      ≤ (δ * n) ^ 2 := by
    have h1 : ∑ x ∈ X, ((classCard G x : ℝ) - n / r) ^ 2 + (r - #X : ℝ) * (n / r) ^ 2
        = ∑ x ∈ X, (classCard G x : ℝ) ^ 2 - 2 * (n / r) * ∑ x ∈ X, (classCard G x : ℝ)
          + n ^ 2 / r := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul,
        ← mul_sum]
      field_simp; ring
    rw [h1, hsum1]
    have h2 : dens r * n ^ 2 = n ^ 2 - n ^ 2 / r := by unfold dens; field_simp
    have h3 : 2 * (n / r) * (n - #(univ.filter fun v => ¬ Repeated G v))
        ≥ 2 * (n / r) * (n - u) := by gcongr
    have h4 : 2 * (n / r) * (n - u) = 2 * (n ^ 2 / r) - 2 * n * u / r := by field_simp
    have h5 : 2 * n * u / r ≤ 2 * n * u := div_le_self (by positivity) hrR
    nlinarith
  have hXeq : #X = r := by
    by_contra h
    have h1 : (#X : ℝ) + 1 ≤ r := by
      have : #X + 1 ≤ r := by omega
      exact_mod_cast this
    have h2 : 0 ≤ ∑ x ∈ X, ((classCard G x : ℝ) - n / r) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h3 : (n / r) ^ 2 ≤ (δ * n) ^ 2 := by nlinarith [sq_nonneg (n / r)]
    have h4 : n / r ≤ δ * n := by
      refine le_of_sq_le_sq h3 (by positivity)
    rw [div_le_iff₀ (by linarith)] at h4
    nlinarith
  let e : Fin r ≃ X := (Fin.castOrderIso hXeq.symm).toEquiv.trans X.equivFin.symm
  refine ⟨fun i => e i, fun i j hij => hXclique.1 (e i).2 (e j).2 fun h => hij
    (e.injective (Subtype.ext h)), fun i => (hXrep _ (e i).2).2, fun v hv => ?_, fun i => ?_⟩
  · have : rep v ∈ X := mem_image_of_mem _ (mem_filter.2 ⟨mem_univ v, hv⟩)
    exact ⟨e.symm ⟨rep v, this⟩, by simpa using (hrep v).symm⟩
  · refine abs_le_of_sq_le_sq ?_ (by positivity)
    refine le_trans ?_ hmain
    have h1 := single_le_sum (f := fun x => ((classCard G x : ℝ) - n / r) ^ 2)
      (fun x _ => sq_nonneg _) (e i).2
    have h2 : 0 ≤ (r - #X : ℝ) * (n / r) ^ 2 := by rw [hXeq]; simp
    linarith

/-- For all large orders, a dense graph with the properties `Good` has `r` repeated classes of
nearly equal size and few further vertices. -/
theorem eventually_classes (r s : ℕ) (hr : 1 ≤ r) (A : ℝ) (hA : 0 ≤ A) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ * r < 1) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), n₀ ≤ Fintype.card V → Good r s G →
      dens r * (Fintype.card V : ℝ) ^ 2 / 2 - A * Fintype.card V ≤ edges G →
      ∃ c : Fin r → V, IsFrame G c ∧ (∀ i, Repeated G (c i)) ∧
        (∀ v, Repeated G v → ∃ i, Twin G v (c i)) ∧
        (∀ i, |(classCard G (c i) : ℝ) - Fintype.card V / r| ≤ δ * Fintype.card V) ∧
        (#(univ.filter fun v => ¬ Repeated G v) : ℝ) ≤ δ * Fintype.card V := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set ε : ℝ := min δ (δ ^ 2 / 4) with hε
  have hεpos : 0 < ε := lt_min hδ (by positivity)
  obtain ⟨D, hD⟩ := exists_nat_gt (8 * A / ε)
  set K : ℝ := ⌈16 * A * r ^ 2⌉₊ + singleBound r ⌈16 * A * r ^ 2⌉₊ D with hK
  have hK0 : 0 ≤ K := by positivity
  have hsqrt : ∀ n : ℝ, 0 ≤ n → 2 * √(A * n) ≤ n / (4 * r) + 4 * r * A := by
    intro n hn
    have h1 : √(A * n) ^ 2 = A * n := Real.sq_sqrt (by positivity)
    have h2 := sq_nonneg (√(A * n) - n / (4 * r))
    have h4 : √(A * n) ^ 2 = (4 * r * A) * (n / (4 * r)) := by rw [h1]; field_simp
    have h5 : 0 ≤ n / (4 * r) := by positivity
    have h6 : 0 ≤ 4 * r * A := by positivity
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, h4]
    nlinarith [sq_nonneg (n / (4 * r) - 4 * r * A)]
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max (max 1 (2 * K / ε)) (max (4 * A / δ ^ 2)
    (2 * r * (4 * r * A + 16 * A * r ^ 2))))
  refine ⟨n₀, fun V _ G hV hG he => ?_⟩
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hVn : (n₀ : ℝ) ≤ n := by rw [hn]; exact_mod_cast hV
  have hlt := hn₀.trans_le hVn
  simp only [max_lt_iff] at hlt
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hlt
  have hnpos : 0 < n := by linarith
  have hlarge : 0 < n / r - 2 * √(A * n) - 16 * A * r ^ 2 - n / (4 * r) := by
    have h5 := hsqrt n hnpos.le
    have h6 : n / r = 4 * (n / (4 * r)) := by field_simp
    have h7 : 4 * r * A + 16 * A * r ^ 2 < n / (2 * r) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have h8 : n / (2 * r) = 2 * (n / (4 * r)) := by field_simp; ring
    linarith
  have hfew := few_singles hr hG.adm.1 hG.sat hA D he hlarge
  have hu : (#(univ.filter fun v => ¬ Repeated G v) : ℝ) ≤ ε * n := by
    refine hfew.trans ?_
    rw [← hK]
    have h5 : K ≤ ε * n / 2 := by
      rw [div_lt_iff₀ hεpos] at h2; linarith
    have h6 : 4 * A * n / (D + 1) ≤ ε * n / 2 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hεpos] at hD
      nlinarith
    linarith
  have hε1 : ε ≤ δ := min_le_left _ _
  have hε2 : ε ≤ δ ^ 2 / 4 := min_le_right _ _
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ := exists_classes hr hG (δ := δ) (by rw [hn] at hnpos; exact_mod_cast hnpos) he hu
    (by
      rw [div_lt_iff₀ (by positivity)] at h3
      have h5 : ε * n * n ≤ δ ^ 2 / 4 * n * n := by gcongr
      rw [← hn]; nlinarith) hδ.le hδ1
  exact ⟨c, hc1, hc2, hc3, hc4, hu.trans (by gcongr)⟩

end ChromaticTuranSecondLayer
