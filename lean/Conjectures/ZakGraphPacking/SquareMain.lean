import Conjectures.ZakGraphPacking.SquareLow
import Conjectures.ZakGraphPacking.SquareBoth
import Mathlib.Tactic.IntervalCases

/-!
# The square theorem and self-packing

* `square_theorem`: the sharp size bound `2 (n - s) + (s - 1) √s` for nonpacking pairs of maximum
  degree `n - s`, with the equality case.
* `square_equality_iff`: the pairs attaining the bound are exactly Żak's examples.
* `self_packing`: the large-order form of Żak's conjecture on packing a graph with itself.
-/

open Finset

namespace ZakGraphPacking

open SimpleGraph
open scoped Classical

universe u v

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {α β : Type*} [Fintype α] [Fintype β] {G : SimpleGraph α} {H : SimpleGraph β}

/-! ## The square theorem -/

lemma square_core_left {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : ℕ, ∀ (α : Type u) (β : Type v) [Fintype α] [Fintype β] (G : SimpleGraph α)
      (H : SimpleGraph β) (n s : ℕ), N ≤ n → Fintype.card α = n → Fintype.card β = n →
      G.maxDegree + s = n → H.maxDegree + s ≤ n → 2 ≤ s →
      (G.edgeFinset.card + H.edgeFinset.card : ℝ) ≤ (3 - ε) * n →
      (G.edgeFinset.card + H.edgeFinset.card : ℝ) ≤ 2 * (n - s) + (s - 1) * √s → ¬ Packs G H →
      ∃ m : ℕ, 2 ≤ m ∧ s = m ^ 2 ∧ StarCliques G s (m + 1) ∧ StarCliques H s (m + 1) := by
  obtain ⟨N1, hN1⟩ := size_theorem_suffices.{u, v} (γ := ε / 10) (by positivity) (by linarith)
  obtain ⟨N2, hN2⟩ := bollobas_eldridge_large.{u, v}
  obtain ⟨N3, hN3⟩ := square_low.{u, v} hε hε1 (b := ε / 10) (by positivity) (by linarith)
  obtain ⟨N4, hN4⟩ := square_both.{u, v} hε hε1
  obtain ⟨N5, hN5⟩ := exists_nat_ge (9 / ε)
  refine ⟨N1 + N2 + N3 + N4 + N5 + 1, ?_⟩
  intro α β _ _ G H n s hn cα cβ hG hH hs he hsq hno
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hGr : (G.maxDegree : ℝ) + s = n := by exact_mod_cast hG
  have hHr : (H.maxDegree : ℝ) + s ≤ n := by exact_mod_cast hH
  have dG := G.degree_le_maxDegree
  have dH := H.degree_le_maxDegree
  by_cases hs10 : (s : ℝ) ≤ ε / 10 * n
  · by_cases hs4 : 4 ≤ s
    · obtain ⟨v, hv⟩ := exists_max G (by omega)
      by_cases hb : (H.maxDegree : ℝ) ≤ (1 - ε / 10) * n
      · refine absurd (hN3 α β G H n v s (by omega) cα cβ (by omega) hs4 ?_
          (fun a => by have := dG a; omega) (fun a => by have := dH a; omega)
          (fun y => (Nat.cast_le.mpr (dH y)).trans hb) he hsq) hno
        have : 0 < ε * n := by positivity
        linarith
      · obtain ⟨w, hw⟩ := exists_max H (by omega)
        have hle : H.maxDegree ≤ n := by omega
        obtain ⟨h1, m, h2, h3, h4, h5⟩ := hN4 G H n v w s (n - H.maxDegree) (by omega) cα cβ
          (by omega) (by omega) hs4 (by omega) (by rw [Nat.cast_sub hle]; linarith) he hsq hno
        exact ⟨m, h2, h3, ⟨v, by omega, h4⟩, w, by omega, h5⟩
    · refine absurd (hN2 α β G H n (by omega) cα cβ (by omega) ?_) hno
      have s1 : (2 : ℝ) ≤ s := by exact_mod_cast hs
      have s2 : (s : ℝ) < 4 := by exact_mod_cast not_le.mp hs4
      have s3 : √(s : ℝ) < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
      have s4 : (s - 1 : ℝ) * √s < (s - 1) * 2 := by
        have : (0 : ℝ) < s - 1 := by linarith
        gcongr
      have s5 : (G.edgeFinset.card + H.edgeFinset.card + 2 : ℝ) < 2 * n := by linarith
      have s6 : G.edgeFinset.card + H.edgeFinset.card + 2 < 2 * n := by exact_mod_cast s5
      omega
  · refine absurd (hN1 α β G H n (by omega) cα cβ ?_ ?_) hno
    · rw [max_eq_left (by omega)]
      linarith
    · have : 9 / ε ≤ (n : ℝ) := hN5.trans (by exact_mod_cast (by omega : N5 ≤ n))
      rw [div_le_iff₀ hε] at this
      have : (G.edgeFinset.card + H.edgeFinset.card + 9 : ℝ) ≤ 3 * n := by linarith
      exact_mod_cast this

lemma StarCliques.card_edges_real {n s m : ℕ} (cα : Fintype.card α = n) (hs : 1 ≤ s)
    (h : StarCliques G s (m + 1)) : 2 * (G.edgeFinset.card : ℝ) = 2 * (n - s) + (s - 1) * m := by
  have h1 := h.card_edges (by omega) hs
  rw [cα, Nat.add_sub_cancel] at h1
  have h2 := congrArg (Nat.cast (R := ℝ)) h1
  push_cast [Nat.cast_sub hs] at h2
  linarith

/-- **Square theorem.** Fix `ε > 0`. For all large `n`, let `G, H` have order `n`, larger maximum
degree `n - s ≤ n - 2` and at most `(3 - ε) n` edges in total. If they do not pack then
`e(G) + e(H) ≥ 2 (n - s) + (s - 1) √s`, with equality exactly when `s = m ^ 2` for some `m ≥ 2`
and each graph is a star on `n - s + 1` vertices together with `m - 1` disjoint cliques of order
`m + 1`. -/
theorem square_theorem {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (α : Type u) (β : Type v) [Fintype α] [Fintype β] (G : SimpleGraph α)
      (H : SimpleGraph β) (n s : ℕ), N ≤ n → Fintype.card α = n → Fintype.card β = n →
      max G.maxDegree H.maxDegree + s = n → 2 ≤ s →
      (G.edgeFinset.card + H.edgeFinset.card : ℝ) ≤ (3 - ε) * n → ¬ Packs G H →
      2 * (n - s) + (s - 1) * √s ≤ (G.edgeFinset.card + H.edgeFinset.card : ℝ) ∧
      ((G.edgeFinset.card + H.edgeFinset.card : ℝ) = 2 * (n - s) + (s - 1) * √s ↔
        ∃ m : ℕ, 2 ≤ m ∧ s = m ^ 2 ∧ StarCliques G s (m + 1) ∧ StarCliques H s (m + 1)) := by
  have h0 : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨N1, hN1⟩ := square_core_left.{u, v} h0 (min_le_right _ _)
  obtain ⟨N2, hN2⟩ := square_core_left.{v, u} h0 (min_le_right _ _)
  refine ⟨N1 + N2, ?_⟩
  intro α β _ _ G H n s hn cα cβ hM hs he hno
  have he' : (G.edgeFinset.card + H.edgeFinset.card : ℝ) ≤ (3 - min ε 1) * n := by
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    linarith [min_le_left ε 1]
  have core : (G.edgeFinset.card + H.edgeFinset.card : ℝ) ≤ 2 * (n - s) + (s - 1) * √s →
      ∃ m : ℕ, 2 ≤ m ∧ s = m ^ 2 ∧ StarCliques G s (m + 1) ∧ StarCliques H s (m + 1) := by
    intro hsq
    rcases le_total H.maxDegree G.maxDegree with h | h
    · exact hN1 α β G H n s (by omega) cα cβ (by omega) (by omega) hs he' hsq hno
    · obtain ⟨m, h1, h2, h3, h4⟩ := hN2 β α H G n s (by omega) cβ cα (by omega) (by omega) hs
        (by rwa [add_comm]) (by rwa [add_comm]) fun h => hno h.symm
      exact ⟨m, h1, h2, h4, h3⟩
  have eq : (∃ m : ℕ, 2 ≤ m ∧ s = m ^ 2 ∧ StarCliques G s (m + 1) ∧ StarCliques H s (m + 1)) →
      (G.edgeFinset.card + H.edgeFinset.card : ℝ) = 2 * (n - s) + (s - 1) * √s := by
    rintro ⟨m, -, h2, h3, h4⟩
    have e1 := h3.card_edges_real cα (by omega)
    have e2 := h4.card_edges_real cβ (by omega)
    have e3 : √(s : ℝ) = m := by rw [h2]; push_cast; exact Real.sqrt_sq (Nat.cast_nonneg _)
    rw [e3]; linarith
  refine ⟨?_, fun h => core h.le, eq⟩
  by_contra hc
  have := eq (core (not_le.mp hc).le)
  linarith

/-- In the range of the square theorem, the nonpacking pairs attaining the bound are exactly the
stars with equal cliques at square deficits. -/
theorem square_equality_iff {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (α : Type u) (β : Type v) [Fintype α] [Fintype β] (G : SimpleGraph α)
      (H : SimpleGraph β) (n s : ℕ), N ≤ n → Fintype.card α = n → Fintype.card β = n →
      max G.maxDegree H.maxDegree + s = n → 2 ≤ s →
      (G.edgeFinset.card + H.edgeFinset.card : ℝ) ≤ (3 - ε) * n →
      ((¬ Packs G H ∧
        (G.edgeFinset.card + H.edgeFinset.card : ℝ) = 2 * (n - s) + (s - 1) * √s) ↔
        ∃ m : ℕ, 2 ≤ m ∧ s = m ^ 2 ∧ StarCliques G s (m + 1) ∧ StarCliques H s (m + 1)) := by
  obtain ⟨N, hN⟩ := square_theorem.{u, v} hε
  refine ⟨N + 200, ?_⟩
  intro α β _ _ G H n s hn cα cβ hM hs he
  refine ⟨fun h => (hN α β G H n s (by omega) cα cβ hM hs he h.1).2.mp h.2, ?_⟩
  rintro ⟨m, h1, h2, h3, h4⟩
  have e1 := h3.card_edges_real cα (by omega)
  have e2 := h4.card_edges_real cβ (by omega)
  have hno : ¬ Packs G H := by
    refine not_packs_starCliques h2 (by omega) ?_ h3 h4
    rw [cα]
    by_contra hc
    have a1 : (n : ℝ) < 2 * s := by exact_mod_cast not_le.mp hc
    have a2 : 10 ≤ m := by
      by_contra h
      have : m ^ 2 ≤ 9 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have a3 : (10 : ℝ) ≤ m := by exact_mod_cast a2
    have a4 : (2 : ℝ) ≤ s := by exact_mod_cast hs
    have a5 : (s - 1 : ℝ) * 10 ≤ (s - 1) * m := by
      have : (0 : ℝ) ≤ s - 1 := by linarith
      gcongr
    have a6 : 0 ≤ ε * n := by positivity
    linarith
  refine ⟨hno, (hN α β G H n s (by omega) cα cβ hM hs he hno).2.mpr ⟨m, h1, h2, h3, h4⟩⟩

/-! ## Packing a graph with itself -/

/-- Self-packing away from maximum degree `n`, on the vertex set `Fin n`. -/
lemma self_low {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) :
    ∃ N, ∀ n, N ≤ n → ∀ G _H : SimpleGraph (Fin n),
      ¬ ((∀ x, (G.degree x : ℝ) ≤ (1 - γ) * n) ∧ (∀ x, G.edgeFinset.card + G.degree x ≤ 2 * n) ∧
        ¬ Packs G G) := by
  refine eventually_not_of_seq (fun n G _ => _) ?_ ?_
  · rintro n G G' H H' ⟨e⟩ - ⟨a1, a2, a3⟩
    refine ⟨fun x => ?_, fun x => ?_, fun h => a3 (h.of_iso e e)⟩
    · rw [← e.symm.degree_eq x]; exact a1 _
    · rw [← e.symm.degree_eq x, card_edges_iso e]; exact a2 _
  · intro U n G _ hbig hG _ hp
    have gG : Good U n G := by
      refine ⟨hbig, hG, ?_⟩
      filter_upwards [hbig 1] with k hk
      rw [(G k).sum_degrees_eq_twice_card_edges]
      have := (hp k).2.1 ⟨0, hk⟩
      omega
    have dG : ∀ᶠ k in U, ∀ x, ((G k).degree x : ℝ) ≤ (1 - γ) * n k :=
      Filter.Eventually.of_forall fun k => (hp k).1
    obtain ⟨b1, -, b2⟩ := profiles_dichotomy gG gG h0 h1 dG dG
      (Filter.Eventually.of_forall fun k => (hp k).2.2)
    have b3 : ∀ I J, Supp U n G I → Supp U n G J → (I ∩ J).Nonempty := b2.elim id id
    have b4 : ∀ I, Supp U n G I → 2 ≤ I.card := by
      intro I hI
      by_contra hc
      have := card_pos.mpr (b1 I hI)
      obtain ⟨i, rfl⟩ := card_eq_one.mp (by omega : I.card = 1)
      obtain ⟨J, hJ, hiJ⟩ := gG.exists_supp_avoid h0 dG i
      obtain ⟨j, hj⟩ := b3 _ _ hI hJ
      rw [mem_inter, mem_singleton] at hj
      exact hiJ (hj.1 ▸ hj.2)
    obtain ⟨I, hI, -⟩ := gG.exists_supp_avoid h0 dG 0
    obtain ⟨i, hi⟩ := b1 I hI
    obtain ⟨ρ, hρ, hI'⟩ := hI
    obtain ⟨k, c1, c2, c3⟩ := ((hI' (i + 1)).and
      ((gG.edges_ge b4 (ε := ρ / 2) (by positivity)).and (hbig (i + 1)))).exists
    have c4 : (cls (G k) univ (i + 1) I).card ≤ (G k).degree ⟨i, by omega⟩ := by
      have := card_adjN (G k) i
      rw [degN, dite_eq_left (by omega : i < n k)] at this
      rw [← this]
      refine card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, ?_⟩
      have h2 : i ∈ prof (G k) (i + 1) v := by
        rw [(mem_filter.mp hv).2]; exact mem_filter.mpr ⟨hi, by omega⟩
      exact (mem_filter.mp h2).2
    have c5 := (hp k).2.1 ⟨i, by omega⟩
    have c6 : ((G k).edgeFinset.card : ℝ) + (cls (G k) univ (i + 1) I).card ≤ 2 * n k := by
      exact_mod_cast (Nat.add_le_add_left c4 _).trans c5
    have c7 : (0 : ℝ) < n k := by exact_mod_cast (by omega : 0 < n k)
    have c8 : 0 < ρ * n k := by positivity
    push_cast at c2
    linarith

lemma deficit_ge {s : ℕ} (hs : 2 ≤ s) (h : ((s : ℝ) - 1) * √s ≤ 4 * s - 12) : 7 ≤ s ∧ s ≤ 9 := by
  have r0 : 0 ≤ √(s : ℝ) := Real.sqrt_nonneg _
  have r1 : √(s : ℝ) * √s = s := Real.mul_self_sqrt (Nat.cast_nonneg _)
  constructor
  · by_contra hc
    have : s ≤ 6 := by omega
    generalize √(s : ℝ) = r at h r0 r1
    interval_cases s <;> norm_num at h r1 <;> nlinarith
  · by_contra hc
    have h1 : (10 : ℝ) ≤ s := by exact_mod_cast (by omega : 10 ≤ s)
    have h2 : 3 < √(s : ℝ) := Real.lt_sqrt_of_sq_lt (by linarith)
    have h3 : (√(s : ℝ) - 3) * (s - √s - 4) ≤ 0 := by nlinarith
    have h4 : 0 < (s : ℝ) - √s - 4 := by nlinarith
    have := mul_pos (by linarith : 0 < √(s : ℝ) - 3) h4
    linarith

/-- **Packing a graph with itself.** For all large `n`, a graph `F` of order `n` with
`e(F) + Δ(F) ≤ 2n - 6` fails to pack with itself exactly when it is the disjoint union of two
copies of `K₄` and a star on `n - 8` vertices. -/
theorem self_packing :
    ∃ N : ℕ, ∀ (α : Type u) [Fintype α] (F : SimpleGraph α) (n : ℕ), N ≤ n →
      Fintype.card α = n → F.edgeFinset.card + F.maxDegree + 6 ≤ 2 * n →
      (¬ Packs F F ↔ StarCliques F 9 4) := by
  obtain ⟨N1, hN1⟩ := self_low (γ := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨N2, hN2⟩ := square_theorem.{u, u} (ε := 1 / 2) (by norm_num)
  refine ⟨N1 + N2 + 100, fun α _ F n hn cα he => ⟨fun hno => ?_, fun h =>
    not_packs_starCliques (m := 3) (by norm_num) (by norm_num) (by omega) h h⟩⟩
  have dF := F.degree_le_maxDegree
  by_cases h4 : 4 * F.maxDegree ≤ 3 * n
  · exfalso
    obtain ⟨F', ⟨e⟩⟩ := exists_fin_iso F cα
    refine hN1 n (by omega) F' F' ⟨fun x => ?_, fun x => ?_, fun h => hno (h.of_iso e e)⟩
    · have h5 := dF (e.symm x)
      rw [← e.symm.degree_eq x]
      have h6 : (4 * F.degree (e.symm x) : ℝ) ≤ 3 * n := by exact_mod_cast (by omega)
      linarith
    · have h5 := dF (e.symm x)
      rw [← e.symm.degree_eq x, card_edges_iso e]
      omega
  obtain ⟨v, hv⟩ := exists_max F (by omega)
  have hlt : F.maxDegree < n := by
    rw [← hv, ← cα]; exact F.degree_lt_card_verts v
  have eF : F.maxDegree ≤ F.edgeFinset.card := by
    have := edges_del_single (G := F) v; omega
  obtain ⟨s, hs⟩ : ∃ s, F.maxDegree + s = n := ⟨n - F.maxDegree, by omega⟩
  have hs2 : 2 ≤ s := by omega
  have hsr : (F.maxDegree : ℝ) + s = n := by exact_mod_cast hs
  have her : (F.edgeFinset.card : ℝ) + F.maxDegree + 6 ≤ 2 * n := by exact_mod_cast he
  have h4r : (3 * n : ℝ) < 4 * F.maxDegree := by exact_mod_cast not_le.mp h4
  obtain ⟨b1, b2⟩ := hN2 α α F F n s (by omega) cα cα (by rw [max_self]; exact hs) hs2
    (by linarith) hno
  obtain ⟨s7, s9⟩ := deficit_ge hs2 (by linarith)
  by_cases h9 : s = 9
  · subst h9
    have r3 : √((9 : ℕ) : ℝ) = 3 := by
      rw [show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [r3] at b1 b2
    push_cast at b1 b2 hsr
    obtain ⟨m, -, h6, h7, -⟩ := b2.mp (by linarith)
    have : m = 3 := by
      have : m < 4 := by by_contra h; nlinarith
      interval_cases m <;> omega
    subst this
    exact h7
  · exfalso
    have cS := card_nonN F v
    have hl : HasLeaf F v := by
      by_contra h
      have := sum_nonN_of_no_leaf h
      omega
    obtain ⟨g, g1, -, g2, g3⟩ := indep_of_leaf rfl hno (v := v) hl (by omega) (by omega) (by omega)
    have sS := sum_nonN F v
    obtain ⟨a, ha, b, hb, hab, hadj⟩ := exists_nonadj (G := F) (T := nonN F v) (by
      have h5 : ∑ x ∈ nonN F v, dIn F (nonN F v) x ≤ ∑ x ∈ nonN F v, F.degree x :=
        sum_le_sum fun x _ => dIn_le_degree _ x
      have h6 : (nonN F v).card = s - 1 := by omega
      rw [h6]
      rcases (by omega : s = 7 ∨ s = 8) with rfl | rfl <;> omega)
    have h7 := g3 {a, b} (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption) (by
      intro x hx y hy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [F.irrefl, hadj, fun h => hadj h.symm, F.irrefl])
    rw [card_pair hab] at h7
    have h8 : (nonN F v).card * 3 ≤ (nonN F v).card * g := Nat.mul_le_mul_left _ (by omega)
    omega

/-- In particular `e(F) + Δ(F) ≤ 2n - 7` suffices for all large `n`. -/
theorem self_packing_suffices :
    ∃ N : ℕ, ∀ (α : Type u) [Fintype α] (F : SimpleGraph α) (n : ℕ), N ≤ n →
      Fintype.card α = n → F.edgeFinset.card + F.maxDegree + 7 ≤ 2 * n → Packs F F := by
  obtain ⟨N, hN⟩ := self_packing.{u}
  refine ⟨N, fun α _ F n hn cα he => ?_⟩
  by_contra hno
  have h := (hN α F n hn cα (by omega)).mp hno
  have h1 := h.card_edges (by norm_num) (by norm_num)
  obtain ⟨v, hv, -⟩ := h
  have := F.degree_le_maxDegree v
  omega

end

end ZakGraphPacking
