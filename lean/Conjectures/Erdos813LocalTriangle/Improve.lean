import Conjectures.Erdos813LocalTriangle.Mixed
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# The improvement step, equation (13)
-/

open Finset Classical

noncomputable section

namespace Erdos813LocalTriangle

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {A : ℕ}

omit [Fintype V] in
lemma sum_union_le (S T : Finset V) (f : V → ℕ) :
    ∑ x ∈ S ∪ T, f x ≤ ∑ x ∈ S, f x + ∑ x ∈ T, f x := by
  rw [← sum_union_inter]; exact Nat.le_add_right _ _

omit [Fintype V] in
lemma sum_biUnion_range_le (S : ℕ → Finset V) (f : V → ℕ) (J : ℕ) :
    ∑ x ∈ (range J).biUnion S, f x ≤ ∑ j ∈ range J, ∑ x ∈ S j, f x := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, biUnion_insert, sum_insert (by simp)]
    exact (sum_union_le _ _ _).trans (Nat.add_le_add_left ih _)

/-- The edges whose common selection size is at least `q^4 g^12` but not long. -/
theorem Good.middle (h : Good G A) {X : V → Finset V} (hX : ∀ u, X u ⊆ nb G u) {p L : ℕ}
    (hXe : ∀ u, Expands G p (X u)) (hL : ∀ u, ∀ z ∈ X u, LL G X u z ≤ L) {q g N : ℝ}
    (hq : 1 ≤ q) (hg : 1 ≤ g) (hA : (A : ℝ) = q ^ 8) (hN : N = Fintype.card V) (hN0 : 0 < N)
    (hΛ : (L : ℝ) ≤ q ^ 7 * g ^ 49) (hT : (TT G X : ℝ) ≤ N * (q ^ 18 * g ^ 48))
    (hp : q ^ 3 / g ≤ p) (R : V → Finset V) (hR : ∀ v, R v ⊆ nb G v)
    (hs : ∀ v, ∀ u ∈ R v, p * tt X v u ≤ 4 * A) (hl : ∀ v, ∀ u ∈ R v, q ^ 4 * g ^ 12 ≤ tt X v u) :
    ((∑ v, ∑ u ∈ R v, tt X v u ^ 2 : ℕ) : ℝ) ≤ N * (88 * (q ^ 18 * g ^ 43)) := by
  have hq0 : 0 < q := by linarith
  have hg0 : 0 < g := by linarith
  have hcard : ((∑ v, #(R v) : ℕ) : ℝ) ≤ N * (q ^ 10 * g ^ 24) := by
    have h1 := (card_rows_le G X R hR (q ^ 4 * g ^ 12) (by positivity) hl).trans hT
    refine le_of_mul_le_mul_right (h1.trans (le_of_eq ?_)) (by positivity : 0 < (q ^ 4 * g ^ 12) ^ 2)
    ring
  have hP2 := h.pairs_bound R hL (σ := q ^ 10 * g ^ 24) (K := 2 * (q ^ 24 * g ^ 41)) hN hN0 hΛ
    (by positivity) hcard (by
      rw [hA]
      calc 4 * ((q ^ 8) ^ 3) ^ 2 * (q ^ 7 * g ^ 49) ^ 2 * (q ^ 10 * g ^ 24)
          = 4 * (q ^ 72 * g ^ 122) := by ring
        _ ≤ 8 * (q ^ 72 * g ^ 123) := by gcongr <;> norm_num
        _ = _ := by ring)
  have h2 : (p : ℝ) ^ 2 * ((∑ v, ∑ u ∈ R v, tt X v u ^ 2 : ℕ) : ℝ) ≤
      80 * (A : ℝ) ^ 3 * N + 2 * P2 G X R := by
    rw [hN]; exact_mod_cast h.short_rows hX hXe R hR hs
  set T := ((∑ v, ∑ u ∈ R v, tt X v u ^ 2 : ℕ) : ℝ) with hTdef
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have hg1 : 1 ≤ g ^ 41 := one_le_pow₀ hg
  have key : (q ^ 3 / g) ^ 2 * T ≤ (q ^ 3 / g) ^ 2 * (N * (88 * (q ^ 18 * g ^ 43))) := by
    calc (q ^ 3 / g) ^ 2 * T ≤ (p : ℝ) ^ 2 * T := by gcongr
      _ ≤ _ := h2
      _ ≤ 80 * (q ^ 8) ^ 3 * N + 2 * (N * (2 * (q ^ 8) ^ 3 + 2 * (q ^ 24 * g ^ 41))) := by
          rw [hA] at hP2 ⊢; gcongr
      _ = N * (84 * (q ^ 24 * 1) + 4 * (q ^ 24 * g ^ 41)) := by ring
      _ ≤ N * (84 * (q ^ 24 * g ^ 41) + 4 * (q ^ 24 * g ^ 41)) := by gcongr
      _ = _ := by field_simp; ring
  exact le_of_mul_le_mul_left key (by positivity)

/-- Every remaining value lies in one of finitely many scales. -/
theorem exists_scale {τ t : ℝ} (ht : 1 ≤ t) (hτ : t ≤ τ) :
    ∃ j < ⌈τ⌉₊ + 1, τ / (64 * (2 ^ j : ℝ) ^ 6) ≤ t ∧ t ≤ τ / (2 ^ j : ℝ) ^ 6 := by
  have ht0 : 0 < t := by linarith
  obtain ⟨j, h1, h2⟩ := exists_nat_pow_near (x := τ / t) (y := 64)
    (by rwa [le_div_iff₀ ht0, one_mul]) (by norm_num)
  have e : ((2 : ℝ) ^ j) ^ 6 = 64 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  refine ⟨j, ?_, ?_, ?_⟩
  · have h3 : (j : ℝ) < 64 ^ j := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 64)
    have h4 : τ / t ≤ τ := div_le_self (by linarith) ht
    have h5 : (j : ℝ) < ⌈τ⌉₊ := (h3.trans_le (h1.trans h4)).trans_le (Nat.le_ceil _)
    have : j < ⌈τ⌉₊ := by exact_mod_cast h5
    omega
  · rw [e, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ ht0, pow_succ] at h2
    nlinarith
  · rw [e, le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ ht0] at h1
    linarith

/-- The bound on the square sum in (13), with `H = g^48` and `B = g`. -/
theorem Good.improve_TT (h : Good G A) {X : V → Finset V} (hX : ∀ u, X u ⊆ nb G u) {p D L : ℕ}
    (hXe : ∀ u, Expands G p (X u)) (hD : 1 ≤ D) (hdeg : ∀ u, ∀ z ∈ X u, #(X u ∩ nb G z) ≤ D)
    (hL : ∀ u, ∀ z ∈ X u, LL G X u z ≤ L) {q g N : ℝ} (hq : 1 ≤ q) (hg : 1 ≤ g)
    (hgq : g ^ 48 ≤ 2 * q ^ 14) (hA : (A : ℝ) = q ^ 8) (hN : N = Fintype.card V) (hN0 : 0 < N)
    (hp : q ^ 3 / g ≤ p) (hDle : (D : ℝ) ≤ q ^ 3 * g ^ 49) (hΛ : (L : ℝ) ≤ q ^ 7 * g ^ 49)
    (hT : (TT G X : ℝ) ≤ N * (q ^ 18 * g ^ 48)) :
    (TT G X : ℝ) ≤ N * (10 ^ 7 * (q ^ 18 * g ^ 47)) := by
  have hq0 : 0 < q := by linarith
  have hg0 : 0 < g := by linarith
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hp
  have hp1 : 1 ≤ p := by exact_mod_cast hp0
  have hsel := fun j : ℕ => h.select (p := p) hX hL hq hg (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ j)
    hA hN hN0 hΛ hT
  choose Y r Dj hDj hr hDjle hYs hYe hYd hcost using hsel
  set τ := q ^ 4 * g ^ 12 with hτ
  set J := ⌈τ⌉₊ + 1 with hJ
  let Sc : ℕ → V → Finset V := fun j => scaleRows G X p A q g (2 ^ j)
  have hScm : ∀ j v u, u ∈ Sc j v ↔ u ∈ nb G v ∧ p * tt X v u ≤ 4 * A ∧ 2 ≤ tt X v u ∧
      τ / (64 * (2 ^ j : ℝ) ^ 6) ≤ tt X v u ∧ (tt X v u : ℝ) ≤ τ / (2 ^ j : ℝ) ^ 6 :=
    fun j v u => mem_filter
  let R₁ : V → Finset V := fun v => (nb G v).filter fun u => tt X v u ≤ 1
  let R₂ : V → Finset V := fun v => (nb G v).filter fun u => 4 * A < p * tt X v u
  let R₃ : V → Finset V := fun v =>
    (nb G v).filter fun u => p * tt X v u ≤ 4 * A ∧ τ ≤ tt X v u
  let R₄ : V → Finset V := fun v => (range J).biUnion fun j => Y j v
  let R₅ : V → Finset V := fun v => (range J).biUnion fun j => Sc j v \ Y j v
  have hcov : ∀ v, nb G v ⊆ R₁ v ∪ (R₂ v ∪ (R₃ v ∪ (R₄ v ∪ R₅ v))) := by
    intro v u hu
    by_cases h1 : tt X v u ≤ 1
    · exact mem_union_left _ (mem_filter.2 ⟨hu, h1⟩)
    refine mem_union_right _ ?_
    by_cases h2 : 4 * A < p * tt X v u
    · exact mem_union_left _ (mem_filter.2 ⟨hu, h2⟩)
    refine mem_union_right _ ?_
    by_cases h3 : τ ≤ tt X v u
    · exact mem_union_left _ (mem_filter.2 ⟨hu, not_lt.1 h2, h3⟩)
    refine mem_union_right _ ?_
    have h4 : 2 ≤ tt X v u := by omega
    obtain ⟨j, hj, h5, h6⟩ := exists_scale (τ := τ) (t := tt X v u)
      (by exact_mod_cast not_lt.1 (fun a => h1 (Nat.le_of_lt_succ (by omega)))) (not_le.1 h3).le
    have hm : u ∈ Sc j v := (hScm j v u).2 ⟨hu, not_lt.1 h2, h4, h5, h6⟩
    by_cases h7 : u ∈ Y j v
    · exact mem_union_left _ (mem_biUnion.2 ⟨j, mem_range.2 hj, h7⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨j, mem_range.2 hj, mem_sdiff.2 ⟨hm, h7⟩⟩)
  let T : (V → Finset V) → ℕ := fun R => ∑ v, ∑ u ∈ R v, tt X v u ^ 2
  have hsplit : TT G X ≤ T R₁ + (T R₂ + (T R₃ + (T R₄ + T R₅))) := by
    simp only [T, TT, ← sum_add_distrib]
    refine sum_le_sum fun v _ => (sum_le_sum_of_subset (hcov v)).trans ?_
    refine (sum_union_le _ _ _).trans (Nat.add_le_add_left ?_ _)
    refine (sum_union_le _ _ _).trans (Nat.add_le_add_left ?_ _)
    refine (sum_union_le _ _ _).trans (Nat.add_le_add_left ?_ _)
    exact sum_union_le _ _ _
  have b1 : (T R₁ : ℝ) ≤ N * (2 * (q ^ 18 * g ^ 47)) := by
    have h1 : T R₁ ≤ Fintype.card V * (2 * A ^ 2) := by
      rw [← card_univ, ← smul_eq_mul (#univ), ← sum_const]
      refine sum_le_sum fun v _ => ?_
      calc ∑ u ∈ R₁ v, tt X v u ^ 2 ≤ #(R₁ v) * 1 := by
            rw [← smul_eq_mul]
            exact sum_le_card_nsmul _ _ _ fun u hu => pow_le_one₀ (Nat.zero_le _)
              (mem_filter.1 hu).2
        _ ≤ A * (A + 1) := by
            rw [mul_one]; exact (card_le_card (filter_subset _ _)).trans (h.card_nb v)
        _ ≤ _ := by have := Nat.le_self_pow two_ne_zero A; nlinarith
    calc (T R₁ : ℝ) ≤ N * (2 * (A : ℝ) ^ 2) := by rw [hN]; exact_mod_cast h1
      _ = N * (2 * (q ^ 16 * 1)) := by rw [hA]; ring
      _ ≤ _ := by
          gcongr
          · norm_num
          · exact one_le_pow₀ hg
  have b2 : (T R₂ : ℝ) ≤ N * (200000 * (q ^ 18 * g ^ 47)) := by
    have hlong := h.long_sum hX hXe hp1 hD hdeg hN (by positivity) hp hDle
    have h1 : T R₂ ≤ ∑ v, ∑ u ∈ nb G v,
        if 4 * A < p * #(X u ∩ nb G v) then #(X u ∩ nb G v) ^ 2 else 0 := by
      refine sum_le_sum fun v _ => ?_
      rw [sum_filter]
      refine sum_le_sum fun u _ => ?_
      have h3 : tt X v u ≤ #(X u ∩ nb G v) := card_le_card fun x hx => by
        obtain ⟨h1, h2⟩ := mem_inter.1 hx
        exact mem_inter.2 ⟨h2, hX v h1⟩
      split_ifs with c1 c2
      · gcongr
      · exact absurd (c1.trans_le (Nat.mul_le_mul_left _ h3)) c2
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    have hg3 : g ^ 3 ≤ 2 * q ^ 2 := by
      refine le_of_pow_le_pow_left₀ (n := 16) (by norm_num) (by positivity) ?_
      calc (g ^ 3) ^ 16 = g ^ 48 := by ring
        _ ≤ 2 * q ^ 14 := hgq
        _ ≤ 2 ^ 16 * q ^ 32 := by gcongr <;> norm_num
        _ = _ := by ring
    calc (T R₂ : ℝ) ≤ _ := by exact_mod_cast h1
      _ ≤ _ := hlong
      _ = N * (10 ^ 5 * (q ^ 16 * g ^ 47) * g ^ 3) := by rw [hA]; field_simp
      _ ≤ N * (10 ^ 5 * (q ^ 16 * g ^ 47) * (2 * q ^ 2)) := by gcongr
      _ = _ := by ring
  have b3 : (T R₃ : ℝ) ≤ N * (88 * (q ^ 18 * g ^ 47)) := by
    refine (h.middle hX hXe hL hq hg hA hN hN0 hΛ hT hp R₃ (fun v => filter_subset _ _)
      (fun v u hu => (mem_filter.1 hu).2.1) fun v u hu => (mem_filter.1 hu).2.2).trans ?_
    gcongr; norm_num
  have b4 : (T R₄ : ℝ) ≤ N * (1030 * (q ^ 18 * g ^ 47)) := by
    refine (h.retained hX hXe hD hdeg hq hg hA hN hN0 hT hp hDle J Y r Dj
      (fun j u => (hYs j u).trans (filter_subset _ _))
      (fun j u v hv => ((hScm j u v).1 (hYs j u hv)).2.1) hYe hDj hYd hr hDjle).trans ?_
    gcongr; norm_num
  have b5 : (T R₅ : ℝ) ≤ N * (6800000 * (q ^ 18 * g ^ 47)) := by
    have h1 : T R₅ ≤ ∑ j ∈ range J, ∑ v, ∑ u ∈ Sc j v \ Y j v, tt X v u ^ 2 := by
      rw [sum_comm]
      exact sum_le_sum fun v _ => sum_biUnion_range_le _ _ _
    calc (T R₅ : ℝ) ≤ ∑ j ∈ range J, ((∑ v, ∑ u ∈ Sc j v \ Y j v, tt X v u ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ ≤ ∑ j ∈ range J, N * (3400000 * (q ^ 18 * g ^ 34)) * (1 / 2 ^ j) :=
          sum_le_sum fun j _ => (hcost j).trans (le_of_eq (by ring))
      _ = N * (3400000 * (q ^ 18 * g ^ 34)) * ∑ j ∈ range J, 1 / 2 ^ j := by rw [mul_sum]
      _ ≤ N * (3400000 * (q ^ 18 * g ^ 47)) * 2 := by
          refine mul_le_mul ?_ (sum_half_le J) (sum_nonneg fun _ _ => by positivity) (by positivity)
          gcongr; norm_num
      _ = _ := by ring
  have hpos : 0 ≤ N * (q ^ 18 * g ^ 47) := by positivity
  have h6 : (TT G X : ℝ) ≤ T R₁ + (T R₂ + (T R₃ + (T R₄ + T R₅))) := by exact_mod_cast hsplit
  linarith

/-- The bound on the number of edges in (13). -/
theorem Good.improve_MM (h : Good G A) {X : V → Finset V} (hX : ∀ u, X u ⊆ nb G u) {p : ℕ}
    (hXe : ∀ u, Expands G p (X u)) {q g N : ℝ} (hq : 1 ≤ q) (hg : 1 ≤ g)
    (hA : (A : ℝ) = q ^ 8) (hN : N = Fintype.card V) (hN0 : 0 < N) (hp : q ^ 3 / g ≤ p)
    (hT : (TT G X : ℝ) ≤ N * (10 ^ 7 * (q ^ 18 * g ^ 47))) :
    (MM G X : ℝ) ≤ N * (10 ^ 7 * (q ^ 14 * g ^ 47)) := by
  have hq0 : 0 < q := by linarith
  have hg0 : 0 < g := by linarith
  obtain ⟨P, h1, h2⟩ := h.edge_count hX hXe
  have h3 : (P : ℝ) ≤ N * (2 * q ^ 16 + 4473 * (q ^ 17 * g ^ 24)) := by
    refine solve_two hN0 (Nat.cast_nonneg _) (by positivity) (by positivity) ?_ hT ?_
    · have : (P : ℝ) ^ 2 ≤ N * (A : ℝ) ^ 2 * (P + TT G X) := by rw [hN]; exact_mod_cast h2
      rw [hA] at this
      exact this.trans (le_of_eq (by ring))
    · calc 2 * q ^ 16 * (10 ^ 7 * (q ^ 18 * g ^ 47)) = 20000000 * (q ^ 34 * g ^ 47) := by ring
        _ ≤ 4473 ^ 2 * (q ^ 34 * g ^ 48) := by gcongr <;> norm_num
        _ = _ := by ring
  have h4 : (p : ℝ) * MM G X ≤ 10 * (A : ℝ) ^ 2 * N + P := by rw [hN]; exact_mod_cast h1
  have key : q ^ 3 / g * MM G X ≤ q ^ 3 / g * (N * (10 ^ 7 * (q ^ 14 * g ^ 47))) := by
    calc q ^ 3 / g * MM G X ≤ p * MM G X := by gcongr
      _ ≤ _ := h4
      _ ≤ 10 * (q ^ 8) ^ 2 * N + N * (2 * q ^ 16 + 4473 * (q ^ 17 * g ^ 24)) := by
          rw [hA]; gcongr
      _ = N * (12 * (q ^ 16 * 1) + 4473 * (q ^ 17 * g ^ 24)) := by ring
      _ ≤ N * (12 * (q ^ 17 * g ^ 46) + 4473 * (q ^ 17 * g ^ 46)) := by
          gcongr <;> first | exact one_le_pow₀ hg | norm_num
      _ = N * (4485 * (q ^ 17 * g ^ 46)) := by ring
      _ ≤ N * (10 ^ 7 * (q ^ 17 * g ^ 46)) := by gcongr; norm_num
      _ = _ := by field_simp
  exact le_of_mul_le_mul_left key (by positivity)

end Erdos813LocalTriangle
