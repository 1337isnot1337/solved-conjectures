import Conjectures.LatinSquareSymbolCoverage.Switching

/-!
# The edge probability estimate

Counting the rotations of `Switching.lean` gives: in a `p n`-regular graph all of whose cuts are
within `η n²` of the density `p ≥ δ`, a uniform perfect matching containing the specified pairs
`Q` contains a further edge with probability `(1 + O_δ(θ)) / (p n)`, `θ = η + (|Q|+1)/n`.
-/

namespace LatinSquareSymbolCoverage

open Finset

variable {n : ℕ}

/-- The number of arcs from `S` to `T` in the digraph `u → v` iff `u F(v) ∈ H`. -/
def arcs (H : Finset (Fin n × Fin n)) (F : Equiv.Perm (Fin n)) (S T : Finset (Fin n)) : ℕ :=
  ∑ a ∈ S, (T.filter fun b => (a, F b) ∈ H).card

lemma arcs_eq_edges (H : Finset (Fin n × Fin n)) (F : Equiv.Perm (Fin n)) (S T : Finset (Fin n)) :
    arcs H F S T = edges H S (T.map F.toEmbedding) := by
  rw [edges_eq_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [filter_map, card_map]
  rfl

lemma arcs_close {H : Finset (Fin n × Fin n)} {p η : ℝ} (h : Disc H p η) (F : Equiv.Perm (Fin n))
    (S T : Finset (Fin n)) : |(arcs H F S T : ℝ) - p * S.card * T.card| ≤ η * (n : ℝ) ^ 2 := by
  have := h S (T.map F.toEmbedding)
  rwa [card_map, ← arcs_eq_edges] at this

/-- Outneighbours of `u` among the free rows other than those in `E`: all but `|Q| + |E|`. -/
lemma card_out_bounds {H Q : Finset (Fin n × Fin n)} {d : ℕ} (hH : Regular H d)
    (F : Equiv.Perm (Fin n)) (u : Fin n) (E : Finset (Fin n)) :
    let S := (freeRows Q).filter fun v => (u, F v) ∈ H ∧ v ∉ E
    S.card ≤ d ∧ d ≤ S.card + (Q.card + E.card) := by
  intro S
  set N := (univ.filter fun y => (u, y) ∈ H).map F.symm.toEmbedding with hN
  have hNc : N.card = d := by rw [hN, card_map, hH.row]
  have hmem : ∀ v, v ∈ N ↔ (u, F v) ∈ H := by
    intro v
    simp [hN, mem_map_equiv]
  constructor
  · refine le_of_le_of_eq (card_le_card fun v hv => ?_) hNc
    exact (hmem v).2 (mem_filter.1 hv).2.1
  · have : N.card ≤ S.card + (Q.image Prod.fst ∪ E).card := by
      refine card_le_card_add_of fun v hv hnot => ?_
      rw [mem_union, not_or] at hnot
      exact mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hnot.1⟩, (hmem v).1 hv, hnot.2⟩
    have h2 : (Q.image Prod.fst ∪ E).card ≤ Q.card + E.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
    omega

lemma card_in_bounds {H Q : Finset (Fin n × Fin n)} {d : ℕ} (hH : Regular H d)
    (c : Fin n) (E : Finset (Fin n)) :
    let S := (freeRows Q).filter fun v => (v, c) ∈ H ∧ v ∉ E
    S.card ≤ d ∧ d ≤ S.card + (Q.card + E.card) := by
  intro S
  set N := univ.filter fun v => (v, c) ∈ H with hN
  have hNc : N.card = d := hH.col c
  constructor
  · refine le_of_le_of_eq (card_le_card fun v hv => ?_) hNc
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2.1⟩
  · have : N.card ≤ S.card + (Q.image Prod.fst ∪ E).card := by
      refine card_le_card_add_of fun v hv hnot => ?_
      rw [mem_union, not_or] at hnot
      exact mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hnot.1⟩, (mem_filter.1 hv).2, hnot.2⟩
    have h2 : (Q.image Prod.fst ∪ E).card ≤ Q.card + E.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
    omega

/-- The basic cut estimate: sets of nearly `p n` vertices span nearly `p³ n²` arcs. -/
lemma arcs_near {H : Finset (Fin n × Fin n)} {p η : ℝ} (h : Disc H p η) (F : Equiv.Perm (Fin n))
    (S T : Finset (Fin n)) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k : ℝ} (hk : k ≤ p * n)
    (hS : (S.card : ℝ) ≤ p * n) (hT : (T.card : ℝ) ≤ p * n)
    (hS' : p * n - k ≤ S.card) (hT' : p * n - k ≤ T.card) :
    p ^ 3 * (n : ℝ) ^ 2 - 2 * k * n - η * n ^ 2 ≤ arcs H F S T ∧
      (arcs H F S T : ℝ) ≤ p ^ 3 * (n : ℝ) ^ 2 + η * n ^ 2 := by
  have h1 := abs_le.1 (arcs_close h F S T)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hk0 : 0 ≤ k := by linarith
  have hST : (S.card : ℝ) * T.card ≤ (p * n) * (p * n) :=
    mul_le_mul hS hT (Nat.cast_nonneg _) (mul_nonneg hp0 hn)
  have hST' : (p * n - k) * (p * n - k) ≤ (S.card : ℝ) * T.card :=
    mul_le_mul hS' hT' (by linarith) (Nat.cast_nonneg _)
  have e1 : p * S.card * T.card ≤ p ^ 3 * (n : ℝ) ^ 2 := by
    calc p * S.card * T.card = p * ((S.card : ℝ) * T.card) := by ring
      _ ≤ p * ((p * n) * (p * n)) := mul_le_mul_of_nonneg_left hST hp0
      _ = _ := by ring
  have e2 : p ^ 3 * (n : ℝ) ^ 2 - 2 * k * n ≤ p * S.card * T.card := by
    have h3 : p * ((p * n - k) * (p * n - k)) ≤ p * S.card * T.card := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hST' hp0
    have h4 : p * p * k * n ≤ k * n := by
      have : p * p ≤ 1 := by nlinarith
      calc p * p * k * n = (p * p) * (k * n) := by ring
        _ ≤ 1 * (k * n) := mul_le_mul_of_nonneg_right this (mul_nonneg hk0 hn)
        _ = k * n := one_mul _
    have h5 : 0 ≤ p * k * k := mul_nonneg (mul_nonneg hp0 hk0) hk0
    nlinarith
  constructor
  · linarith
  · linarith

/-- The counts of forward and inverse rotations. -/
lemma card_fwd_bounds {H Q : Finset (Fin n × Fin n)} {d : ℕ} (hH : Regular H d) {p η θ : ℝ}
    (hD : Disc H p η) (hpd : (d : ℝ) = p * n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 < n)
    (hθ : η + ((Q.card : ℝ) + 1) / n ≤ θ) (hθp : 6 * θ ≤ p ^ 3) (x : Fin n)
    (F : Equiv.Perm (Fin n)) (hη : 0 ≤ η) :
    p ^ 4 * (n : ℝ) ^ 3 - 7 * θ * n ^ 3 ≤ (fwd H Q x F).card ∧
      ((fwd H Q x F).card : ℝ) ≤ p ^ 4 * (n : ℝ) ^ 3 + θ * n ^ 3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hθn : η * n + ((Q.card : ℝ) + 1) ≤ θ * n := by
    have := mul_le_mul_of_nonneg_right hθ hn'.le
    rwa [add_mul, div_mul_cancel₀ _ hn'.ne'] at this
  have hηθ : η ≤ θ := le_trans (le_add_of_nonneg_right (by positivity)) hθ
  have hθ0 : 0 ≤ θ := hη.trans hηθ
  have hq1 : (Q.card : ℝ) + 1 ≤ θ * n := le_trans (le_add_of_nonneg_left (by positivity)) hθn
  have hp3 : p ^ 3 ≤ p := by
    have : p ^ 2 ≤ 1 := pow_le_one₀ hp0 hp1
    calc p ^ 3 = p * p ^ 2 := by ring
      _ ≤ p * 1 := mul_le_mul_of_nonneg_left this hp0
      _ = p := mul_one p
  have hθp' : θ ≤ p := by linarith
  have hqp : (Q.card : ℝ) + 1 ≤ p * n := hq1.trans (mul_le_mul_of_nonneg_right hθp' hn'.le)
  set D1 := (freeRows Q).filter fun u => u ≠ x ∧ (x, F u) ∈ H with hD1
  set Din := (freeRows Q).filter fun w => (w, F x) ∈ H ∧ w ∉ ({x} : Finset (Fin n)) with hDin
  have hD1c : D1.card ≤ d ∧ d ≤ D1.card + (Q.card + 1) := by
    have := card_out_bounds (Q := Q) hH F x {x}
    have e : D1 = (freeRows Q).filter fun v => (x, F v) ∈ H ∧ v ∉ ({x} : Finset (Fin n)) := by
      refine filter_congr fun v _ => ?_
      rw [mem_singleton]; exact and_comm
    rw [e]
    simpa using this
  have hDinc : Din.card ≤ d ∧ d ≤ Din.card + (Q.card + 1) := by
    exact card_in_bounds (Q := Q) hH (F x) {x}
  have cast_bounds : ∀ S : Finset (Fin n), S.card ≤ d → d ≤ S.card + (Q.card + 1) →
      (S.card : ℝ) ≤ p * n ∧ p * n - ((Q.card : ℝ) + 1) ≤ S.card := by
    intro S h1 h2
    have h3 : (S.card : ℝ) ≤ d := by exact_mod_cast h1
    have h4 : (d : ℝ) ≤ S.card + ((Q.card : ℝ) + 1) := by exact_mod_cast h2
    constructor <;> linarith
  set a := p ^ 3 * (n : ℝ) ^ 2 with ha
  -- the count of completions of a given first step `u`
  have hcomp : ∀ u ∈ D1,
      a - 6 * θ * n ^ 2 ≤ ((((freeRows Q) ×ˢ (freeRows Q)).filter fun p =>
        p.1 ≠ x ∧ p.1 ≠ u ∧ p.2 ≠ x ∧ p.2 ≠ u ∧ p.2 ≠ p.1 ∧
        (u, F p.1) ∈ H ∧ (p.1, F p.2) ∈ H ∧ (p.2, F x) ∈ H).card : ℝ) ∧
      ((((freeRows Q) ×ˢ (freeRows Q)).filter fun p =>
        p.1 ≠ x ∧ p.1 ≠ u ∧ p.2 ≠ x ∧ p.2 ≠ u ∧ p.2 ≠ p.1 ∧
        (u, F p.1) ∈ H ∧ (p.1, F p.2) ∈ H ∧ (p.2, F x) ∈ H).card : ℝ) ≤ a + θ * n ^ 2 := by
    intro u _
    set Nu := (freeRows Q).filter fun v => (u, F v) ∈ H ∧ v ∉ (∅ : Finset (Fin n)) with hNu
    have hNuc : Nu.card ≤ d ∧ d ≤ Nu.card + (Q.card + 1) := by
      have h := card_out_bounds (Q := Q) hH F u ∅
      rw [card_empty, add_zero] at h
      exact ⟨h.1, h.2.trans (Nat.add_le_add_left (Nat.le_succ _) _)⟩
    obtain ⟨s1, s2⟩ := cast_bounds Nu hNuc.1 hNuc.2
    obtain ⟨t1, t2⟩ := cast_bounds Din hDinc.1 hDinc.2
    obtain ⟨l1, l2⟩ := arcs_near hD F Nu Din hp0 hp1 hqp s1 t1 s2 t2
    set B := ((freeRows Q) ×ˢ (freeRows Q)).filter fun p =>
        p.1 ≠ x ∧ p.1 ≠ u ∧ p.2 ≠ x ∧ p.2 ≠ u ∧ p.2 ≠ p.1 ∧
        (u, F p.1) ∈ H ∧ (p.1, F p.2) ∈ H ∧ (p.2, F x) ∈ H with hB
    set A := (Nu ×ˢ Din).filter fun p => (p.1, F p.2) ∈ H with hA
    have hAc : A.card = arcs H F Nu Din := by
      rw [hA, card_filter, sum_product]
      exact sum_congr rfl fun a _ => (card_filter _ _).symm
    have hBA : B.card ≤ A.card := by
      refine card_le_card fun p hp => ?_
      simp only [hB, hA, hNu, hDin, mem_filter, mem_product, mem_singleton, notMem_empty,
        not_false_eq_true, and_true] at hp ⊢
      obtain ⟨⟨m1, m2⟩, -, -, n2, -, -, e1, e2, e3⟩ := hp
      exact ⟨⟨⟨m1, e1⟩, m2, e3, n2⟩, e2⟩
    have hAB : A.card ≤ B.card + (({x, u} : Finset (Fin n)) ×ˢ (univ : Finset (Fin n))
        ∪ (univ : Finset (Fin n)) ×ˢ ({u} : Finset (Fin n))
        ∪ (univ : Finset (Fin n)).diag).card := by
      refine card_le_card_add_of fun p hp hnot => ?_
      simp only [hB, hA, hNu, hDin, mem_filter, mem_product, mem_singleton, notMem_empty,
        not_false_eq_true, and_true, mem_union, mem_insert, mem_univ, mem_diag, true_and,
        not_or] at hp hnot ⊢
      obtain ⟨⟨⟨m1, e1⟩, m2, e3, n2⟩, e2⟩ := hp
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hnot
      exact ⟨⟨m1, m2⟩, h1, h2, n2, h3, Ne.symm h4, e1, e2, e3⟩
    have hbad : (({x, u} : Finset (Fin n)) ×ˢ (univ : Finset (Fin n))
        ∪ (univ : Finset (Fin n)) ×ˢ ({u} : Finset (Fin n))
        ∪ (univ : Finset (Fin n)).diag).card ≤ 4 * n := by
      refine (card_union_le _ _).trans ?_
      have h1 := card_union_le (({x, u} : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)))
        ((univ : Finset (Fin n)) ×ˢ ({u} : Finset (Fin n)))
      have h2 : (({x, u} : Finset (Fin n))).card ≤ 2 := card_le_two
      rw [card_product, card_product, card_singleton, card_univ, Fintype.card_fin] at h1
      rw [diag_card, card_univ, Fintype.card_fin]
      have h3 := Nat.mul_le_mul_right n h2
      omega
    have c1 : (B.card : ℝ) ≤ arcs H F Nu Din := by rw [← hAc]; exact_mod_cast hBA
    have c2 : (arcs H F Nu Din : ℝ) ≤ B.card + 4 * n := by
      rw [← hAc]; exact_mod_cast hAB.trans (Nat.add_le_add_left hbad _)
    constructor
    · have h6 : (η * n + ((Q.card : ℝ) + 1)) * n ≤ θ * n * n :=
        mul_le_mul_of_nonneg_right hθn hn'.le
      have h7 : (n : ℝ) ≤ θ * n * n := by
        have : (1 : ℝ) ≤ θ * n := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) Q.card]) hq1
        calc (n : ℝ) = 1 * n := (one_mul _).symm
          _ ≤ θ * n * n := mul_le_mul_of_nonneg_right this hn'.le
      have h8 : 0 ≤ η * (n : ℝ) ^ 2 := by positivity
      nlinarith
    · have : η * (n : ℝ) ^ 2 ≤ θ * n ^ 2 := mul_le_mul_of_nonneg_right hηθ (sq_nonneg _)
      linarith
  have hsum : (fwd H Q x F).card = ∑ u ∈ D1, (((freeRows Q) ×ˢ (freeRows Q)).filter fun p =>
        p.1 ≠ x ∧ p.1 ≠ u ∧ p.2 ≠ x ∧ p.2 ≠ u ∧ p.2 ≠ p.1 ∧
        (u, F p.1) ∈ H ∧ (p.1, F p.2) ∈ H ∧ (p.2, F x) ∈ H).card := by
    rw [fwd, card_sigma]
  have hlo := sum_le_sum fun u hu => (hcomp u hu).1
  have hhi := sum_le_sum fun u hu => (hcomp u hu).2
  rw [sum_const, nsmul_eq_mul] at hlo hhi
  rw [hsum, Nat.cast_sum]
  obtain ⟨u1, u2⟩ := cast_bounds D1 hD1c.1 hD1c.2
  have ha0 : 0 ≤ a := by positivity
  have ha6 : 0 ≤ a - 6 * θ * n ^ 2 := by
    have := mul_le_mul_of_nonneg_right hθp (sq_nonneg (n : ℝ))
    linarith
  have e1 : p * (n : ℝ) * a = p ^ 4 * n ^ 3 := by rw [ha]; ring
  constructor
  · have h1 : (p * n - θ * n) * (a - 6 * θ * n ^ 2) ≤ (D1.card : ℝ) * (a - 6 * θ * n ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) ha6
    have h2 : 6 * θ * p * (n : ℝ) ^ 3 ≤ 6 * θ * n ^ 3 := by
      have : p * (6 * θ * (n : ℝ) ^ 3) ≤ 1 * (6 * θ * n ^ 3) :=
        mul_le_mul_of_nonneg_right hp1 (by positivity)
      linarith
    have h3 : θ * n * a ≤ θ * n ^ 3 := by
      have hp31 : p ^ 3 ≤ 1 := pow_le_one₀ hp0 hp1
      have : p ^ 3 * (θ * (n : ℝ) ^ 3) ≤ 1 * (θ * n ^ 3) :=
        mul_le_mul_of_nonneg_right hp31 (by positivity)
      calc θ * n * a = p ^ 3 * (θ * (n : ℝ) ^ 3) := by rw [ha]; ring
        _ ≤ 1 * (θ * n ^ 3) := this
        _ = _ := one_mul _
    have h4 : 0 ≤ 6 * θ * θ * (n : ℝ) ^ 3 := by positivity
    nlinarith
  · have h1 : (D1.card : ℝ) * (a + θ * n ^ 2) ≤ (p * n) * (a + θ * n ^ 2) :=
      mul_le_mul_of_nonneg_right u1 (by positivity)
    have h2 : p * θ * (n : ℝ) ^ 3 ≤ θ * n ^ 3 := by
      have : p * (θ * (n : ℝ) ^ 3) ≤ 1 * (θ * n ^ 3) :=
        mul_le_mul_of_nonneg_right hp1 (by positivity)
      linarith
    nlinarith

lemma card_bwd_bounds {H Q : Finset (Fin n × Fin n)} {d : ℕ} (hH : Regular H d) {p η θ : ℝ}
    (hD : Disc H p η) (hpd : (d : ℝ) = p * n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 < n)
    (hθ : η + ((Q.card : ℝ) + 1) / n ≤ θ) (hθp : 6 * θ ≤ p ^ 3) (x r : Fin n)
    (F : Equiv.Perm (Fin n)) (hη : 0 ≤ η) :
    p ^ 3 * (n : ℝ) ^ 2 - 5 * θ * n ^ 2 ≤ (bwd H Q x F r).card ∧
      ((bwd H Q x F r).card : ℝ) ≤ p ^ 3 * (n : ℝ) ^ 2 + θ * n ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hθn : η * n + ((Q.card : ℝ) + 1) ≤ θ * n := by
    have := mul_le_mul_of_nonneg_right hθ hn'.le
    rwa [add_mul, div_mul_cancel₀ _ hn'.ne'] at this
  have hηθ : η ≤ θ := le_trans (le_add_of_nonneg_right (by positivity)) hθ
  have hθ0 : 0 ≤ θ := hη.trans hηθ
  have hq1 : (Q.card : ℝ) + 1 ≤ θ * n := le_trans (le_add_of_nonneg_left (by positivity)) hθn
  have hp3 : p ^ 3 ≤ p := by
    have : p ^ 2 ≤ 1 := pow_le_one₀ hp0 hp1
    calc p ^ 3 = p * p ^ 2 := by ring
      _ ≤ p * 1 := mul_le_mul_of_nonneg_left this hp0
      _ = p := mul_one p
  have h2θ : 2 * θ ≤ p := by linarith
  have hqp : (Q.card : ℝ) + 2 ≤ p * n := by
    have h1 : 2 * θ * n ≤ p * n := mul_le_mul_of_nonneg_right h2θ hn'.le
    have : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
    linarith
  set S := (freeRows Q).filter fun v => (r, F v) ∈ H ∧ v ∉ ({x, r} : Finset (Fin n)) with hS
  set T := (freeRows Q).filter fun u => (u, F x) ∈ H ∧ u ∉ ({x, r} : Finset (Fin n)) with hT
  have h2 : ({x, r} : Finset (Fin n)).card ≤ 2 := card_le_two
  have hSc : S.card ≤ d ∧ d ≤ S.card + (Q.card + 2) := by
    have h := card_out_bounds (Q := Q) hH F r {x, r}
    exact ⟨h.1, h.2.trans (by rw [← hS]; omega)⟩
  have hTc : T.card ≤ d ∧ d ≤ T.card + (Q.card + 2) := by
    have h := card_in_bounds (Q := Q) hH (F x) {x, r}
    exact ⟨h.1, h.2.trans (by rw [← hT]; omega)⟩
  have cast_bounds : ∀ S : Finset (Fin n), S.card ≤ d → d ≤ S.card + (Q.card + 2) →
      (S.card : ℝ) ≤ p * n ∧ p * n - ((Q.card : ℝ) + 2) ≤ S.card := by
    intro S h1 h2
    have h3 : (S.card : ℝ) ≤ d := by exact_mod_cast h1
    have h4 : (d : ℝ) ≤ S.card + ((Q.card : ℝ) + 2) := by exact_mod_cast h2
    constructor <;> linarith
  obtain ⟨s1, s2⟩ := cast_bounds S hSc.1 hSc.2
  obtain ⟨t1, t2⟩ := cast_bounds T hTc.1 hTc.2
  obtain ⟨l1, l2⟩ := arcs_near hD F S T hp0 hp1 hqp s1 t1 s2 t2
  set A := (S ×ˢ T).filter fun p => (p.1, F p.2) ∈ H with hA
  have hAc : A.card = arcs H F S T := by
    rw [hA, card_filter, sum_product]
    exact sum_congr rfl fun a _ => (card_filter _ _).symm
  have hBA : (bwd H Q x F r).card ≤ A.card := by
    refine card_le_card_of_injOn Prod.swap (fun p hp => ?_) Prod.swap_injective.injOn
    simp only [bwd, hA, hS, hT, mem_coe, mem_filter, mem_product, mem_insert, mem_singleton,
      not_or, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    obtain ⟨⟨m1, m2⟩, n1, n2, n3, n4, -, e1, e2, e3⟩ := hp
    exact ⟨⟨⟨m2, e3, n3, n4⟩, m1, e1, n1, n2⟩, e2⟩
  have hAB : A.card ≤ (bwd H Q x F r).card + (univ : Finset (Fin n)).diag.card := by
    have : A.card ≤ ((bwd H Q x F r).image Prod.swap ∪ (univ : Finset (Fin n)).diag).card := by
      refine card_le_card fun p hp => ?_
      rw [mem_union, mem_image]
      by_cases h : p.1 = p.2
      · exact .inr (mem_diag.2 ⟨mem_univ _, h⟩)
      refine .inl ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [bwd, hA, hS, hT, mem_filter, mem_product, mem_insert, mem_singleton,
        not_or, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      obtain ⟨⟨⟨m2, e3, n3, n4⟩, m1, e1, n1, n2⟩, e2⟩ := hp
      exact ⟨⟨m1, m2⟩, n1, n2, n3, n4, h, e1, e2, e3⟩
    exact this.trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
  rw [diag_card, card_univ, Fintype.card_fin] at hAB
  have c1 : ((bwd H Q x F r).card : ℝ) ≤ arcs H F S T := by rw [← hAc]; exact_mod_cast hBA
  have c2 : (arcs H F S T : ℝ) ≤ (bwd H Q x F r).card + n := by
    rw [← hAc]; exact_mod_cast hAB
  constructor
  · have h6 : (η * n + ((Q.card : ℝ) + 1)) * n ≤ θ * n * n :=
      mul_le_mul_of_nonneg_right hθn hn'.le
    have h7 : (n : ℝ) ≤ θ * n * n := by
      have : (1 : ℝ) ≤ θ * n := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) Q.card]) hq1
      calc (n : ℝ) = 1 * n := (one_mul _).symm
        _ ≤ θ * n * n := mul_le_mul_of_nonneg_right this hn'.le
    have h8 : 0 ≤ η * (n : ℝ) ^ 2 := by positivity
    have h9 : 0 ≤ (Q.card : ℝ) * n := by positivity
    nlinarith
  · have : η * (n : ℝ) ^ 2 ≤ θ * n ^ 2 := mul_le_mul_of_nonneg_right hηθ (sq_nonneg _)
    linarith

/-- **Estimate (1).**  With `p = d/n ≥ δ` and `θ ≤ δ⁴/14`, a uniform perfect matching containing
`Q` contains the further edge `xy` with probability `(1 ± 28 θ / δ⁴) / d`. -/
theorem card_filter_edge {H Q : Finset (Fin n × Fin n)} {d : ℕ} (hH : Regular H d)
    {δ p η θ : ℝ} (hD : Disc H p η) (hpd : (d : ℝ) = p * n) (hδ : 0 < δ) (hδp : δ ≤ p)
    (hp1 : p ≤ 1) (hn : 0 < n) (hθ : η + ((Q.card : ℝ) + 1) / n ≤ θ) (hθ0 : θ ≤ δ ^ 4 / 14)
    (hη : 0 ≤ η) {x y : Fin n} (hx : x ∈ freeRows Q) (hy : y ∉ Q.image Prod.snd)
    (hxy : (x, y) ∈ H) :
    (((PMQ H Q).filter fun σ => σ x = y).card : ℝ) * d
        ≤ (1 + 28 * θ / δ ^ 4) * (PMQ H Q).card ∧
      (1 - 28 * θ / δ ^ 4) * (PMQ H Q).card
        ≤ (((PMQ H Q).filter fun σ => σ x = y).card : ℝ) * d := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : 0 ≤ p := hδ.le.trans hδp
  have hδ1 : δ ≤ 1 := hδp.trans hp1
  have hθn : (1 : ℝ) / n ≤ θ := by
    refine le_trans ?_ hθ
    have h1 : (1 : ℝ) / n ≤ ((Q.card : ℝ) + 1) / n := by
      gcongr
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    linarith
  have hθpos : 0 < θ := lt_of_lt_of_le (by positivity) hθn
  have hδ4 : δ ^ 4 ≤ p ^ 4 := pow_le_pow_left₀ hδ.le hδp 4
  have hδ3 : δ ^ 4 ≤ p ^ 3 := by
    refine le_trans ?_ (pow_le_pow_left₀ hδ.le hδp 3)
    calc δ ^ 4 = δ ^ 3 * δ := by ring
      _ ≤ δ ^ 3 * 1 := mul_le_mul_of_nonneg_left hδ1 (by positivity)
      _ = δ ^ 3 := mul_one _
  have h6 : 6 * θ ≤ p ^ 3 := by
    have : (0 : ℝ) ≤ δ ^ 4 := by positivity
    linarith
  set ε := 7 * θ / δ ^ 4 with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεh : ε ≤ 1 / 2 := by
    rw [hε, div_le_iff₀ (by positivity)]; linarith
  have hεδ : ε * δ ^ 4 = 7 * θ := by
    rw [hε, div_mul_cancel₀ _ (by positivity : δ ^ 4 ≠ 0)]
  have h7a : 7 * θ ≤ ε * p ^ 4 := hεδ ▸ mul_le_mul_of_nonneg_left hδ4 hε0
  have h7b : 7 * θ ≤ ε * p ^ 3 := hεδ ▸ mul_le_mul_of_nonneg_left hδ3 hε0
  set A := PMQ H Q with hA
  set A1 := A.filter fun σ => σ x = y with hA1
  set A0 := A.filter fun σ => ¬ σ x = y with hA0
  have hsplit : (A1.card : ℝ) + A0.card = A.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := A) fun σ => σ x = y
  have hsum : ((∑ F ∈ A1, (fwd H Q x F).card : ℕ) : ℝ)
      = ((∑ F ∈ A0, (bwd H Q x F (F.symm y)).card : ℕ) : ℝ) := by
    exact_mod_cast sum_fwd_eq_sum_bwd hx hy hxy
  rw [Nat.cast_sum, Nat.cast_sum] at hsum
  have hf := fun F => card_fwd_bounds hH hD hpd hp0 hp1 hn hθ h6 x F hη
  have hb := fun F => card_bwd_bounds hH hD hpd hp0 hp1 hn hθ h6 x (F.symm y) F hη
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  set P := p ^ 3 * (n : ℝ) ^ 2 with hP
  have hP0 : 0 < P := mul_pos (pow_pos (hδ.trans_le hδp) 3) hn2
  -- relative errors
  have f_lo : ∀ F, (1 - ε) * (P * (p * n)) ≤ ((fwd H Q x F).card : ℝ) := by
    intro F
    refine le_trans ?_ (hf F).1
    have := mul_le_mul_of_nonneg_right h7a (pow_nonneg hn'.le 3)
    have e : (1 - ε) * (P * (p * n)) = p ^ 4 * (n : ℝ) ^ 3 - ε * p ^ 4 * n ^ 3 := by
      rw [hP]; ring
    linarith
  have f_hi : ∀ F, ((fwd H Q x F).card : ℝ) ≤ (1 + ε) * (P * (p * n)) := by
    intro F
    refine le_trans (hf F).2 ?_
    have h1 : θ ≤ ε * p ^ 4 := by linarith
    have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hn'.le 3)
    have e : (1 + ε) * (P * (p * n)) = p ^ 4 * (n : ℝ) ^ 3 + ε * p ^ 4 * n ^ 3 := by
      rw [hP]; ring
    linarith
  have b_lo : ∀ F : Equiv.Perm (Fin n), (1 - ε) * P ≤ ((bwd H Q x F (F.symm y)).card : ℝ) := by
    intro F
    refine le_trans ?_ (hb F).1
    have h1 : 5 * θ ≤ ε * p ^ 3 := by linarith
    have := mul_le_mul_of_nonneg_right h1 hn2.le
    have e : (1 - ε) * P = p ^ 3 * (n : ℝ) ^ 2 - ε * p ^ 3 * n ^ 2 := by rw [hP]; ring
    linarith
  have b_hi : ∀ F : Equiv.Perm (Fin n), ((bwd H Q x F (F.symm y)).card : ℝ) ≤ (1 + ε) * P := by
    intro F
    refine le_trans (hb F).2 ?_
    have h1 : θ ≤ ε * p ^ 3 := by linarith
    have := mul_le_mul_of_nonneg_right h1 hn2.le
    have e : (1 + ε) * P = p ^ 3 * (n : ℝ) ^ 2 + ε * p ^ 3 * n ^ 2 := by rw [hP]; ring
    linarith
  have S1 := sum_le_sum (s := A1) fun F _ => f_lo F
  have S2 := sum_le_sum (s := A1) fun F _ => f_hi F
  have S3 := sum_le_sum (s := A0) fun F _ => b_lo F
  have S4 := sum_le_sum (s := A0) fun F _ => b_hi F
  rw [sum_const, nsmul_eq_mul] at S1 S2 S3 S4
  have I1 : (A1.card : ℝ) * ((1 - ε) * d) ≤ A0.card * (1 + ε) := by
    refine le_of_mul_le_mul_right ?_ hP0
    have : (A1.card : ℝ) * ((1 - ε) * (P * (p * n))) ≤ A0.card * ((1 + ε) * P) :=
      S1.trans (hsum.le.trans S4)
    rw [hpd]; linarith
  have I2 : (A0.card : ℝ) * (1 - ε) ≤ A1.card * ((1 + ε) * d) := by
    refine le_of_mul_le_mul_right ?_ hP0
    have : (A0.card : ℝ) * ((1 - ε) * P) ≤ A1.card * ((1 + ε) * (P * (p * n))) :=
      S3.trans (hsum.ge.trans S2)
    rw [hpd]; linarith
  have h28 : 28 * θ / δ ^ 4 = 4 * ε := by rw [hε]; ring
  rw [h28]
  have hA0e : (A0.card : ℝ) = A.card - A1.card := by linarith
  have hAc : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hA1c : (0 : ℝ) ≤ A1.card := Nat.cast_nonneg _
  have hdθ : 1 ≤ (d : ℝ) * (θ / δ) := by
    rw [hpd, mul_div_assoc', le_div_iff₀ hδ, one_mul]
    have h1 : 1 ≤ θ * n := by rwa [div_le_iff₀ hn'] at hθn
    calc δ ≤ p := hδp
      _ = p * 1 := (mul_one p).symm
      _ ≤ p * (θ * n) := mul_le_mul_of_nonneg_left h1 hp0
      _ = p * n * θ := by ring
  have hθδ : θ / δ ≤ ε := by
    rw [hε, div_le_div_iff₀ hδ (by positivity)]
    have h1 : δ ^ 4 ≤ δ := pow_le_of_le_one hδ.le hδ1 (by norm_num)
    calc θ * δ ^ 4 ≤ θ * δ := mul_le_mul_of_nonneg_left h1 hθpos.le
      _ ≤ 7 * θ * δ := by
          have : 0 ≤ θ * δ := by positivity
          linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  constructor
  · -- upper bound
    have h1 : (A1.card : ℝ) * d * (1 - ε) ≤ (1 + ε) * A.card := by
      rw [hA0e] at I1
      have : 0 ≤ (A1.card : ℝ) * (1 + ε) := mul_nonneg hA1c (by linarith)
      linarith
    have h2 : (1 + ε) * (A.card : ℝ) ≤ (1 + 4 * ε) * A.card * (1 - ε) := by
      have : 0 ≤ ε * (2 - 4 * ε) := mul_nonneg hε0 (by linarith)
      have := mul_nonneg this hAc
      linarith
    exact le_of_mul_le_mul_right (h1.trans h2) (by linarith)
  · have h1 : (1 - ε) * (A.card : ℝ) ≤ (A1.card : ℝ) * d * (1 + ε + θ / δ) := by
      rw [hA0e] at I2
      have h3 : (A1.card : ℝ) * 1 ≤ A1.card * ((d : ℝ) * (θ / δ)) :=
        mul_le_mul_of_nonneg_left hdθ hA1c
      have h4 : 0 ≤ (A1.card : ℝ) * ε := mul_nonneg hA1c hε0
      linarith
    have h2 : (1 - 4 * ε) * (A.card : ℝ) * (1 + ε + θ / δ) ≤ (1 - ε) * A.card := by
      have h5 : (1 - 4 * ε) * (1 + ε + θ / δ) ≤ 1 - ε := by
        have h6 : 0 ≤ θ / δ := by positivity
        have h7 : ε * (θ / δ) ≥ 0 := mul_nonneg hε0 h6
        nlinarith
      have := mul_le_mul_of_nonneg_right h5 hAc
      linarith
    have h3 : 0 < 1 + ε + θ / δ := by
      have : 0 ≤ θ / δ := by positivity
      linarith
    exact le_of_mul_le_mul_right (h2.trans h1) h3

end LatinSquareSymbolCoverage
