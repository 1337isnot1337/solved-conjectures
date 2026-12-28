-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosVertexCriticalOrientations.Proof_balanced.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosVertexCriticalOrientations

open Prove2MeErdosVertexCriticalOrientations

namespace Prove2MeErdosVertexCriticalOrientations.Proof_balanced

lemma tg_map {α β : Type*} (R : α → α → Prop) (S : β → β → Prop) (f : α → β)
    (h : ∀ x y, R x y → S (f x) (f y)) (x y : α) (hxy : Relation.TransGen R x y) :
    Relation.TransGen S (f x) (f y) := by
  induction hxy with
  | single h1 => exact Relation.TransGen.single (h _ _ h1)
  | tail _ h2 ih => exact ih.tail (h _ _ h2)

lemma rank_acyc {V : Type*} (R : V → V → Prop) (r : V → ℕ) (h : ∀ x y, R x y → r x < r y) (v : V) :
    ¬ Relation.TransGen R v v := by
  intro hv
  have : ∀ x y, Relation.TransGen R x y → r x < r y := by
    intro x y hxy
    induction hxy with
    | single h1 => exact h _ _ h1
    | tail _ h2 ih => exact ih.trans (h _ _ h2)
  exact lt_irrefl _ (this v v hv)

lemma dicolor_ne {V : Type*} {k : ℕ} (a : Fin k) (D : V → V → Prop) (c : V → Fin k)
    (hc : ∀ v, c v ≠ a)
    (h : ∀ v, ¬ Relation.TransGen (fun x y => D x y ∧ c x = c y) v v) : Dicolorable D (k-1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := a.isLt; omega⟩
  refine ⟨fun v => (finSuccAboveEquiv a).symm ⟨c v, hc v⟩, fun v hv => h v ?_⟩
  refine tg_map _ _ id ?_ _ _ hv
  rintro x y ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  have := (finSuccAboveEquiv a).symm.injective h2
  simpa using this

lemma recolor {k : ℕ} (a : Fin k) (φ : Fin k → Fin k) (hφ : ∀ x, φ x ≠ a)
    (D : Fin k × Fin k → Fin k × Fin k → Prop) (hD : ∀ u v, D u v → u.1 ≠ v.1)
    (h : ∀ x x' y, φ x = φ x' → y.1 = φ x → D (a,x) y → D y (a,x') → False) :
    Dicolorable D (k-1) := by
  classical
  refine dicolor_ne a D (fun z => if z.1 = a then φ z.2 else z.1) ?_ ?_
  · intro v
    split_ifs with h1
    · exact hφ _
    · exact h1
  · refine rank_acyc _ (fun z => if z.1 = a then 1 else if ∃ x, φ x = z.1 ∧ D (a,x) z then 2 else 0) ?_
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨h1, h2⟩
    have h3 := hD _ _ h1
    dsimp only at h2 h3 ⊢
    by_cases hx : x1 = a
    · subst hx
      have hy : y1 ≠ x1 := fun h => h3 h.symm
      rw [if_pos rfl, if_neg hy] at h2
      rw [if_pos rfl, if_neg hy, if_pos ⟨x2, h2, h1⟩]
      norm_num
    · by_cases hy : y1 = a
      · subst hy
        rw [if_neg hx, if_pos rfl] at h2
        rw [if_pos rfl, if_neg hx, if_neg]
        · norm_num
        · rintro ⟨x, h4, h5⟩
          exact h x y2 (x1, x2) (h4.trans h2) h4.symm h5 h1
      · rw [if_neg hx, if_neg hy] at h2
        exact absurd h2 h3

lemma del_color {k : ℕ} (hk : 2 ≤ k) (K : SimpleGraph (Fin k × Fin k))
    (hK : ∀ u v, K.Adj u v ↔ u.1 ≠ v.1) (v : Fin k × Fin k) :
    ∃ q : ℕ, q < k ∧ HasDichromaticNumber (K.induce {w : Fin k × Fin k | w ≠ v}) q := by
  classical
  obtain ⟨a, b⟩ := v
  have key : (k-1) ∈ {q : ℕ | ∀ D, Orientation (K.induce {w : Fin k × Fin k | w ≠ (a,b)}) D → Dicolorable D q} := by
    intro D hD
    obtain ⟨c0, hc0⟩ : ∃ c0 : Fin k, c0 ≠ a := by
      have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
      exact exists_ne a
    have := recolor a (fun x => if x = b then c0 else Equiv.swap a b x) (by
      intro x
      split_ifs with h
      · exact hc0
      · intro h1
        apply h
        have := congrArg (Equiv.swap a b) h1
        simpa using this)
      (fun x y => ∃ (hx : x ≠ (a,b)) (hy : y ≠ (a,b)), D ⟨x, hx⟩ ⟨y, hy⟩) (by
        rintro u w ⟨hu, hw, h⟩
        have := (hD ⟨u, hu⟩ ⟨w, hw⟩).1.2 (Or.inl h)
        exact (hK u w).1 this) (by
        rintro x x' y h1 h2 ⟨h3, h4, h5⟩ ⟨h6, h7, h8⟩
        have hx : x ≠ b := fun h => h3 (by rw [h])
        have hx' : x' ≠ b := fun h => h7 (by rw [h])
        rw [if_neg hx, if_neg hx'] at h1
        have := (Equiv.swap a b).injective h1
        subst this
        exact (hD _ _).2 ⟨h5, h8⟩)
    obtain ⟨c, hc⟩ := this
    refine ⟨fun x => c x.1, fun v hv => hc v.1 ?_⟩
    refine tg_map _ _ (fun x : {w : Fin k × Fin k | w ≠ (a,b)} => x.1) ?_ _ _ hv
    rintro x y ⟨h1, h2⟩
    exact ⟨⟨x.2, y.2, h1⟩, h2⟩
  have hex : ∃ q, q ∈ {q : ℕ | ∀ D, Orientation (K.induce {w : Fin k × Fin k | w ≠ (a,b)}) D → Dicolorable D q} := ⟨_, key⟩
  refine ⟨Nat.find hex, lt_of_le_of_lt (Nat.find_min' hex key) (by omega), Nat.find_spec hex, fun q hq => Nat.find_min' hex hq⟩

lemma kraft {k : ℕ} (hk : 1 ≤ k) (P Q : Fin k → Fin k → Prop) (hPQ : ∀ x y, ¬ (P x y ∧ Q x y))
    (h : ∀ x x', x ≠ x' → ∃ y, (P x y ∧ Q x' y) ∨ (P x' y ∧ Q x y)) [∀ x y, Decidable (P x y)] [∀ x y, Decidable (Q x y)] :
    (k:ℝ) * (Real.log k / Real.log 2) ≤ ∑ x, ∑ y, ((if P x y then (1:ℝ) else 0) + (if Q x y then 1 else 0)) := by
  classical
  let t : Fin k → Fin k → Finset Bool := fun x y => if P x y then {true} else if Q x y then {false} else Finset.univ
  have hdis : ∑ x, (Fintype.piFinset (t x)).card ≤ 2 ^ k := by
    rw [← Finset.card_biUnion]
    · refine (Finset.card_le_univ _).trans ?_
      simp
    · intro x _ x' _ hx
      rw [Function.onFun, Finset.disjoint_left]
      intro f hf hf'
      rw [Fintype.mem_piFinset] at hf hf'
      obtain ⟨y, h1 | h1⟩ := h x x' hx
      · have a1 := hf y
        have a2 := hf' y
        have h3 : ¬ P x' y := fun h => hPQ _ _ ⟨h, h1.2⟩
        simp [t, h1.1, h1.2, h3] at a1 a2
        simp [a1] at a2
      · have a1 := hf y
        have a2 := hf' y
        have h3 : ¬ P x y := fun h => hPQ _ _ ⟨h, h1.2⟩
        simp [t, h1.1, h1.2, h3] at a1 a2
        simp [a1] at a2
  set d : Fin k → ℝ := fun x => ∑ y, ((if P x y then (1:ℝ) else 0) + (if Q x y then 1 else 0)) with hd
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : ∀ x, ((Fintype.piFinset (t x)).card : ℝ) = Real.exp (k * Real.log 2 - d x * Real.log 2) := by
    intro x
    rw [Fintype.card_piFinset]
    push_cast
    have : ∀ y, ((t x y).card : ℝ) = Real.exp (Real.log 2 - ((if P x y then (1:ℝ) else 0) + (if Q x y then 1 else 0)) * Real.log 2) := by
      intro y
      have := hPQ x y
      by_cases h1 : P x y
      · have h2 : ¬ Q x y := fun h => this ⟨h1, h⟩
        simp [t, h1, h2]
      · by_cases h2 : Q x y
        · simp [t, h1, h2]
        · simp [t, h1, h2, Real.exp_log]
    rw [Finset.prod_congr rfl (fun y _ => this y), ← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
    simp [hd]
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have h2 : ∑ x, Real.exp (- d x * Real.log 2) ≤ 1 := by
    have h3 : ∑ x, ((Fintype.piFinset (t x)).card : ℝ) ≤ 2 ^ k := by exact_mod_cast hdis
    have h4 : (2:ℝ)^k = Real.exp (k * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h4] at h3
    have h5 : ∑ x, ((Fintype.piFinset (t x)).card : ℝ) = Real.exp (k * Real.log 2) * ∑ x, Real.exp (- d x * Real.log 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hcard, ← Real.exp_add]; congr 1; ring
    rw [h5] at h3
    have := Real.exp_pos (k * Real.log 2)
    nlinarith
  have h3 : ∀ x, 1 + Real.log k - d x * Real.log 2 ≤ k * Real.exp (- d x * Real.log 2) := by
    intro x
    have : (k:ℝ) * Real.exp (- d x * Real.log 2) = Real.exp (Real.log k - d x * Real.log 2) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hkpos]; congr 2; ring
    rw [this]
    have := Real.add_one_le_exp (Real.log k - d x * Real.log 2)
    linarith
  have h4 := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => h3 x)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul] at h4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  have h5 : (k:ℝ) * Real.log k ≤ (∑ x, d x) * Real.log 2 := by nlinarith
  rw [mul_div_assoc', div_le_iff₀ hl2]
  exact h5

lemma topo {V : Type*} [DecidableEq V] (R : V → V → Prop) (hR : ∀ v, ¬ Relation.TransGen R v v)
    (X : Finset V) (n : ℕ) (hn : X.card = n) :
    ∃ s : Fin n → V, Function.Injective s ∧ (∀ a, s a ∈ X) ∧ (∀ x ∈ X, ∃ a, s a = x) ∧
      ∀ a b, R (s a) (s b) → a < b := by
  classical
  let r : V → V → Prop := Relation.ReflTransGen R
  haveI : IsPartialOrder V r :=
    { refl := fun a => Relation.ReflTransGen.refl
      trans := fun a b c => Relation.ReflTransGen.trans
      antisymm := by
        intro a b h1 h2
        by_contra hne
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 h1 with h | h
        · exact hne h.symm
        · exact hR a (h.trans_left h2) }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
  letI : LinearOrder V :=
    { le := s
      le_refl := hs.refl
      le_trans := hs.trans
      le_antisymm := hs.antisymm
      le_total := hs.total
      toDecidableLE := Classical.decRel _ }
  refine ⟨X.orderEmbOfFin hn, (X.orderEmbOfFin hn).injective, fun a => X.orderEmbOfFin_mem hn a, ?_, ?_⟩
  · intro x hx
    have : x ∈ Set.range (X.orderEmbOfFin hn) := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  · intro a b hab
    have h1 : X.orderEmbOfFin hn a ≤ X.orderEmbOfFin hn b := hrs _ _ (Relation.ReflTransGen.single hab)
    have h2 : a ≤ b := (X.orderEmbOfFin hn).le_iff_le.1 h1
    refine lt_of_le_of_ne h2 ?_
    rintro rfl
    exact hR _ (Relation.TransGen.single hab)

lemma box_prob {E : Type*} [Fintype E] [DecidableEq E] (μ : E → Fin 3 → ℝ) (t : E → Finset (Fin 3))
    [DecidablePred fun f : E → Fin 3 => ∀ e, f e ∈ t e] :
    ∑ f : E → Fin 3, (∏ e, μ e (f e)) * (if ∀ e, f e ∈ t e then 1 else 0) = ∏ e, ∑ s ∈ t e, μ e s := by
  classical
  rw [Finset.prod_univ_sum]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext f
  simp [Fintype.mem_piFinset]

lemma box_T {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (part : V → Fin k)
    (p : V → V → ℝ) (hsymm : ∀ u v, p u v = p v u) (T : Finset (V × V))
    (hT : ∀ u v, (u,v) ∈ T → part u ≠ part v ∧ (v,u) ∉ T) :
    ∏ e : V × V, ∑ s ∈ Finset.univ.filter (fun s : Fin 3 => ¬(s = 1 ∧ part e.1 < part e.2 ∧ e ∈ T) ∧
        ¬(s = 2 ∧ part e.1 < part e.2 ∧ (e.2, e.1) ∈ T)), (if s = 0 then 1 - p e.1 e.2 else p e.1 e.2 / 2)
      = ∏ e ∈ T, (1 - p e.1 e.2 / 2) := by
  classical
  let G : V × V → ℝ := fun e => if part e.1 < part e.2 ∧ e ∈ T then 1 - p e.1 e.2 / 2 else 1
  let H : V × V → ℝ := fun e => if part e.1 < part e.2 ∧ (e.2, e.1) ∈ T then 1 - p e.1 e.2 / 2 else 1
  have h1 : ∀ e : V × V, ∑ s ∈ Finset.univ.filter (fun s : Fin 3 => ¬(s = 1 ∧ part e.1 < part e.2 ∧ e ∈ T) ∧
        ¬(s = 2 ∧ part e.1 < part e.2 ∧ (e.2, e.1) ∈ T)), (if s = 0 then 1 - p e.1 e.2 else p e.1 e.2 / 2)
        = G e * H e := by
    rintro ⟨u, v⟩
    rw [Finset.sum_filter, Fin.sum_univ_three]
    by_cases hlt : part u < part v
    · by_cases ha : (u,v) ∈ T
      · have hb := (hT u v ha).2
        simp [G, H, hlt, ha, hb]; ring
      · by_cases hb : (v,u) ∈ T
        · simp [G, H, hlt, ha, hb]; ring
        · simp [G, H, hlt, ha, hb]; ring
    · simp [G, H, hlt]; ring
  rw [Finset.prod_congr rfl (fun e _ => h1 e), Finset.prod_mul_distrib]
  have h2 : ∏ e, H e = ∏ e : V × V, H (e.2, e.1) := (Equiv.prod_comp (Equiv.prodComm V V) H).symm
  rw [h2, ← Finset.prod_mul_distrib]
  have h3 : ∀ e : V × V, G e * H (e.2, e.1) = if e ∈ T then 1 - p e.1 e.2 / 2 else 1 := by
    rintro ⟨u, v⟩
    by_cases ha : (u,v) ∈ T
    · have hne := (hT u v ha).1
      rcases lt_or_gt_of_ne hne with h | h
      · simp [G, H, ha, h, not_lt_of_gt h]
      · simp [G, H, ha, h, not_lt_of_gt h, hsymm v u]
    · simp [G, H, ha]
  rw [Finset.prod_congr rfl (fun e _ => h3 e)]
  simp [Finset.prod_ite_mem]

lemma random_orient {V ι : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (part : V → Fin k)
    (p : V → V → ℝ) (hsymm : ∀ u v, p u v = p v u) (h0 : ∀ u v, 0 ≤ p u v) (h1 : ∀ u v, p u v ≤ 1)
    (I : Finset ι) (T : ι → Finset (V × V))
    (hT : ∀ i ∈ I, ∀ u v, (u,v) ∈ T i → part u ≠ part v ∧ (v,u) ∉ T i)
    (M : ℝ) (hM : 0 < M) (hpM : ∑ e : V × V, p e.1 e.2 ≤ M)
    (hI : ∑ i ∈ I, ∏ e ∈ T i, (1 - p e.1 e.2/2) < 1/2) :
    ∃ D : V → V → Prop, (∀ u v, D u v → ¬ D v u) ∧ (∀ u v, D u v → part u ≠ part v) ∧
      (∀ i ∈ I, ∃ e ∈ T i, D e.1 e.2) ∧ (({e : V × V | D e.1 e.2}.ncard : ℝ) ≤ 2*M) := by
  classical
  let μ : V × V → Fin 3 → ℝ := fun e s => if s = 0 then 1 - p e.1 e.2 else p e.1 e.2 / 2
  have hμ0 : ∀ e s, 0 ≤ μ e s := by
    intro e s
    have := h0 e.1 e.2
    have := h1 e.1 e.2
    dsimp only [μ]
    split_ifs <;> linarith
  have hμ1 : ∀ e, ∑ s, μ e s = 1 := by
    intro e
    rw [Fin.sum_univ_three]
    simp [μ]; ring
  let w : (V × V → Fin 3) → ℝ := fun f => ∏ e, μ e (f e)
  have hw0 : ∀ f, 0 ≤ w f := fun f => Finset.prod_nonneg fun e _ => hμ0 _ _
  have hw1 : ∑ f, w f = 1 := by
    have := box_prob μ (fun _ => Finset.univ)
    simp only [Finset.mem_univ, implies_true, if_true, mul_one, hμ1, Finset.prod_const_one] at this
    exact this
  let t : ι → V × V → Finset (Fin 3) := fun i e => Finset.univ.filter (fun s : Fin 3 => ¬(s = 1 ∧ part e.1 < part e.2 ∧ e ∈ T i) ∧
        ¬(s = 2 ∧ part e.1 < part e.2 ∧ (e.2, e.1) ∈ T i))
  let bad : ι → (V × V → Fin 3) → ℝ := fun i f => if ∀ e, f e ∈ t i e then 1 else 0
  have hbad : ∀ i ∈ I, ∑ f, w f * bad i f = ∏ e ∈ T i, (1 - p e.1 e.2/2) := by
    intro i hi
    rw [← box_T part p hsymm (T i) (hT i hi)]
    exact box_prob μ (t i)
  let cnt : (V × V → Fin 3) → ℝ := fun f => ∑ e, ((if f e = 1 then (1:ℝ) else 0) + (if f e = 2 then 1 else 0))
  have hone : ∀ (e : V × V) (s : Fin 3), ∑ f, w f * (if f e = s then (1:ℝ) else 0) = μ e s := by
    intro e s
    have := box_prob μ (fun e' => if e' = e then {s} else Finset.univ)
    have h3 : ∀ f : V × V → Fin 3, (∀ e', f e' ∈ (if e' = e then ({s} : Finset (Fin 3)) else Finset.univ)) ↔ f e = s := by
      intro f
      constructor
      · intro h; simpa using h e
      · intro h e'
        by_cases he : e' = e
        · subst he; simp [h]
        · simp [he]
    simp only [h3] at this
    rw [this, Finset.prod_eq_single e]
    · simp
    · intro b _ hb
      simp [hb, hμ1]
    · simp
  have hcnt : ∑ f, w f * cnt f ≤ M := by
    have : ∑ f, w f * cnt f = ∑ e : V × V, p e.1 e.2 := by
      simp only [cnt, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [mul_add, Finset.sum_add_distrib, hone]
      simp [μ]
    rw [this]; exact hpM
  have htot : ∑ f, w f * (∑ i ∈ I, bad i f + cnt f / (2*M)) < ∑ f, w f * 1 := by
    have e1 : ∑ f, w f * (∑ i ∈ I, bad i f + cnt f / (2*M)) =
        ∑ i ∈ I, ∑ f, w f * bad i f + (∑ f, w f * cnt f) / (2*M) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    rw [e1, Finset.sum_congr rfl hbad]
    have : (∑ f, w f * cnt f) / (2*M) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    simp only [mul_one, hw1]
    linarith
  obtain ⟨f, _, hf⟩ := Finset.exists_lt_of_sum_lt htot
  have hf1 : ∑ i ∈ I, bad i f + cnt f / (2*M) < 1 := lt_of_mul_lt_mul_left hf (hw0 f)
  have hbad0 : ∀ i ∈ I, 0 ≤ bad i f := fun i _ => by dsimp only [bad]; split_ifs <;> norm_num
  have hcnt0 : 0 ≤ cnt f := Finset.sum_nonneg fun e _ => by split_ifs <;> norm_num
  refine ⟨fun u v => (part u < part v ∧ f (u,v) = 1) ∨ (part v < part u ∧ f (v,u) = 2), ?_, ?_, ?_, ?_⟩
  · rintro u v (⟨a1, a2⟩ | ⟨a1, a2⟩) (⟨b1, b2⟩ | ⟨b1, b2⟩)
    · exact lt_asymm a1 b1
    · rw [a2] at b2; exact absurd b2 (by decide)
    · rw [a2] at b2; exact absurd b2 (by decide)
    · exact lt_asymm a1 b1
  · rintro u v (⟨a1, a2⟩ | ⟨a1, a2⟩)
    · exact ne_of_lt a1
    · exact ne_of_gt a1
  · intro i hi
    by_contra hcon
    push Not at hcon
    have : bad i f = 1 := by
      dsimp only [bad]
      rw [if_pos]
      rintro ⟨u, v⟩
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a1, a2, a3⟩
        exact (hcon _ a3).1 a2 a1
      · rintro ⟨a1, a2, a3⟩
        exact (hcon _ a3).2 a2 a1
    have h5 := Finset.single_le_sum hbad0 hi
    have : 0 ≤ cnt f / (2*M) := by positivity
    linarith
  · have h6 : cnt f ≤ 2 * M := by
      have h5 := Finset.sum_nonneg hbad0
      have : cnt f / (2*M) ≤ 1 := by linarith
      rwa [div_le_one (by positivity)] at this
    refine le_trans ?_ h6
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
    push_cast
    have h7 : cnt f = ∑ e : V × V, ((if f e = 1 then (1:ℝ) else 0) + (if f (e.2,e.1) = 2 then 1 else 0)) := by
      dsimp only [cnt]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      exact (Equiv.sum_comp (Equiv.prodComm V V) (fun e => if f e = 2 then (1:ℝ) else 0)).symm
    rw [h7]
    refine Finset.sum_le_sum ?_
    rintro ⟨u, v⟩ _
    dsimp only
    have hi : ∀ (P Q R S : Prop) [Decidable P] [Decidable Q] [Decidable R] [Decidable S]
        [Decidable ((P ∧ Q) ∨ (R ∧ S))], (if (P ∧ Q) ∨ (R ∧ S) then (1:ℝ) else 0) ≤ (if Q then (1:ℝ) else 0) + (if S then 1 else 0) := by
      intro P Q R S _ _ _ _ _
      by_cases hQ : Q <;> by_cases hS : S <;> simp [hQ, hS] <;> split_ifs <;> norm_num
    exact hi _ _ _ _

lemma pair_common {k : ℕ} (D : Fin k × Fin k → Fin k × Fin k → Prop) (hD : ∀ u v, D u v → u.1 ≠ v.1)
    (has : ∀ u v, D u v → ¬ D v u)
    (hn : ¬ Dicolorable D (k-1)) (a b : Fin k) (hab : a ≠ b) (u v : Fin k) (huv : u ≠ v) :
    ∃ y, (D (a,u) (b,y) ∧ D (b,y) (a,v)) ∨ (D (a,v) (b,y) ∧ D (b,y) (a,u)) := by
  classical
  by_contra hcon
  push Not at hcon
  apply hn
  let v' := Equiv.swap u b v
  have hv' : v' ≠ b := by
    intro h
    have := congrArg (Equiv.swap u b) h
    simp [v'] at this
    exact huv this.symm
  let σ : Fin k → Fin k := fun x => Equiv.swap v' a (Equiv.swap u b x)
  have hσi : Function.Injective σ := (Equiv.swap v' a).injective.comp (Equiv.swap u b).injective
  have hσu : σ u = b := by
    simp only [σ, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hv'.symm hab.symm
  have hσv : σ v = a := by
    simp only [σ]
    exact Equiv.swap_apply_left _ _
  refine recolor a (fun x => if x = v then b else σ x) ?_ D hD ?_
  · intro x
    split_ifs with h
    · exact hab.symm
    · intro h1
      exact h (hσi (h1.trans hσv.symm))
  · rintro x x' ⟨y1, y2⟩ h1 h2 h3 h4
    dsimp only at h1 h2
    have hu : ∀ x, x ≠ v → σ x = b → x = u := fun x _ h => hσi (h.trans hσu.symm)
    by_cases hx : x = v
    · rw [if_pos hx] at h1 h2
      subst h2
      by_cases hx' : x' = v
      · subst hx; subst hx'; exact has _ _ h3 h4
      · rw [if_neg hx'] at h1
        have := hu x' hx' h1.symm
        subst hx; subst this
        exact (hcon y2).2 h3 h4
    · rw [if_neg hx] at h1 h2
      by_cases hx' : x' = v
      · rw [if_pos hx'] at h1
        have := hu x hx h1
        rw [h1] at h2
        subst h2; subst this; subst hx'
        exact (hcon y2).1 h3 h4
      · rw [if_neg hx'] at h1
        have := hσi h1
        subst this
        exact has _ _ h3 h4

lemma arcs_le_edges {V : Type*} [Fintype V] (J : SimpleGraph V) (D : V → V → Prop) (hD : Orientation J D) :
    J.edgeSet.ncard = {e : V × V | D e.1 e.2}.ncard := by
  classical
  symm
  refine Set.ncard_congr (fun e _ => s(e.1, e.2)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ h
    exact (hD u v).1.2 (Or.inl h)
  · rintro ⟨u, v⟩ ⟨u', v'⟩ h h' he
    simp only [Set.mem_ofPred_eq] at h h'
    rw [Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only at h1 h2; rw [h1, h2]
    · dsimp only at h1 h2; subst h1; subst h2; exact absurd ⟨h, h'⟩ (hD _ _).2
  · intro e
    refine Sym2.ind ?_ e
    intro u v h
    rcases (hD u v).1.1 h with h | h
    · exact ⟨(u,v), h, rfl⟩
    · exact ⟨(v,u), h, Sym2.eq_swap⟩

lemma lower {k : ℕ} (hk : 2 ≤ k) (K J : SimpleGraph (Fin k × Fin k))
    (hK : ∀ u v, K.Adj u v ↔ u.1 ≠ v.1) (hJ : J ≤ K) (hJk : HasDichromaticNumber J k) :
    (Nat.choose k 2 : ℝ) * (k : ℝ) * (Real.log k / Real.log 2) ≤ (J.edgeSet.ncard : ℝ) := by
  classical
  have h1 : ¬ ∀ D, Orientation J D → Dicolorable D (k-1) := by
    intro h
    have := hJk.2 h
    omega
  push Not at h1
  obtain ⟨D, hD, hn⟩ := h1
  have hDc : ∀ u v, D u v → u.1 ≠ v.1 := fun u v h => (hK u v).1 (hJ ((hD u v).1.2 (Or.inl h)))
  have has : ∀ u v, D u v → ¬ D v u := fun u v h h' => (hD u v).2 ⟨h, h'⟩
  let F : Fin k → Fin k → ℝ := fun a b => ∑ x, ∑ y, if D (a,x) (b,y) then (1:ℝ) else 0
  have hF : ∀ a b, a ≠ b → (k:ℝ) * (Real.log k / Real.log 2) ≤ F a b + F b a := by
    intro a b hab
    have := kraft (by omega) (fun x y => D (a,x) (b,y)) (fun x y => D (b,y) (a,x))
      (fun x y h => has _ _ h.1 h.2) (fun x x' hx => pair_common D hDc has hn a b hab x x' hx)
    refine this.trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, F]
    congr 1
    exact Finset.sum_comm
  rw [arcs_le_edges J D hD]
  have hcount : (({e : (Fin k × Fin k) × (Fin k × Fin k) | D e.1 e.2}.ncard : ℕ) : ℝ) = ∑ a, ∑ b, F a b := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
    push_cast
    simp only [Fintype.sum_prod_type, F]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Finset.sum_comm
  rw [hcount]
  have hF0 : ∀ a b, 0 ≤ F a b := fun a b => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have h2 : ∑ a : Fin k, ∑ b : Fin k, (if a = b then 0 else (k:ℝ) * (Real.log k / Real.log 2)) ≤ ∑ a, ∑ b, (F a b + F b a) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    split_ifs with h
    · have := hF0 a b; have := hF0 b a; linarith
    · exact hF a b h
  have h3 : ∑ a, ∑ b, (F a b + F b a) = 2 * ∑ a, ∑ b, F a b := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => F b a)]
    ring
  have h4 : ∑ a : Fin k, ∑ b : Fin k, (if a = b then 0 else (k:ℝ) * (Real.log k / Real.log 2)) = k * (k - 1) * ((k:ℝ) * (Real.log k / Real.log 2)) := by
    have : ∀ a b : Fin k, (if a = b then 0 else (k:ℝ) * (Real.log k / Real.log 2)) = (k:ℝ) * (Real.log k / Real.log 2) - (if a = b then (k:ℝ) * (Real.log k / Real.log 2) else 0) := by
      intro a b; split_ifs <;> simp
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h3, h4] at h2
  rw [Nat.cast_choose_two]
  linarith

lemma upper_dichr {k : ℕ} (J : SimpleGraph (Fin k × Fin k)) (hJ : ∀ u v, J.Adj u v → u.1 ≠ v.1)
    (D : Fin k × Fin k → Fin k × Fin k → Prop) (hD : Orientation J D)
    (hn : ∀ q, q < k → ¬ Dicolorable D q) : HasDichromaticNumber J k := by
  constructor
  · intro D' hD'
    refine ⟨fun x => x.1, fun v hv => ?_⟩
    have : ∀ x y, ¬ (D' x y ∧ x.1 = y.1) := fun x y h => hJ x y ((hD' x y).1.2 (Or.inl h.1)) h.2
    refine rank_acyc _ (fun _ => 0) (fun x y h => absurd h (this x y)) v hv
  · intro q hq
    by_contra h
    exact hn q (not_le.1 h) (hq D hD)

lemma K_dichr {k : ℕ} (K : SimpleGraph (Fin k × Fin k)) (hK : ∀ u v, K.Adj u v ↔ u.1 ≠ v.1)
    (D : Fin k × Fin k → Fin k × Fin k → Prop) (hDc : ∀ u v, D u v → u.1 ≠ v.1) (has : ∀ u v, D u v → ¬ D v u)
    (hn : ∀ q, q < k → ¬ Dicolorable D q) : HasDichromaticNumber K k := by
  refine upper_dichr K (fun u v => (hK u v).1) (fun u v => D u v ∨ (¬ D v u ∧ u.1 < v.1)) ?_ ?_
  · intro u v
    have h1 := hDc u v
    have h2 := hDc v u
    have h3 := has u v
    rw [hK]
    constructor
    · constructor
      · intro h
        rcases lt_or_gt_of_ne h with h | h <;> tauto
      · rintro ((h | h) | (h | h))
        · exact h1 h
        · exact ne_of_lt h.2
        · exact (h2 h).symm
        · exact ne_of_gt h.2
    · rintro ⟨h | h, h' | h'⟩
      · exact h3 h h'
      · exact h'.1 h
      · exact h.1 h'
      · exact lt_asymm h.2 h'.2
  · rintro q hq ⟨c, hc⟩
    refine hn q hq ⟨c, fun v hv => hc v ?_⟩
    exact tg_map _ _ id (fun x y h => ⟨Or.inl h.1, h.2⟩) _ _ hv

def bG (j : ℕ) : Finset (Fin j) := Finset.univ.filter (fun a => a.val < j / 2)
def bB (j : ℕ) : Finset (Fin j) := Finset.univ.filter (fun a => j = 2 ∨ j / 2 ≤ a.val)
def bR (k N j : ℕ) (M : Fin j → Fin k) : Finset (Fin k) := Finset.univ.filter (fun r => r.val < N ∧ ∀ a, M a ≠ r)
def bT1 {k : ℕ} (s : Fin (k+2) → Fin k × Fin k) : Finset ((Fin k × Fin k) × (Fin k × Fin k)) :=
  (Finset.univ.filter (fun ab : Fin (k+2) × Fin (k+2) => ab.1 < ab.2 ∧ (s ab.1).1 ≠ (s ab.2).1)).image
    (fun ab => (s ab.2, s ab.1))
def bT2 {k j : ℕ} (w : Fin k) (o : Fin j → Fin k × Fin k) (R S : Finset (Fin k)) :
    Finset ((Fin k × Fin k) × (Fin k × Fin k)) :=
  (S ×ˢ bG j).image (fun x => ((w, x.1), o x.2)) ∪ ((R \ S) ×ˢ bB j).image (fun x => (o x.2, (w, x.1)))

lemma comb {k : ℕ} (N : ℕ → ℕ) (D : Fin k × Fin k → Fin k × Fin k → Prop)
    (h1 : ∀ s : Fin (k+2) → Fin k × Fin k, Function.Injective s →
      (∀ w, 2 * (Finset.univ.filter (fun a => (s a).1 = w)).card ≤ k + 2) → ∃ e ∈ bT1 s, D e.1 e.2)
    (h2 : ∀ j, 2 ≤ j → 2 * j < k + 2 → ∀ (w : Fin k) (M : Fin j → Fin k) (o : Fin j → Fin k × Fin k),
      Function.Injective o → (∀ a, (o a).1 ≠ w) → ∀ S ⊆ bR k (N j) j M, ∃ e ∈ bT2 w o (bR k (N j) j M) S, D e.1 e.2)
    (X : Finset (Fin k × Fin k)) (hX : X.card = k + 2)
    (hac : ∀ v, ¬ Relation.TransGen (fun x y => D x y ∧ x ∈ X ∧ y ∈ X) v v) : False := by
  classical
  obtain ⟨s, hsi, hsX, hsX', hs⟩ := topo _ hac X (k+2) hX
  have hs' : ∀ a b, D (s a) (s b) → a < b := fun a b h => hs a b ⟨h, hsX a, hsX b⟩
  by_cases hb : ∀ w, 2 * (Finset.univ.filter (fun a => (s a).1 = w)).card ≤ k + 2
  · obtain ⟨e, he, hD⟩ := h1 s hsi hb
    simp only [bT1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨ab, ⟨h3, h4⟩, rfl⟩ := he
    exact lt_asymm h3 (hs' _ _ hD)
  · push Not at hb
    obtain ⟨w, hw⟩ := hb
    let O : Finset (Fin (k+2)) := Finset.univ.filter (fun a => ¬ (s a).1 = w)
    obtain ⟨j, hj⟩ : ∃ j, O.card = j := ⟨_, rfl⟩
    have hsum : (Finset.univ.filter (fun a => (s a).1 = w)).card + O.card = k + 2 := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k+2)))) (fun a => (s a).1 = w)
      simpa using this
    let Q : Finset (Fin k) := Finset.univ.filter (fun r => (w, r) ∈ X)
    let Q' : Finset (Fin k) := Finset.univ.filter (fun r => ¬ (w, r) ∈ X)
    have hQQ : Q.card + Q'.card = k := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) (fun r => (w, r) ∈ X)
      simpa using this
    have hle : (Finset.univ.filter (fun a => (s a).1 = w)).card ≤ Q.card := by
      refine Finset.card_le_card_of_injOn (fun a => (s a).2) ?_ ?_
      · intro a ha
        have ha' : (s a).1 = w := by simpa using ha
        have := hsX a
        simp only [Q, Finset.coe_filter, Finset.mem_univ, true_and]
        show (w, (s a).2) ∈ X
        rw [← ha']; exact this
      · intro a ha a' ha' h
        have ha1 : (s a).1 = w := by simpa using ha
        have ha2 : (s a').1 = w := by simpa using ha'
        exact hsi (Prod.ext (ha1.trans ha2.symm) h)
    have hj2 : 2 ≤ j := by omega
    have hjk : 2 * j < k + 2 := by omega
    have hQ'j : Q'.card ≤ j := by omega
    let M : Fin j → Fin k := fun a => if h : a.val < Q'.card then Q'.orderEmbOfFin rfl ⟨a.val, h⟩ else w
    have hM : ∀ r, (∀ a, M a ≠ r) → (w, r) ∈ X := by
      intro r hr
      by_contra hrX
      have hrQ : r ∈ Q' := by simp [Q', hrX]
      have : r ∈ Set.range (Q'.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hrQ
      obtain ⟨a, ha⟩ := this
      apply hr ⟨a.val, by omega⟩
      simp only [M]
      rw [dif_pos a.isLt]
      exact ha
    let oe := O.orderEmbOfFin hj
    let o : Fin j → Fin k × Fin k := fun a => s (oe a)
    have hoi : Function.Injective o := hsi.comp oe.injective
    have how : ∀ a, (o a).1 ≠ w := by
      intro a
      have := O.orderEmbOfFin_mem hj a
      exact (Finset.mem_filter.1 this).2
    let S : Finset (Fin k) := (bR k (N j) j M).filter (fun r => ∀ a ∈ bG j, ¬ D (w, r) (o a))
    obtain ⟨e, he, hD⟩ := h2 j hj2 hjk w M o hoi how S (Finset.filter_subset _ _)
    simp only [bT2, Finset.mem_union, Finset.mem_image, Finset.mem_product] at he
    rcases he with ⟨x, ⟨hx1, hx2⟩, rfl⟩ | ⟨x, ⟨hx1, hx2⟩, rfl⟩
    · simp only [S, Finset.mem_filter] at hx1
      exact hx1.2 _ hx2 hD
    · obtain ⟨r, b⟩ := x
      dsimp only at hx1 hx2 hD
      rw [Finset.mem_sdiff] at hx1
      obtain ⟨hr1, hr2⟩ := hx1
      have : ∃ a ∈ bG j, D (w, r) (o a) := by
        by_contra hcon
        push Not at hcon
        exact hr2 (Finset.mem_filter.2 ⟨hr1, hcon⟩)
      obtain ⟨a, ha, hDa⟩ := this
      have hrX : (w, r) ∈ X := hM r (Finset.mem_filter.1 hr1).2.2
      obtain ⟨c, hc⟩ := hsX' _ hrX
      rw [← hc] at hD hDa
      have l1 : oe b < c := hs' _ _ hD
      have l2 : c < oe a := hs' _ _ hDa
      have l3 : b < a := oe.lt_iff_lt.1 (l1.trans l2)
      have l4 : b.val < a.val := l3
      simp only [bG, bB, Finset.mem_filter, Finset.mem_univ, true_and] at ha hx2
      omega

lemma card_T1 {k : ℕ} (s : Fin (k+2) → Fin k × Fin k) (hs : Function.Injective s)
    (hb : ∀ w, 2 * (Finset.univ.filter (fun a => (s a).1 = w)).card ≤ k + 2) :
    (k+2)^2 ≤ 4 * (bT1 s).card := by
  classical
  rw [bT1, Finset.card_image_of_injective]
  swap
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hs h.2) (hs h.1)
  let C := Finset.univ.filter (fun ab : Fin (k+2) × Fin (k+2) => (s ab.1).1 ≠ (s ab.2).1)
  let C1 := Finset.univ.filter (fun ab : Fin (k+2) × Fin (k+2) => ab.1 < ab.2 ∧ (s ab.1).1 ≠ (s ab.2).1)
  let C2 := Finset.univ.filter (fun ab : Fin (k+2) × Fin (k+2) => ab.2 < ab.1 ∧ (s ab.1).1 ≠ (s ab.2).1)
  have h12 : C2.card ≤ C1.card := by
    refine Finset.card_le_card_of_injOn Prod.swap ?_ (Prod.swap_injective.injOn)
    rintro ⟨a, b⟩ h
    simp only [C1, C2, Finset.coe_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨h.1, h.2.symm⟩
  have hC : C ⊆ C1 ∪ C2 := by
    rintro ⟨a, b⟩ h
    simp only [C, C1, C2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    have : a ≠ b := by rintro rfl; exact h rfl
    rcases lt_or_gt_of_ne this with h' | h'
    · exact Or.inl ⟨h', h⟩
    · exact Or.inr ⟨h', h⟩
  have hC' : C.card ≤ C1.card + C2.card := (Finset.card_le_card hC).trans (Finset.card_union_le _ _)
  have hC3 : C.card = ∑ a : Fin (k+2), (Finset.univ.filter (fun b => (s a).1 ≠ (s b).1)).card := by
    simp only [C, Finset.card_filter]
    rw [Fintype.sum_prod_type]
  have hC4 : ∀ a : Fin (k+2), k + 2 ≤ 2 * (Finset.univ.filter (fun b => (s a).1 ≠ (s b).1)).card := by
    intro a
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k+2)))) (fun b => (s b).1 = (s a).1)
    have h2 := hb (s a).1
    have h3 : (Finset.univ.filter (fun b => ¬ (s b).1 = (s a).1)) = (Finset.univ.filter (fun b => (s a).1 ≠ (s b).1)) := by
      ext b; simp [eq_comm]
    rw [h3] at h1
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have h5 : (k+2)^2 ≤ 2 * C.card := by
    rw [hC3, Finset.mul_sum]
    calc (k+2)^2 = ∑ _a : Fin (k+2), (k+2) := by simp [sq]
      _ ≤ _ := Finset.sum_le_sum fun a _ => hC4 a
  show _ ≤ 4 * C1.card
  omega

lemma T1_ok {k : ℕ} (s : Fin (k+2) → Fin k × Fin k) (hs : Function.Injective s) (u v : Fin k × Fin k)
    (h : (u, v) ∈ bT1 s) : u.1 ≠ v.1 ∧ (v, u) ∉ bT1 s := by
  classical
  simp only [bT1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at h ⊢
  obtain ⟨ab, ⟨h1, h2⟩, rfl, rfl⟩ := h
  refine ⟨h2.symm, ?_⟩
  rintro ⟨cd, ⟨h3, h4⟩, h5, h6⟩
  have := hs h5
  have := hs h6
  omega

lemma T2_ok {k j : ℕ} (w : Fin k) (o : Fin j → Fin k × Fin k) (how : ∀ a, (o a).1 ≠ w)
    (R S : Finset (Fin k)) (u v : Fin k × Fin k)
    (h : (u, v) ∈ bT2 w o R S) : u.1 ≠ v.1 ∧ (v, u) ∉ bT2 w o R S := by
  classical
  simp only [bT2, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_sdiff, Prod.mk.injEq] at h ⊢
  rcases h with ⟨x, ⟨h1, h2⟩, rfl, rfl⟩ | ⟨x, ⟨h1, h2⟩, rfl, rfl⟩
  · refine ⟨(how _).symm, ?_⟩
    rintro (⟨y, ⟨h3, h4⟩, h5, h6⟩ | ⟨y, ⟨h3, h4⟩, h5, h6⟩)
    · exact how x.2 (by rw [← h5])
    · have : y.1 = x.1 := congrArg Prod.snd h6
      rw [this] at h3; exact h3.2 h1
  · refine ⟨how _, ?_⟩
    rintro (⟨y, ⟨h3, h4⟩, h5, h6⟩ | ⟨y, ⟨h3, h4⟩, h5, h6⟩)
    · have : y.1 = x.1 := congrArg Prod.snd h5
      rw [this] at h3; exact h1.2 h3
    · exact how x.2 (by rw [← h6])

lemma prod_le_q {V : Type*} (p : V → V → ℝ) (h1 : ∀ u v, p u v ≤ 1) (q : ℝ) (T : Finset (V × V))
    (hq : ∀ u v, (u,v) ∈ T → q ≤ p u v) : ∏ e ∈ T, (1 - p e.1 e.2 / 2) ≤ (1 - q/2)^T.card := by
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod (fun e _ => ?_) (fun e he => ?_)
  · have := h1 e.1 e.2; linarith
  · have := hq e.1 e.2 he; linarith

lemma sumS {k j : ℕ} (p : Fin k × Fin k → Fin k × Fin k → ℝ) (hsymm : ∀ u v, p u v = p v u) (h1 : ∀ u v, p u v ≤ 1)
    (q : ℝ) (w : Fin k) (o : Fin j → Fin k × Fin k) (hoi : Function.Injective o) (how : ∀ a, (o a).1 ≠ w)
    (R : Finset (Fin k)) (hq : ∀ r ∈ R, ∀ v, q ≤ p (w, r) v) :
    ∑ S ∈ R.powerset, ∏ e ∈ bT2 w o R S, (1 - p e.1 e.2 / 2) ≤
      ((1 - q/2)^(bG j).card + (1 - q/2)^(bB j).card)^R.card := by
  classical
  rw [← Finset.sum_pow_mul_eq_add_pow]
  refine Finset.sum_le_sum fun S hS => ?_
  rw [Finset.mem_powerset] at hS
  refine (prod_le_q p h1 q _ ?_).trans (le_of_eq ?_)
  · intro u v h
    simp only [bT2, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_sdiff, Prod.mk.injEq] at h
    rcases h with ⟨x, ⟨h1, h2⟩, rfl, rfl⟩ | ⟨x, ⟨h1, h2⟩, rfl, rfl⟩
    · exact hq _ (hS h1) _
    · rw [hsymm]; exact hq _ h1.1 _
  · rw [bT2, Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_image_of_injective,
      Finset.card_product, Finset.card_product, Finset.card_sdiff_of_subset hS, pow_add, ← pow_mul, ← pow_mul]
    · ring
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.2 (hoi h.1)
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.2 (hoi h.2)
    · rw [Finset.disjoint_left]
      intro e he he'
      simp only [Finset.mem_image] at he he'
      obtain ⟨x, _, rfl⟩ := he
      obtain ⟨y, _, h⟩ := he'
      simp only [Prod.mk.injEq] at h
      exact how y.2 (by rw [h.1])

lemma ab_bound (j c : ℕ) (hj : 2 ≤ j) (hc : c = if j = 2 then 2 else j - j/2) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (h : q = 1 ∨ 12 ≤ q * j) : (1 - q/2)^(j/2) + (1 - q/2)^c ≤ Real.exp (-(q * j / 12)) := by
  have hb0 : 0 ≤ 1 - q/2 := by linarith
  have hb1 : 1 - q/2 ≤ 1 := by linarith
  have hcj : j/2 ≤ c := by split_ifs at hc <;> omega
  have hle : (1 - q/2)^c ≤ (1 - q/2)^(j/2) := pow_le_pow_of_le_one hb0 hb1 hcj
  rcases h with h | h
  · subst h
    norm_num
    have hj' : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ 6 ≤ j := by omega
    have e1 : ∀ x : ℝ, 1 - x ≤ Real.exp (-x) := fun x => by have := Real.add_one_le_exp (-x); linarith
    rcases hj' with h | h | h | h | h
    · subst h; subst hc; norm_num
      have := e1 (1/6); norm_num at this; linarith
    · subst h; subst hc; norm_num
      have := e1 (1/4); norm_num at this; linarith
    · subst h; subst hc; norm_num
      have := e1 (1/3); norm_num at this; linarith
    · subst h; subst hc; norm_num
      have := e1 (5/12); norm_num at this; linarith
    · have h2 : ((1:ℝ)/2)^c ≤ (1/2)^(j/2) := by norm_num at hle ⊢; exact hle
      have h3 : ((1:ℝ)/2) ≤ Real.exp (-(1/2)) := by have := e1 (1/2); linarith
      have h4 : ((1:ℝ)/2)^(j/2) = 1/2 * (1/2)^(j/2-1) := by
        rw [← pow_succ']; congr 1; omega
      have h5 : ((1:ℝ)/2)^(j/2-1) ≤ Real.exp (-(1/2))^(j/2-1) := pow_le_pow_left₀ (by norm_num) h3 _
      rw [← Real.exp_nat_mul] at h5
      have h6 : Real.exp (((j/2-1 : ℕ):ℝ) * (-(1/2))) ≤ Real.exp (-((j:ℝ)/12)) := by
        apply Real.exp_le_exp.2
        have : (j:ℝ) ≤ 6 * ((j/2-1 : ℕ):ℝ) := by exact_mod_cast (by omega : j ≤ 6 * (j/2-1))
        linarith
      have h7 := h5.trans h6
      clear h5 h6
      norm_num at h2 h4 h7 ⊢
      linarith
  · have h3 : 1 - q/2 ≤ Real.exp (-(q/2)) := by have := Real.add_one_le_exp (-(q/2)); linarith
    have h5 : (1 - q/2)^(j/2) ≤ Real.exp (-(q/2))^(j/2) := pow_le_pow_left₀ hb0 h3 _
    rw [← Real.exp_nat_mul] at h5
    have h6 : (j:ℝ) ≤ 3 * ((j/2 : ℕ):ℝ) := by exact_mod_cast (by omega : j ≤ 3 * (j/2))
    have h7 : Real.exp (((j/2 : ℕ):ℝ) * (-(q/2))) ≤ Real.exp (-(q*j/12) - 1) := by
      apply Real.exp_le_exp.2
      nlinarith
    have h8 : Real.exp (-(q*j/12) - 1) = Real.exp (-(q*j/12)) * Real.exp (-1) := by rw [← Real.exp_add]; congr 1
    have h9 : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg]
      have := Real.add_one_le_exp (1:ℝ)
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have := Real.exp_pos (-(q*j/12))
    nlinarith

lemma card_bR_ge (k N j : ℕ) (M : Fin j → Fin k) (hN : N ≤ k) :
    N ≤ (bR k N j M).card + j := by
  classical
  have h1 : (Finset.univ.filter (fun r : Fin k => r.val < N)).card = N := by
    rw [Fin.card_filter_val_lt]; exact min_eq_right hN
  have h2 : (Finset.univ.filter (fun r : Fin k => r.val < N)) ⊆
     (bR k N j M) ∪ Finset.univ.image M := by
    intro r hr
    simp only [bR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hr ⊢
    by_cases h : ∃ a, M a = r
    · exact Or.inr h
    · push Not at h; exact Or.inl ⟨hr, h⟩
  have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  have h4 : (Finset.univ.image M).card ≤ j := Finset.card_image_le.trans (by simp)
  omega

lemma card_bG (j : ℕ) : (bG j).card = j / 2 := by
  rw [bG, Fin.card_filter_val_lt]; omega

lemma card_bB (j : ℕ) (hj : 2 ≤ j) : (bB j).card = if j = 2 then 2 else j - j/2 := by
  rw [bB]
  split_ifs with h
  · subst h; rfl
  · have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin j))) (fun a => a.val < j/2)
    rw [Fin.card_filter_val_lt] at h2
    simp only [h, false_or, not_lt, Finset.card_univ, Fintype.card_fin] at h2 ⊢
    omega

lemma numeric (k : ℕ) (hk : 2^16 ≤ k) : ∃ (l m : ℕ), 17 ≤ l ∧ Real.log k ≤ l ∧ 1200 * l ≤ k ∧
    (∀ j, j ≤ k → Nat.log l j < m) ∧ 0 < Real.log (Real.log k) ∧
    (l:ℝ) * (m + 1) ≤ 9 * (Real.log k)^2 / Real.log (Real.log k) := by
  have hk0 : k ≠ 0 := by positivity
  have hkr : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  have h16 : 16 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) hk
  have hlt : k < 2^(Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hle : 2^(Nat.log 2 k) ≤ k := Nat.pow_log_le_self 2 hk0
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl2' : 1/2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  set t := Nat.log 2 k with ht
  have hup : Real.log k ≤ (t+1) * Real.log 2 := by
    have h : (k:ℝ) ≤ 2^(t+1) := by exact_mod_cast hlt.le
    have := Real.log_le_log hkr h
    rw [Real.log_pow] at this
    push_cast at this; exact this
  have hlow : t * Real.log 2 ≤ Real.log k := by
    have h : (2:ℝ)^t ≤ k := by exact_mod_cast hle
    have := Real.log_le_log (by positivity) h
    rwa [Real.log_pow] at this
  have h16' : (16:ℝ) ≤ t := by exact_mod_cast h16
  have hL8 : 8 ≤ Real.log k := by nlinarith
  have hLL : 0 < Real.log (Real.log k) := Real.log_pos (by linarith)
  have hLt : Real.log k ≤ t + 1 := by nlinarith
  have htL : (t:ℝ) + 1 ≤ 3 * Real.log k := by nlinarith
  refine ⟨t+1, Nat.log (t+1) k + 1, by omega, by push_cast; exact hLt, ?_, ?_, hLL, ?_⟩
  · have : ∀ n, 16 ≤ n → 1200 * (n+1) ≤ 2^n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih => rw [pow_succ]; omega
    exact (this t h16).trans hle
  · intro j hj
    exact Nat.lt_succ_of_le (Nat.log_mono_right hj)
  · set i := Nat.log (t+1) k with hi
    have h1 : (t+1)^i ≤ k := Nat.pow_log_le_self (t+1) hk0
    have h2 : (i:ℝ) * Real.log (t+1) ≤ Real.log k := by
      have h : ((t:ℝ)+1)^i ≤ k := by exact_mod_cast h1
      have := Real.log_le_log (by positivity) h
      rwa [Real.log_pow] at this
    have h3 : Real.log (Real.log k) ≤ Real.log (t+1) := Real.log_le_log (by linarith) hLt
    have h4 : (i:ℝ) * Real.log (Real.log k) ≤ Real.log k := by
      have : (0:ℝ) ≤ i := by positivity
      nlinarith
    have h5 : Real.log (Real.log k) ≤ Real.log k := by
      have := Real.log_le_sub_one_of_pos (show 0 < Real.log k by linarith); linarith
    rw [le_div_iff₀ hLL]
    push_cast
    have h6 : ((i:ℝ) + 1 + 1) * Real.log (Real.log k) ≤ 3 * Real.log k := by nlinarith
    calc ((t:ℝ)+1) * (i+1+1) * Real.log (Real.log k) = (t+1) * ((i+1+1) * Real.log (Real.log k)) := by ring
      _ ≤ (3 * Real.log k) * (3 * Real.log k) := by gcongr
      _ = _ := by ring

lemma core {k : ℕ} (hk : 2 ≤ k) (p : Fin k × Fin k → Fin k × Fin k → ℝ) (hsymm : ∀ u v, p u v = p v u)
    (h0 : ∀ u v, 0 ≤ p u v) (h1 : ∀ u v, p u v ≤ 1) (l : ℝ) (hl : 1 ≤ l) (hkl : Real.log k ≤ l)
    (p0 : ℝ) (hp0 : ∀ u v, p0 ≤ p u v) (hp0k : 32 * l ≤ p0 * k)
    (N : ℕ → ℕ) (q : ℕ → ℝ)
    (hq : ∀ j, 2 ≤ j → 2 * j < k + 2 → 0 ≤ q j ∧ q j ≤ 1 ∧ (q j = 1 ∨ 12 ≤ q j * j) ∧
      (∀ (r w : Fin k) v, r.val < N j → q j ≤ p (w, r) v) ∧
      ∀ M : Fin j → Fin k, 96 * l ≤ q j * (bR k (N j) j M).card)
    (M : ℝ) (hM : 0 < M) (hpM : ∑ e : (Fin k × Fin k) × (Fin k × Fin k), p e.1 e.2 ≤ M) :
    ∃ D : Fin k × Fin k → Fin k × Fin k → Prop, (∀ u v, D u v → ¬ D v u) ∧ (∀ u v, D u v → u.1 ≠ v.1) ∧
      (∀ X : Finset (Fin k × Fin k), X.card = k + 2 →
        ¬ ∀ v, ¬ Relation.TransGen (fun x y => D x y ∧ x ∈ X ∧ y ∈ X) v v) ∧
      (({e : (Fin k × Fin k) × (Fin k × Fin k) | D e.1 e.2}.ncard : ℝ) ≤ 2*M) := by
  classical
  have hkpos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hke : (k:ℝ) ≤ Real.exp l := by
    rw [← Real.exp_log hkpos]; exact Real.exp_le_exp.2 hkl
  have hp01 : p0 ≤ 1 := (hp0 (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨0, by omega⟩)).trans (h1 _ _)
  let I1 : Finset (Fin (k+2) → Fin k × Fin k) := Finset.univ.filter (fun s => Function.Injective s ∧
      ∀ w, 2 * (Finset.univ.filter (fun a => (s a).1 = w)).card ≤ k + 2)
  let J : Finset ℕ := (Finset.range k).filter (fun j => 2 ≤ j ∧ 2 * j < k + 2)
  let Th : (j : ℕ) → Finset (Fin k × (Fin j → Fin k) × (Fin j → Fin k × Fin k)) := fun j =>
    Finset.univ.filter (fun θ => Function.Injective θ.2.2 ∧ ∀ a, (θ.2.2 a).1 ≠ θ.1)
  let I2 : Finset (Σ j : ℕ, Σ _ : Fin k × (Fin j → Fin k) × (Fin j → Fin k × Fin k), Finset (Fin k)) :=
    J.sigma (fun j => (Th j).sigma (fun θ => (bR k (N j) j θ.2.1).powerset))
  let T : (Fin (k+2) → Fin k × Fin k) ⊕ (Σ j : ℕ, Σ _ : Fin k × (Fin j → Fin k) × (Fin j → Fin k × Fin k), Finset (Fin k)) →
      Finset ((Fin k × Fin k) × (Fin k × Fin k)) := fun i => match i with
    | Sum.inl s => bT1 s
    | Sum.inr ⟨j, ⟨θ, S⟩⟩ => bT2 θ.1 θ.2.2 (bR k (N j) j θ.2.1) S
  have hS1 : ∑ s ∈ I1, ∏ e ∈ bT1 s, (1 - p e.1 e.2 / 2) ≤ 1/5 := by
    have hb : ∀ s ∈ I1, ∏ e ∈ bT1 s, (1 - p e.1 e.2 / 2) ≤ Real.exp (-(4 * l * (k+2))) := by
      intro s hs
      have hs' := (Finset.mem_filter.1 hs).2
      refine (prod_le_q p h1 p0 _ (fun u v _ => hp0 u v)).trans ?_
      have h3 : 1 - p0/2 ≤ Real.exp (-(p0/2)) := by have := Real.add_one_le_exp (-(p0/2)); linarith
      refine (pow_le_pow_left₀ (by linarith) h3 _).trans ?_
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have h4 : ((k:ℝ)+2)^2 ≤ 4 * ((bT1 s).card : ℝ) := by exact_mod_cast card_T1 s hs'.1 hs'.2
      have hp00 : 0 ≤ p0 := by
        by_contra h
        push Not at h
        have := mul_neg_of_neg_of_pos h hkpos
        linarith
      have h5 : p0 * ((k:ℝ)+2)^2 ≤ p0 * (4 * ((bT1 s).card : ℝ)) := mul_le_mul_of_nonneg_left h4 hp00
      have h6 : 32 * l * (k+2) ≤ p0 * ((k:ℝ)+2)^2 := by
        have : 32 * l ≤ p0 * (k+2) := by nlinarith
        nlinarith
      nlinarith
    refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
    rw [nsmul_eq_mul]
    have hc : (I1.card : ℝ) ≤ Real.exp (2 * l * (k+2)) := by
      have : I1.card ≤ (k*k)^(k+2) := (Finset.card_le_univ _).trans (by simp)
      have h2 : (I1.card : ℝ) ≤ ((k:ℝ)*k)^(k+2) := by exact_mod_cast this
      refine h2.trans ?_
      have h3 : (k:ℝ)*k ≤ Real.exp (2*l) := by
        rw [two_mul, Real.exp_add]; gcongr
      refine (pow_le_pow_left₀ (by positivity) h3 _).trans ?_
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      push_cast; linarith
    calc (I1.card : ℝ) * Real.exp (-(4 * l * (k+2))) ≤ Real.exp (2 * l * (k+2)) * Real.exp (-(4 * l * (k+2))) := by gcongr
      _ = Real.exp (-(2 * l * (k+2))) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by nlinarith)
      _ ≤ 1/5 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have := Real.add_one_le_exp (4:ℝ); norm_num at this ⊢; linarith
  have hS2 : ∑ i ∈ I2, ∏ e ∈ T (Sum.inr i), (1 - p e.1 e.2 / 2) ≤ 1/5 := by
    simp only [I2, Finset.sum_sigma]
    have hj : ∀ j ∈ J, ∑ θ ∈ Th j, ∑ S ∈ (bR k (N j) j θ.2.1).powerset, ∏ e ∈ T (Sum.inr ⟨j, ⟨θ, S⟩⟩), (1 - p e.1 e.2 / 2)
        ≤ Real.exp (-(8 * l)) := by
      intro j hjJ
      obtain ⟨hj2, hjk⟩ := (Finset.mem_filter.1 hjJ).2
      obtain ⟨q0, q1, q2, q3, q4⟩ := hq j hj2 hjk
      have hj2' : (2:ℝ) ≤ j := by exact_mod_cast hj2
      have hb : ∀ θ ∈ Th j, ∑ S ∈ (bR k (N j) j θ.2.1).powerset, ∏ e ∈ T (Sum.inr ⟨j, ⟨θ, S⟩⟩), (1 - p e.1 e.2 / 2)
          ≤ Real.exp (-(8 * l * j)) := by
        intro θ hθ
        have hθ' := (Finset.mem_filter.1 hθ).2
        refine (sumS p hsymm h1 (q j) θ.1 θ.2.2 hθ'.1 hθ'.2 (bR k (N j) j θ.2.1)
          (fun r hr v => q3 r _ v (Finset.mem_filter.1 hr).2.1)).trans ?_
        rw [card_bG]
        have hab := ab_bound j _ hj2 (card_bB j hj2) (q j) q0 q1 q2
        refine (pow_le_pow_left₀ (add_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) hab _).trans ?_
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.2
        have := q4 θ.2.1
        nlinarith
      refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
      rw [nsmul_eq_mul]
      have hc : ((Th j).card : ℝ) ≤ Real.exp (l * (1 + 3 * j)) := by
        have : (Th j).card ≤ k * (k^j * (k*k)^j) := (Finset.card_le_univ _).trans (by simp)
        have h2 : ((Th j).card : ℝ) ≤ (k:ℝ)^(1 + 3*j) := by
          have h3 : k * (k^j * (k*k)^j) = k^(1+3*j) := by ring
          rw [h3] at this
          exact_mod_cast this
        refine h2.trans ((pow_le_pow_left₀ hkpos.le hke _).trans ?_)
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.2
        push_cast; linarith
      calc ((Th j).card : ℝ) * Real.exp (-(8 * l * j)) ≤ Real.exp (l * (1 + 3 * j)) * Real.exp (-(8 * l * j)) := by gcongr
        _ = Real.exp (l * (1 + 3 * j) + -(8 * l * j)) := by rw [← Real.exp_add]
        _ ≤ Real.exp (-(8*l)) := Real.exp_le_exp.2 (by nlinarith)
    refine (Finset.sum_le_card_nsmul _ _ _ hj).trans ?_
    rw [nsmul_eq_mul]
    have hc : (J.card : ℝ) ≤ Real.exp l := by
      have : J.card ≤ k := (Finset.card_filter_le _ _).trans (by simp)
      exact (by exact_mod_cast this : (J.card : ℝ) ≤ k).trans hke
    calc (J.card : ℝ) * Real.exp (-(8*l)) ≤ Real.exp l * Real.exp (-(8*l)) := by gcongr
      _ = Real.exp (l + -(8*l)) := by rw [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by nlinarith)
      _ ≤ 1/5 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have := Real.add_one_le_exp (4:ℝ); norm_num at this ⊢; linarith
  obtain ⟨D, hD1, hD2, hD3, hD4⟩ := random_orient (fun v : Fin k × Fin k => v.1) p hsymm h0 h1 (I1.disjSum I2) T (by
      intro i hi u v huv
      rw [Finset.mem_disjSum] at hi
      rcases hi with ⟨s, hs, rfl⟩ | ⟨⟨j, ⟨θ, S⟩⟩, hs, rfl⟩
      · exact T1_ok s (Finset.mem_filter.1 hs).2.1 u v huv
      · simp only [I2, Finset.mem_sigma] at hs
        exact T2_ok θ.1 θ.2.2 (Finset.mem_filter.1 hs.2.1).2.2 _ S u v huv) M hM hpM (by
      rw [Finset.sum_disjSum]
      have : ∑ s ∈ I1, ∏ e ∈ T (Sum.inl s), (1 - p e.1 e.2 / 2) ≤ 1/5 := hS1
      linarith)
  refine ⟨D, hD1, hD2, ?_, hD4⟩
  intro X hX hac
  refine comb N D ?_ ?_ X hX hac
  · intro s hs hb
    exact hD3 (Sum.inl s) (Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs, hb⟩))
  · intro j hj2 hjk w M' o hoi how S hS
    refine hD3 (Sum.inr ⟨j, ⟨(w, M', o), S⟩⟩) (Finset.inr_mem_disjSum.2 ?_)
    simp only [I2, Finset.mem_sigma]
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hj2, hjk⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hoi, how⟩, Finset.mem_powerset.2 hS⟩

lemma not_dicol {k : ℕ} (hk : 2 ≤ k) (D : Fin k × Fin k → Fin k × Fin k → Prop)
    (h : ∀ X : Finset (Fin k × Fin k), X.card = k + 2 →
        ¬ ∀ v, ¬ Relation.TransGen (fun x y => D x y ∧ x ∈ X ∧ y ∈ X) v v) (q : ℕ) (hq : q < k) :
    ¬ Dicolorable D q := by
  classical
  rintro ⟨c, hc⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin q, k + 2 ≤ (Finset.univ.filter (fun v => c v = a)).card := by
    by_contra hcon
    push Not at hcon
    have h1 : (Finset.univ : Finset (Fin k × Fin k)).card = ∑ a : Fin q, (Finset.univ.filter (fun v => c v = a)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    have h2 : ∑ a : Fin q, (Finset.univ.filter (fun v => c v = a)).card ≤ ∑ _a : Fin q, (k+1) :=
      Finset.sum_le_sum fun a _ => by have := hcon a; omega
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Finset.sum_const, smul_eq_mul] at h1 h2
    rw [← h1] at h2
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k-1, by omega⟩
    have : q * (n+1+1) ≤ n * (n+1+1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  obtain ⟨X, hX, hXc⟩ := Finset.exists_subset_card_eq ha
  refine h X hXc fun v hv => hc v ?_
  refine tg_map _ _ id ?_ _ _ hv
  rintro x y ⟨h1, h2, h3⟩
  exact ⟨h1, (Finset.mem_filter.1 (hX h2)).2.trans (Finset.mem_filter.1 (hX h3)).2.symm⟩

lemma sum4 (k : ℕ) (g : Fin k → ℝ) : ∑ e : (Fin k × Fin k) × (Fin k × Fin k), (g e.1.2 + g e.2.2) = 2 * (k:ℝ)^3 * ∑ r, g r := by
  have h1 : ∑ v : Fin k × Fin k, g v.2 = k * ∑ r, g r := by
    rw [Fintype.sum_prod_type]; simp
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, h1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  ring

lemma weights (k l m : ℕ) (hl : 17 ≤ l) (hlk : 1200 * l ≤ k) (hm : ∀ j, j ≤ k → Nat.log l j < m) :
    ∃ (p : Fin k × Fin k → Fin k × Fin k → ℝ) (p0 : ℝ) (N : ℕ → ℕ) (q : ℕ → ℝ),
      (∀ u v, p u v = p v u) ∧ (∀ u v, 0 ≤ p u v) ∧ (∀ u v, p u v ≤ 1) ∧ (∀ u v, p0 ≤ p u v) ∧
      32 * (l:ℝ) ≤ p0 * k ∧
      (∀ j, 2 ≤ j → 2 * j < k + 2 → 0 ≤ q j ∧ q j ≤ 1 ∧ (q j = 1 ∨ 12 ≤ q j * j) ∧
      (∀ (r w : Fin k) v, r.val < N j → q j ≤ p (w, r) v) ∧
      ∀ M : Fin j → Fin k, 96 * (l:ℝ) ≤ q j * (bR k (N j) j M).card) ∧
      ∑ e : (Fin k × Fin k) × (Fin k × Fin k), p e.1 e.2 ≤ 2 * (k:ℝ)^3 * (1200 * l * (m+1)) := by
  classical
  have hl0 : (17:ℝ) ≤ l := by exact_mod_cast hl
  have hlpos : (0:ℝ) < l := by linarith
  have hlk' : 1200 * (l:ℝ) ≤ k := by exact_mod_cast hlk
  have hkpos : (0:ℝ) < k := by linarith
  obtain ⟨p0, hp0⟩ : ∃ p0 : ℝ, p0 = 1200 * l / k := ⟨_, rfl⟩
  have hp0k : p0 * k = 1200 * l := by rw [hp0]; field_simp
  have hp00 : 0 ≤ p0 := by rw [hp0]; positivity
  have hp01 : p0 ≤ 1 := by rw [hp0, div_le_one hkpos]; exact hlk'
  let g : Fin k → ℝ := fun r => p0 + ∑ i ∈ Finset.range m, if r.val < 100 * l^(i+1) then 12 / (l:ℝ)^i else 0
  have hs0 : ∀ r : Fin k, ∀ i ∈ Finset.range m, (0:ℝ) ≤ if r.val < 100 * l^(i+1) then 12 / (l:ℝ)^i else 0 := by
    intro r i _; split_ifs <;> positivity
  have hg0 : ∀ r, p0 ≤ g r := fun r => le_add_of_nonneg_right (Finset.sum_nonneg (hs0 r))
  have hg0' : ∀ r, 0 ≤ g r := fun r => hp00.trans (hg0 r)
  have hgi : ∀ (r : Fin k) i, i < m → r.val < 100 * l^(i+1) → 12 / (l:ℝ)^i ≤ g r := by
    intro r i hi hr
    have := Finset.single_le_sum (hs0 r) (Finset.mem_range.2 hi)
    rw [if_pos hr] at this
    exact this.trans (le_add_of_nonneg_left hp00)
  have hgsum : ∑ r, g r ≤ 1200 * l * (m+1) := by
    simp only [g, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    have : ∀ i ∈ Finset.range m, ∑ r : Fin k, (if r.val < 100 * l^(i+1) then 12 / (l:ℝ)^i else 0) ≤ 1200 * l := by
      intro i _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fin.card_filter_val_lt]
      have h1 : ((min k (100 * l^(i+1)) : ℕ) : ℝ) ≤ 100 * (l:ℝ)^(i+1) := by exact_mod_cast min_le_right _ _
      calc ((min k (100 * l^(i+1)) : ℕ) : ℝ) * (12 / (l:ℝ)^i) ≤ (100 * (l:ℝ)^(i+1)) * (12 / (l:ℝ)^i) := by gcongr
        _ = 1200 * l := by field_simp; ring
    have h2 := Finset.sum_le_card_nsmul _ _ _ this
    rw [nsmul_eq_mul, Finset.card_range] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  refine ⟨fun u v => min 1 (g u.2 + g v.2), p0,
    fun j => if 100 * l^(Nat.log l j + 1) ≤ k then 100 * l^(Nat.log l j + 1) else k,
    fun j => if 100 * l^(Nat.log l j + 1) ≤ k then min 1 (12 / (l:ℝ)^(Nat.log l j)) else p0,
    fun u v => by dsimp only; rw [add_comm], fun u v => le_min zero_le_one (add_nonneg (hg0' _) (hg0' _)), fun u v => min_le_left _ _,
    fun u v => le_min hp01 (by have := hg0 u.2; have := hg0' v.2; linarith), by rw [hp0k]; linarith, ?_, ?_⟩
  · intro j hj2 hjk
    have hj0 : j ≠ 0 := by omega
    have hi1 : l^(Nat.log l j) ≤ j := Nat.pow_log_le_self l hj0
    have hi2 : j < l^(Nat.log l j + 1) := Nat.lt_pow_succ_log_self (by omega) j
    have him : Nat.log l j < m := hm j (by omega)
    dsimp only
    generalize Nat.log l j = i at hi1 hi2 him ⊢
    have hi1' : (l:ℝ)^i ≤ j := by exact_mod_cast hi1
    have hli : (1:ℝ) ≤ (l:ℝ)^i := one_le_pow₀ (by linarith)
    have hlipos : (0:ℝ) < (l:ℝ)^i := by positivity
    have hcardN : ∀ (N : ℕ) (hN : N ≤ k) (M : Fin j → Fin k), (N:ℝ) - j ≤ (bR k N j M).card := by
      intro N hN M
      have := card_bR_ge k N j M hN
      have : (N:ℝ) ≤ (bR k N j M).card + j := by exact_mod_cast this
      linarith
    by_cases hc : 100 * l^(i+1) ≤ k
    · simp only [if_pos hc]
      refine ⟨le_min zero_le_one (by positivity), min_le_left _ _, ?_, ?_, ?_⟩
      · rcases min_choice 1 (12 / (l:ℝ)^i) with h | h
        · exact Or.inl h
        · right; rw [h, div_mul_eq_mul_div, le_div_iff₀ hlipos]; linarith
      · intro r w v hr
        refine min_le_min le_rfl ?_
        have := hgi r i him hr
        have := hg0' v.2
        linarith
      · intro M
        have h1 := hcardN _ hc M
        have h2 : (j:ℝ) ≤ (l:ℝ)^(i+1) := by exact_mod_cast hi2.le
        push_cast at h1
        have h3 : 99 * (l:ℝ)^(i+1) ≤ (bR k (100 * l^(i+1)) j M).card := by linarith
        have h4 : (l:ℝ)^(i+1) = l^i * l := pow_succ _ _
        rcases min_choice 1 (12 / (l:ℝ)^i) with h | h
        · rw [h, one_mul]; nlinarith
        · rw [h]
          calc 96 * (l:ℝ) ≤ 12 / (l:ℝ)^i * (99 * (l:ℝ)^(i+1)) := by
                rw [h4]
                have : 12 / (l:ℝ)^i * (99 * ((l:ℝ)^i * l)) = 1188 * l := by field_simp; ring
                rw [this]; linarith
            _ ≤ _ := by gcongr
    · simp only [if_neg hc]
      push Not at hc
      have hc' : (k:ℝ) ≤ 100 * (l^i * l) := by
        rw [← pow_succ]; exact_mod_cast hc.le
      refine ⟨hp00, hp01, Or.inr ?_, ?_, ?_⟩
      · have h1 : p0 * l^i ≤ p0 * j := mul_le_mul_of_nonneg_left hi1' hp00
        have h2 : 12 ≤ p0 * l^i := by
          rw [hp0, div_mul_eq_mul_div, le_div_iff₀ hkpos]; nlinarith
        linarith
      · intro r w v _
        exact le_min hp01 (by have := hg0 r; have := hg0' v.2; linarith)
      · intro M
        have h1 := hcardN _ le_rfl M
        have h2 : 2 * (j:ℝ) ≤ k + 1 := by exact_mod_cast (by omega : 2 * j ≤ k + 1)
        have h3 : (k:ℝ)/4 ≤ (bR k k j M).card := by linarith
        have h4 : p0 * (k/4) ≤ p0 * (bR k k j M).card := mul_le_mul_of_nonneg_left h3 hp00
        linarith
  · calc ∑ e : (Fin k × Fin k) × (Fin k × Fin k), min 1 (g e.1.2 + g e.2.2)
        ≤ ∑ e : (Fin k × Fin k) × (Fin k × Fin k), (g e.1.2 + g e.2.2) := Finset.sum_le_sum fun e _ => min_le_right _ _
      _ = 2 * (k:ℝ)^3 * ∑ r, g r := sum4 k g
      _ ≤ _ := by gcongr

end Prove2MeErdosVertexCriticalOrientations.Proof_balanced

open Prove2MeErdosVertexCriticalOrientations.Proof_balanced

theorem Prove2MeErdosVertexCriticalOrientations.balanced :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 16 ≤ k₀ ∧
      ∀ (k : ℕ), k₀ ≤ k → ∀ (K : SimpleGraph (Fin k × Fin k)),
        (∀ u v, K.Adj u v ↔ u.1 ≠ v.1) →
        VertexCritical K k ∧
        (∀ J : SimpleGraph (Fin k × Fin k), J ≤ K → HasDichromaticNumber J k →
          (Nat.choose k 2 : ℝ) * (k : ℝ) * (Real.log k / Real.log 2) ≤
            (J.edgeSet.ncard : ℝ)) ∧
        (∃ J : SimpleGraph (Fin k × Fin k), J ≤ K ∧ HasDichromaticNumber J k ∧
          (J.edgeSet.ncard : ℝ) ≤ C * (k : ℝ)^3 * (Real.log k)^2 / Real.log (Real.log k)) := by
  refine ⟨43200, by norm_num, 2^16, by norm_num, ?_⟩
  intro k hk K hK
  have hk2 : 2 ≤ k := le_trans (by norm_num) hk
  obtain ⟨l, m, hl, hkl, hlk, hm, hLL, hlm⟩ := numeric k hk
  obtain ⟨p, p0, N, q, a1, a2, a3, a4, a5, a6, a7⟩ := weights k l m hl hlk hm
  have hl0 : (17:ℝ) ≤ l := by exact_mod_cast hl
  have hkpos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨D, has, hDc, hX, hcount⟩ := core hk2 p a1 a2 a3 l (by linarith) hkl p0 a4 a5 N q a6
    (2 * (k:ℝ)^3 * (1200 * l * (m+1))) (by positivity) a7
  have hn := not_dicol hk2 D hX
  refine ⟨⟨K_dichr K hK D hDc has hn, del_color hk2 K hK⟩, fun J hJ hJk => lower hk2 K J hK hJ hJk, ?_⟩
  let J : SimpleGraph (Fin k × Fin k) :=
    { Adj := fun u v => D u v ∨ D v u
      symm := ⟨fun u v h => h.symm⟩
      loopless := ⟨fun u h => by rcases h with h | h <;> exact hDc _ _ h rfl⟩ }
  have hJc : ∀ u v, J.Adj u v → u.1 ≠ v.1 := by
    rintro u v (h | h)
    · exact hDc _ _ h
    · exact (hDc _ _ h).symm
  have hJD : Orientation J D := fun u v => ⟨Iff.rfl, fun h => has _ _ h.1 h.2⟩
  refine ⟨J, fun u v h => (hK u v).2 (hJc u v h), upper_dichr J hJc D hJD hn, ?_⟩
  rw [arcs_le_edges J D hJD]
  refine hcount.trans ?_
  have h3 : (0:ℝ) ≤ 4800 * (k:ℝ)^3 := by positivity
  have h4 := mul_le_mul_of_nonneg_left hlm h3
  calc 2 * (2 * (k:ℝ)^3 * (1200 * l * (m+1))) = 4800 * (k:ℝ)^3 * (l * (m+1)) := by ring
    _ ≤ _ := h4
    _ = _ := by ring
