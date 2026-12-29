-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosThreeColorCliqueCover.Proof_eventual_equality_iff.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosThreeColorCliqueCover

open Prove2MeErdosThreeColorCliqueCover

namespace Prove2MeErdosThreeColorCliqueCover.Proof_eventual_equality_iff

def Mono {n : ℕ} (χ : ThreeColoring n) (K : Finset (Fin n)) : Prop :=
  ∃ c : Fin 3, ∀ x ∈ K, ∀ y ∈ K, x ≠ y → χ s(x, y) = c

def Cov {n : ℕ} (χ : ThreeColoring n) (E : Fin n → Fin n → Prop) (m : ℕ) : Prop :=
  ∃ C : Finset (Finset (Fin n)), (∀ K ∈ C, Mono χ K) ∧
    (∀ x y, x ≠ y → E x y → ∃ K ∈ C, x ∈ K ∧ y ∈ K) ∧ C.card ≤ m

lemma cov_cover {n : ℕ} {χ : ThreeColoring n} {m : ℕ} (h : Cov χ (fun _ _ => True) m) :
    coverNumber χ ≤ m := by
  classical
  obtain ⟨C, h1, h2, h3⟩ := h
  have : coverNumber χ ≤ (C.filter (fun K => 2 ≤ K.card)).card := by
    apply Nat.sInf_le
    refine ⟨C.filter (fun K => 2 ≤ K.card), ⟨?_, ?_⟩, rfl⟩
    · intro K hK
      rw [Finset.mem_filter] at hK
      exact ⟨hK.2, h1 K hK.1⟩
    · intro x y hxy
      obtain ⟨K, hK, hx, hy⟩ := h2 x y hxy trivial
      refine ⟨K, ?_, hx, hy⟩
      rw [Finset.mem_filter]
      exact ⟨hK, Finset.one_lt_card.2 ⟨x, hx, y, hy, hxy⟩⟩
  exact this.trans ((Finset.card_filter_le _ _).trans h3)

lemma cov_union {n : ℕ} {χ : ThreeColoring n} {E E1 E2 : Fin n → Fin n → Prop} {m1 m2 : ℕ}
    (h1 : Cov χ E1 m1) (h2 : Cov χ E2 m2)
    (h : ∀ x y, x ≠ y → E x y → E1 x y ∨ E2 x y ∨ E1 y x ∨ E2 y x) : Cov χ E (m1 + m2) := by
  classical
  obtain ⟨C, a1, a2, a3⟩ := h1
  obtain ⟨D, b1, b2, b3⟩ := h2
  refine ⟨C ∪ D, ?_, ?_, (Finset.card_union_le _ _).trans (by omega)⟩
  · intro K hK
    rcases Finset.mem_union.1 hK with h | h
    · exact a1 K h
    · exact b1 K h
  · intro x y hxy hE
    rcases h x y hxy hE with h | h | h | h
    · obtain ⟨K, hK, p, q⟩ := a2 x y hxy h
      exact ⟨K, Finset.mem_union_left _ hK, p, q⟩
    · obtain ⟨K, hK, p, q⟩ := b2 x y hxy h
      exact ⟨K, Finset.mem_union_right _ hK, p, q⟩
    · obtain ⟨K, hK, p, q⟩ := a2 y x hxy.symm h
      exact ⟨K, Finset.mem_union_left _ hK, q, p⟩
    · obtain ⟨K, hK, p, q⟩ := b2 y x hxy.symm h
      exact ⟨K, Finset.mem_union_right _ hK, q, p⟩

lemma cov_mono {n : ℕ} {χ : ThreeColoring n} {E E1 : Fin n → Fin n → Prop} {m1 m : ℕ}
    (h1 : Cov χ E1 m1) (h : ∀ x y, x ≠ y → E x y → E1 x y ∨ E1 y x) (hm : m1 ≤ m) :
    Cov χ E m := by
  obtain ⟨C, a1, a2, a3⟩ := h1
  refine ⟨C, a1, ?_, a3.trans hm⟩
  intro x y hxy hE
  rcases h x y hxy hE with h | h
  · exact a2 x y hxy h
  · obtain ⟨K, hK, p, q⟩ := a2 y x hxy.symm h
    exact ⟨K, hK, q, p⟩

lemma cov_family {n : ℕ} {χ : ThreeColoring n} {ι : Type*} (S : Finset ι) (K : ι → Finset (Fin n))
    (h : ∀ i ∈ S, Mono χ (K i)) : Cov χ (fun x y => ∃ i ∈ S, x ∈ K i ∧ y ∈ K i) S.card := by
  classical
  refine ⟨S.image K, ?_, ?_, Finset.card_image_le⟩
  · intro L hL
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hL
    exact h i hi
  · rintro x y hxy ⟨i, hi, hx, hy⟩
    exact ⟨K i, Finset.mem_image_of_mem _ hi, hx, hy⟩

lemma mono_pair {n : ℕ} (χ : ThreeColoring n) (a b : Fin n) : Mono χ {a, b} := by
  refine ⟨χ s(a, b), ?_⟩
  intro x hx y hy hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · rw [Sym2.eq_swap]
  · exact absurd rfl hxy

lemma mono_triple {n : ℕ} (χ : ThreeColoring n) (a b c : Fin n) (h1 : χ s(a, c) = χ s(a, b))
    (h2 : χ s(b, c) = χ s(a, b)) : Mono χ {a, b, c} := by
  refine ⟨χ s(a, b), ?_⟩
  intro x hx y hy hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | rfl
    | assumption
    | (rw [Sym2.eq_swap]; assumption)
    | (rw [Sym2.eq_swap]; done)

lemma cov_single {n : ℕ} (χ : ThreeColoring n) (S : Finset (Fin n × Fin n)) :
    Cov χ (fun x y => (x, y) ∈ S) S.card := by
  classical
  refine cov_mono (cov_family (χ := χ) S (fun p => {p.1, p.2}) (fun p _ => mono_pair χ _ _)) ?_ le_rfl
  intro x y _ h
  exact Or.inl ⟨(x, y), h, by simp, by simp⟩

lemma cov_empty {n : ℕ} (χ : ThreeColoring n) : Cov χ (fun _ _ => False) 0 :=
  ⟨∅, by simp, by simp, by simp⟩

lemma cov_sum {n : ℕ} {χ : ThreeColoring n} {ι : Type*} (S : Finset ι)
    (E : ι → Fin n → Fin n → Prop) (m : ι → ℕ)
    (h : ∀ i ∈ S, Cov χ (E i) (m i)) : Cov χ (fun x y => ∃ i ∈ S, E i x y) (∑ i ∈ S, m i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact cov_mono (cov_empty χ) (by simp) (by simp)
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    refine cov_union (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))) ?_
    rintro x y _ ⟨i, hi, hE⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact Or.inl hE
    · exact Or.inr (Or.inl ⟨i, hi, hE⟩)

def adj5 (i j : Fin 5) : Bool := decide (i - j = 1) || decide (j - i = 1)

def tau (c1 c2 : Fin 3) (i j : Fin 5) : Fin 3 := if adj5 i j then c1 else c2

def Core {n : ℕ} (χ : ThreeColoring n) (c1 c2 c3 : Fin 3) (X : Fin 5 → Finset (Fin n)) (ε : ℝ) :
    Prop :=
  c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 ∧ (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
  (∀ i, (1 / 5 - ε) * n ≤ ((X i).card : ℝ)) ∧ (∀ i, ((X i).card : ℝ) ≤ (1 / 5 + ε) * n) ∧
  (∀ i, ∀ x ∈ X i, ∀ y ∈ X i, x ≠ y → χ s(x, y) = c3) ∧
  (∀ i j, i ≠ j → ∀ x ∈ X i, ∀ y ∈ X j, χ s(x, y) ≠ tau c1 c2 i j → χ s(x, y) = c3) ∧
  (∀ i j, i ≠ j → ∀ x ∈ X i,
    (((X j).filter (fun y => χ s(x, y) ≠ tau c1 c2 i j)).card : ℝ) ≤ ε * n)

def Hr {n : ℕ} (χ : ThreeColoring n) (l : Fin n → Fin 3) (x y : Fin n) : Prop :=
  x ≠ y ∧ χ s(x, y) ≠ l x ∧ χ s(x, y) ≠ l y

def Rule {n : ℕ} (χ : ThreeColoring n) (l : Fin n → Fin 3) (M : Fin n → Fin n → Prop) : Prop :=
  (∀ x y, M x y → M y x) ∧ (∀ x y, M x y → Hr χ l x y) ∧
  ∀ x y z, y ≠ z → M x y → M x z → ¬ (χ s(x, z) = χ s(x, y) ∧ χ s(y, z) = χ s(x, y))

open Classical in
noncomputable def W {n : ℕ} (χ : ThreeColoring n) (l : Fin n → Fin 3) (M : Fin n → Fin n → Prop)
    (x y : Fin n) : ℝ := if M x y then 1 else if Hr χ l x y then 1 / 2 else 0


lemma ramsey3 : ∀ (s : ℕ) (f : Fin 3 → ℕ), f 0 + f 1 + f 2 = s → ∃ R : ℕ, ∀ (n : ℕ)
    (χ : ThreeColoring n) (S : Finset (Fin n)), R ≤ S.card → ∃ i : Fin 3, ∃ T ⊆ S, T.card = f i ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → χ s(x, y) = i := by
  classical
  intro s
  induction s with
  | zero =>
    intro f hf
    exact ⟨0, fun n χ S _ => ⟨0, ∅, by simp, by simp; omega, by simp⟩⟩
  | succ s ih =>
    intro f hf
    by_cases h0 : ∃ i, f i = 0
    · obtain ⟨i, hi⟩ := h0
      exact ⟨0, fun n χ S _ => ⟨i, ∅, by simp, by simp [hi], by simp⟩⟩
    · push Not at h0
      have hpos : ∀ i, 1 ≤ f i := fun i => Nat.one_le_iff_ne_zero.2 (h0 i)
      have key : ∀ i : Fin 3, ∃ R : ℕ, ∀ (n : ℕ)
        (χ : ThreeColoring n) (S : Finset (Fin n)), R ≤ S.card → ∃ j : Fin 3, ∃ T ⊆ S,
          T.card = (Function.update f i (f i - 1)) j ∧
          ∀ x ∈ T, ∀ y ∈ T, x ≠ y → χ s(x, y) = j := by
        intro i
        apply ih
        have h1 := hpos 0
        have h2 := hpos 1
        have h3 := hpos 2
        fin_cases i <;> simp [Function.update] <;> omega
      choose R hR using key
      refine ⟨R 0 + R 1 + R 2 + 1, ?_⟩
      intro n χ S hS
      have hne : S.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨v, hv⟩ := hne
      let Q : Fin 3 → Finset (Fin n) := fun i => (S.erase v).filter (fun x => χ s(v, x) = i)
      have hsum : (S.erase v).card = ∑ i : Fin 3, (Q i).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      rw [Fin.sum_univ_three, Finset.card_erase_of_mem hv] at hsum
      have hex : ∃ i, R i ≤ (Q i).card := by
        by_contra hcon
        push Not at hcon
        have h1 := hcon 0
        have h2 := hcon 1
        have h3 := hcon 2
        omega
      obtain ⟨i, hi⟩ := hex
      obtain ⟨j, T, hT, hc, hm⟩ := hR i n χ (Q i) hi
      have hTS : T ⊆ S := fun x hx =>
        Finset.mem_of_mem_erase (Finset.mem_filter.1 (hT hx)).1
      by_cases hij : j = i
      · subst hij
        have hvT : v ∉ T := fun h => by
          have := (Finset.mem_filter.1 (hT h)).1
          simp at this
        refine ⟨j, insert v T, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hv
          · exact hTS hx
        · rw [Finset.card_insert_of_notMem hvT, hc]
          have := hpos j
          simp
          omega
        · intro x hx y hy hxy
          rcases Finset.mem_insert.1 hx with hx' | hx' <;>
            rcases Finset.mem_insert.1 hy with hy' | hy'
          · exact absurd (hx'.trans hy'.symm) hxy
          · rw [hx']; exact (Finset.mem_filter.1 (hT hy')).2
          · rw [hy', Sym2.eq_swap]; exact (Finset.mem_filter.1 (hT hx')).2
          · exact hm x hx' y hy' hxy
      · refine ⟨j, T, hTS, ?_, hm⟩
        rw [hc, Function.update_of_ne hij]

lemma greedy (k R : ℕ) (hk : 0 < k) (hR : ∀ (n : ℕ)
    (χ : ThreeColoring n) (S : Finset (Fin n)), R ≤ S.card → ∃ i : Fin 3, ∃ T ⊆ S, T.card = k ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → χ s(x, y) = i) {n : ℕ} (χ : ThreeColoring n) :
    ∀ (N : ℕ) (S : Finset (Fin n)), S.card = N → ∃ (l : Fin n → Fin 3) (L : Finset (Fin n)) (m : ℕ),
      L.card ≤ R ∧ m * k ≤ S.card * n ∧
      Cov χ (fun x y => x ∈ S ∧ x ∉ L ∧ χ s(x, y) = l x) m := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro S hS
    by_cases hSR : S.card ≤ R
    · refine ⟨fun _ => 0, S, 0, hSR, by simp, ?_⟩
      refine cov_mono (cov_empty χ) ?_ le_rfl
      rintro x y _ ⟨h1, h2, _⟩
      exact absurd h1 h2
    · obtain ⟨i, T, hTS, hTc, hTm⟩ := hR n χ S (by omega)
      have hcard : (S \ T).card + k = S.card := by
        rw [← hTc]; exact Finset.card_sdiff_add_card_eq_card hTS
      obtain ⟨l, L, m, hL, hm, hC⟩ := ih (S \ T).card (by omega) (S \ T) rfl
      refine ⟨fun x => if x ∈ T then i else l x, L, m + n, hL, ?_, ?_⟩
      · rw [← hcard]; nlinarith
      · have hC2 : Cov χ (fun x y => x ∈ T ∧ χ s(x, y) = i) (Finset.univ : Finset (Fin n)).card := by
          refine cov_mono (cov_family (χ := χ) Finset.univ
            (fun y => insert y (T.filter (fun x => χ s(x, y) = i))) ?_) ?_ le_rfl
          · intro y _
            refine ⟨i, ?_⟩
            intro a ha b hb hab
            rcases Finset.mem_insert.1 ha with rfl | ha <;>
              rcases Finset.mem_insert.1 hb with rfl | hb
            · exact absurd rfl hab
            · rw [Sym2.eq_swap]; exact (Finset.mem_filter.1 hb).2
            · exact (Finset.mem_filter.1 ha).2
            · exact hTm a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab
          · rintro x y _ ⟨h1, h2⟩
            exact Or.inl ⟨y, Finset.mem_univ _,
              Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨h1, h2⟩), Finset.mem_insert_self _ _⟩
        rw [Finset.card_univ, Fintype.card_fin] at hC2
        refine cov_union hC hC2 ?_
        rintro x y _ ⟨h1, h2, h3⟩
        by_cases hx : x ∈ T
        · simp only [if_pos hx] at h3
          exact Or.inr (Or.inl ⟨hx, h3⟩)
        · simp only [if_neg hx] at h3
          exact Or.inl ⟨Finset.mem_sdiff.2 ⟨h1, hx⟩, h2, h3⟩

lemma prelim (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ χ : ThreeColoring n,
    ∃ (l : Fin n → Fin 3) (m : ℕ), Cov χ (fun x y => χ s(x, y) = l x) m ∧ (m : ℝ) ≤ ε * n ^ 2 := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk0' : 0 < k := by exact_mod_cast hk0
  obtain ⟨R, hR⟩ := ramsey3 _ (fun _ => k) rfl
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / ε)
  refine ⟨N, ?_⟩
  intro n hn χ
  obtain ⟨l, L, m, hL, hm, hC⟩ := greedy k R hk0' hR χ _ Finset.univ rfl
  have hC2 := cov_single χ (L ×ˢ (Finset.univ : Finset (Fin n)))
  refine ⟨l, m + (L ×ˢ (Finset.univ : Finset (Fin n))).card, cov_union hC hC2 ?_, ?_⟩
  · intro x y _ h
    by_cases hx : x ∈ L
    · exact Or.inr (Or.inl (by simp [hx]))
    · exact Or.inl ⟨Finset.mem_univ _, hx, h⟩
  · rw [Finset.card_product]
    simp only [Finset.card_univ, Fintype.card_fin] at hm ⊢
    push_cast
    have h1 : (m : ℝ) * k ≤ n * n := by exact_mod_cast hm
    have h2 : (L.card : ℝ) ≤ R := by exact_mod_cast hL
    have h3 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h4 : 2 < k * ε := by rwa [div_lt_iff₀ hε] at hk
    have h5 : 2 * (R : ℝ) < N * ε := by rwa [div_lt_iff₀ hε] at hN
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have h6 : (m : ℝ) ≤ ε / 2 * n ^ 2 := by
      have hm0 : (0 : ℝ) ≤ m := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h4.le hm0, mul_le_mul_of_nonneg_left h1 hε.le]
    have h7 : (L.card : ℝ) * n ≤ ε / 2 * n ^ 2 := by
      have : (L.card : ℝ) ≤ ε / 2 * n := by nlinarith
      nlinarith
    linarith

lemma pairing {n : ℕ} (χ : ThreeColoring n) : ∀ (N : ℕ) (E : Finset (Fin n × Fin n)), E.card = N →
    ∃ M ⊆ E, ∃ m : ℕ, Cov χ (fun x y => (x, y) ∈ E) m ∧ 2 * m ≤ E.card + M.card ∧
      ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ ∃ K, Mono χ K ∧ e.1 ∈ K ∧ e.2 ∈ K ∧ f.1 ∈ K ∧ f.2 ∈ K := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro E hE
    by_cases h : ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
        ¬ ∃ K, Mono χ K ∧ e.1 ∈ K ∧ e.2 ∈ K ∧ f.1 ∈ K ∧ f.2 ∈ K
    · exact ⟨E, subset_rfl, E.card, cov_single χ E, by omega, h⟩
    · push Not at h
      obtain ⟨e, he, f, hf, hef, K, hK, h1, h2, h3, h4⟩ := h
      have hfe : f ∈ E.erase e := Finset.mem_erase.2 ⟨hef.symm, hf⟩
      have c1 := Finset.card_erase_add_one he
      have c2 := Finset.card_erase_add_one hfe
      obtain ⟨M, hM, m, hC, hm, hr⟩ := ih ((E.erase e).erase f).card (by omega) _ rfl
      refine ⟨M, hM.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)), m + 1, ?_,
        by omega, hr⟩
      have hC2 : Cov χ (fun x y => x ∈ K ∧ y ∈ K) 1 :=
        ⟨{K}, by simpa using hK, by simp, by simp⟩
      refine cov_union hC hC2 ?_
      intro x y _ hxy
      by_cases ha : (x, y) = e
      · subst ha; exact Or.inr (Or.inl ⟨h1, h2⟩)
      by_cases hb : (x, y) = f
      · subst hb; exact Or.inr (Or.inl ⟨h3, h4⟩)
      · exact Or.inl (Finset.mem_erase.2 ⟨hb, Finset.mem_erase.2 ⟨ha, hxy⟩⟩)

lemma sum_half {n : ℕ} (f : Fin n → Fin n → ℝ) (hs : ∀ x y, f x y = f y x) (h0 : ∀ x, f x x = 0) :
    ∑ x, ∑ y, f x y = 2 * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2), f p.1 p.2 := by
  classical
  rw [← Finset.sum_product', Finset.univ_product_univ]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : Fin n × Fin n => p.1 < p.2)]
  have : ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => ¬ p.1 < p.2), f p.1 p.2
      = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), f p.1 p.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : Fin n × Fin n => p.1 = p.2)]
    rw [Finset.sum_eq_zero, zero_add]
    · refine Finset.sum_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact lt_of_le_of_ne (not_lt.1 hp.1) (Ne.symm hp.2)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨not_lt.2 hp.le, hp.ne'⟩
      · intro p _; rfl
      · intro p _; rfl
      · intro p _; exact hs _ _
    · intro p hp
      simp only [Finset.mem_filter] at hp
      rw [hp.2]; exact h0 _
  rw [this]; ring

lemma pairW {n : ℕ} (χ : ThreeColoring n) (l : Fin n → Fin 3) : ∃ (M : Fin n → Fin n → Prop) (m : ℕ),
    Rule χ l M ∧ Cov χ (Hr χ l) m ∧ 2 * (m : ℝ) ≤ ∑ x, ∑ y, W χ l M x y := by
  classical
  have hHs : ∀ x y, Hr χ l x y → Hr χ l y x := by
    rintro x y ⟨a, b, c⟩
    refine ⟨a.symm, ?_, ?_⟩
    · rw [Sym2.eq_swap]; exact c
    · rw [Sym2.eq_swap]; exact b
  set E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ Hr χ l p.1 p.2) with hE
  obtain ⟨M, hME, m, hC, hm, hr⟩ := pairing χ _ E rfl
  have hEm : ∀ x y, (x, y) ∈ E ↔ x < y ∧ Hr χ l x y := by intro x y; simp [hE]
  have hRule : Rule χ l (fun x y => (x, y) ∈ M ∨ (y, x) ∈ M) := by
    refine ⟨fun x y h => h.symm, ?_, ?_⟩
    · rintro x y (h | h)
      · exact ((hEm _ _).1 (hME h)).2
      · exact hHs _ _ ((hEm _ _).1 (hME h)).2
    · rintro x y z hyz h1 h2 ⟨h3, h4⟩
      have hK := mono_triple χ x y z h3 h4
      have hx : x ∈ ({x, y, z} : Finset (Fin n)) := by simp
      have hy : y ∈ ({x, y, z} : Finset (Fin n)) := by simp
      have hz : z ∈ ({x, y, z} : Finset (Fin n)) := by simp
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hr _ h1 _ h2 (by simp [hyz]) ⟨_, hK, hx, hy, hx, hz⟩
      · refine hr _ h1 _ h2 ?_ ⟨_, hK, hx, hy, hz, hx⟩
        intro h
        have a1 := ((hEm _ _).1 (hME h1)).1
        have a2 := ((hEm _ _).1 (hME h2)).1
        simp only [Prod.mk.injEq] at h
        rw [h.2] at a1; exact lt_irrefl _ a1
      · refine hr _ h1 _ h2 ?_ ⟨_, hK, hy, hx, hx, hz⟩
        intro h
        have a1 := ((hEm _ _).1 (hME h1)).1
        simp only [Prod.mk.injEq] at h
        rw [h.1] at a1; exact lt_irrefl _ a1
      · exact hr _ h1 _ h2 (by simp [hyz]) ⟨_, hK, hy, hx, hz, hx⟩
  refine ⟨fun x y => (x, y) ∈ M ∨ (y, x) ∈ M, m, hRule, ?_, ?_⟩
  · refine cov_mono hC ?_ le_rfl
    intro x y hxy h
    rcases lt_or_gt_of_ne hxy with h1 | h1
    · exact Or.inl ((hEm _ _).2 ⟨h1, h⟩)
    · exact Or.inr ((hEm _ _).2 ⟨h1, hHs _ _ h⟩)
  · rw [sum_half]
    · have : ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
          W χ l (fun x y => (x, y) ∈ M ∨ (y, x) ∈ M) p.1 p.2
          = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
            ((if p ∈ E then (1 / 2 : ℝ) else 0) + (if p ∈ M then (1 / 2 : ℝ) else 0)) := by
        apply Finset.sum_congr rfl
        rintro ⟨x, y⟩ hp
        have hp : x < y := by simpa using hp
        have h1 : (y, x) ∉ M := fun h => absurd ((hEm _ _).1 (hME h)).1 (not_lt.2 hp.le)
        unfold W
        by_cases h2 : (x, y) ∈ M
        · have h3 := hME h2
          simp only [h2, h3, true_or, if_true]; norm_num
        · by_cases h3 : Hr χ l x y
          · have : (x, y) ∈ E := (hEm _ _).2 ⟨hp, h3⟩
            simp [h1, h2, h3, this]
          · have : (x, y) ∉ E := fun h => h3 ((hEm _ _).1 h).2
            simp [h1, h2, h3, this]
      rw [this, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      have e1 : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).filter
          (fun p => p ∈ E) = E := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨((hEm _ _).1 h).1, h⟩⟩
      have e2 : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).filter
          (fun p => p ∈ M) = M := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨((hEm _ _).1 (hME h)).1, h⟩⟩
      rw [e1, e2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have : (2 : ℝ) * m ≤ E.card + M.card := by exact_mod_cast hm
      linarith
    · intro x y
      unfold W
      have a : ((x, y) ∈ M ∨ (y, x) ∈ M) ↔ ((y, x) ∈ M ∨ (x, y) ∈ M) := or_comm
      have b : Hr χ l x y ↔ Hr χ l y x := ⟨hHs _ _, hHs _ _⟩
      simp only [a, b]
      split_ifs <;> rfl
    · intro x
      unfold W
      have a : ¬ ((x, x) ∈ M ∨ (x, x) ∈ M) := fun h => (hRule.2.1 x x h).1 rfl
      have b : ¬ Hr χ l x x := fun h => h.1 rfl
      simp only [a, b, if_false]


lemma one_le_sum {V : Type*} (B : Finset V) (P : V → Prop) [DecidablePred P] (y : V → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (hu : ∀ j ∈ B, ∀ k ∈ B, P j → P k → j = k) (hy : ∀ j ∈ B, P j → y j ≤ K) :
    ∑ j ∈ B, (if P j then y j else 0) ≤ K := by
  classical
  by_cases h : ∃ j ∈ B, P j
  · obtain ⟨j, hj, hP⟩ := h
    rw [Finset.sum_eq_single j]
    · rw [if_pos hP]; exact hy j hj hP
    · intro k hk hkj
      rw [if_neg]
      intro hPk
      exact hkj (hu k hk j hj hPk hP)
    · intro h; exact absurd hj h
  · push Not at h
    rw [Finset.sum_eq_zero]
    · exact hK
    · intro j hj
      rw [if_neg (h j hj)]

lemma match_sum {V : Type*} (A : Finset V) (P : V → V → Prop) [∀ i, DecidablePred (P i)]
    (hs : ∀ i j, P i j → P j i)
    (hu : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, P i j → P i k → j = k) (x : V → ℝ) :
    ∑ i ∈ A, ∑ j ∈ A, (if P i j then x i * x j else 0) ≤ ∑ i ∈ A, x i ^ 2 := by
  have h1 : ∀ i ∈ A, ∑ j ∈ A, (if P i j then x i ^ 2 / 2 else 0) ≤ x i ^ 2 / 2 := by
    intro i hi
    exact one_le_sum A (P i) (fun _ => x i ^ 2 / 2) _ (by positivity) (hu i hi) (fun _ _ _ => le_rfl)
  have h2 : ∑ i ∈ A, ∑ j ∈ A, (if P i j then x j ^ 2 / 2 else 0) ≤ ∑ i ∈ A, x i ^ 2 / 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j hj
    exact one_le_sum A (fun i => P i j) (fun _ => x j ^ 2 / 2) _ (by positivity)
      (fun a ha b hb h h' => hu j hj a ha b hb (hs _ _ h) (hs _ _ h')) (fun _ _ _ => le_rfl)
  have h3 := Finset.sum_le_sum h1
  have h4 : ∑ i ∈ A, ∑ j ∈ A, (if P i j then x i * x j else 0) ≤
      ∑ i ∈ A, ∑ j ∈ A, (if P i j then x i ^ 2 / 2 else 0) +
      ∑ i ∈ A, ∑ j ∈ A, (if P i j then x j ^ 2 / 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    split_ifs
    · nlinarith [sq_nonneg (x i - x j)]
    · simp
  have h5 : ∑ i ∈ A, x i ^ 2 = ∑ i ∈ A, x i ^ 2 / 2 + ∑ i ∈ A, x i ^ 2 / 2 := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intros; ring
  linarith

lemma bip_sum {V : Type*} (A B : Finset V) (P : V → V → Prop) [∀ i, DecidablePred (P i)]
    (hu : ∀ i ∈ A, ∀ j ∈ B, ∀ k ∈ B, P i j → P i k → j = k) (x : V → ℝ) (hx : ∀ i, 0 ≤ x i)
    (m : ℝ) (hm0 : 0 ≤ m) (hm : ∀ j ∈ B, x j ≤ m) :
    ∑ i ∈ A, ∑ j ∈ B, (if P i j then x i * x j else 0) ≤ (∑ i ∈ A, x i) * m := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact one_le_sum B (P i) (fun j => x i * x j) _ (mul_nonneg (hx i) hm0) (hu i hi)
    (fun j hj _ => mul_le_mul_of_nonneg_left (hm j hj) (hx i))

lemma col1 (c li lj p q r : Fin 3) (h1 : c ≠ li) (h2 : c ≠ lj) (h3 : p ≠ c) (h4 : p ≠ li)
    (h5 : p ≠ lj) (h6 : q ≠ c) (h7 : q ≠ li) (h8 : r ≠ c) (h9 : r ≠ lj) : q = p ∧ r = p := by
  simp only [ne_eq, Fin.ext_iff] at *
  omega

lemma col2 (a b l r : Fin 3) (h1 : a ≠ b) (h2 : a ≠ l) (h3 : b ≠ l) (h4 : r ≠ a) (h5 : r ≠ l) :
    r = b := by
  simp only [ne_eq, Fin.ext_iff] at *
  omega

lemma pent {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (hs : ∀ x y, M x y → M y x) (S : Finset (Fin n)) {c1 c2 : Fin 3} {v a b b' a' : Fin n}
    (hv : v ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hb' : b' ∈ S) (ha' : a' ∈ S)
    (m1 : M v a) (m2 : M v b) (m3 : M v b') (m4 : M v a') (m5 : M a b) (m6 : M a b') (m7 : M a a')
    (m8 : M b b') (m9 : M b a') (m10 : M b' a')
    (e1 : χ s(v, a) = c1) (e2 : χ s(v, b) = c2) (e3 : χ s(v, b') = c2) (e4 : χ s(v, a') = c1)
    (e5 : χ s(a, b) = c1) (e6 : χ s(a, b') = c2) (e7 : χ s(a, a') = c2)
    (e8 : χ s(b, b') = c1) (e9 : χ s(b, a') = c2) (e10 : χ s(b', a') = c1) :
    ∃ q : Fin 5 → Fin n, (∀ i, q i ∈ S) ∧
      ∀ i j, i ≠ j → M (q i) (q j) ∧ χ s(q i, q j) = tau c1 c2 i j := by
  have sw : ∀ {x y : Fin n} {c : Fin 3}, χ s(x, y) = c → χ s(y, x) = c := by
    intro x y c h; rw [Sym2.eq_swap]; exact h
  refine ⟨![v, a, b, b', a'], ?_, ?_⟩
  · intro i
    fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact ⟨by assumption, by assumption⟩
      | exact ⟨hs _ _ (by assumption), sw (by assumption)⟩

lemma third (c1 c2 : Fin 3) (h : c1 ≠ c2) :
    ∃ c3 : Fin 3, c1 ≠ c3 ∧ c2 ≠ c3 ∧ ∀ c : Fin 3, c = c1 ∨ c = c2 ∨ c = c3 := by
  revert c1 c2; decide

lemma pentcol (c1 c2 lv la la' lb lb' p r x11 x12 x21 x22 : Fin 3) (h12 : c1 ≠ c2)
    (a1 : c1 ≠ la) (a2 : c1 ≠ la') (b1 : c2 ≠ lb) (b2 : c2 ≠ lb')
    (p0 : p ≠ c1) (p1 : p ≠ la) (p2 : p ≠ la') (r0 : r ≠ c2) (r1 : r ≠ lb) (r2 : r ≠ lb')
    (x1 : x11 ≠ la) (x2 : x11 ≠ lb) (x3 : x12 ≠ la) (x4 : x12 ≠ lb') (x5 : x21 ≠ la')
    (x6 : x21 ≠ lb) (x7 : x22 ≠ la') (x8 : x22 ≠ lb')
    (t1 : ¬ (x11 = p ∧ x21 = p)) (t2 : ¬ (x12 = p ∧ x22 = p))
    (t3 : ¬ (x11 = r ∧ x12 = r)) (t4 : ¬ (x21 = r ∧ x22 = r)) :
    p = c2 ∧ r = c1 ∧ ((x11 = c1 ∧ x12 = c2 ∧ x21 = c2 ∧ x22 = c1) ∨
      (x11 = c2 ∧ x12 = c1 ∧ x21 = c1 ∧ x22 = c2)) := by
  obtain ⟨c3, h13, h23, hall⟩ := third c1 c2 h12
  have := hall la
  have := hall la'
  have := hall lb
  have := hall lb'
  have := hall p
  have := hall r
  have := hall x11
  have := hall x12
  have := hall x21
  have := hall x22
  clear hall
  grind

open Classical in
lemma core_lemma {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (hR : Rule χ l M) (S : Finset (Fin n)) (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Hr χ l i j)
    (x : Fin n → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hxS : ∀ i, i ∉ S → x i = 0) (hx1 : ∑ i, x i = 1)
    (L : ℝ) (hst : ∀ i ∈ S, ∑ j, W χ l M i j * x j = L) (hne : S.Nonempty) :
    L ≤ 4 / 5 ∧ (4 / 5 - 1 / 2000 < L → ∃ q : Fin 5 → Fin n, ∃ c1 c2 : Fin 3, c1 ≠ c2 ∧
      (∀ i, q i ∈ S) ∧ ∀ i j, i ≠ j → M (q i) (q j) ∧ χ s(q i, q j) = tau c1 c2 i j) := by
  obtain ⟨hs, hH, hT⟩ := hR
  have sw : ∀ x y : Fin n, χ s(x, y) = χ s(y, x) := by intro x y; rw [Sym2.eq_swap]
  have hMne : ∀ i j, M i j → i ≠ j := fun i j h => (hH i j h).1
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 2 * L - 1 := ⟨_, rfl⟩
  have hd : ∀ i ∈ S, ∑ j, (if M i j then x j else 0) = σ + x i := by
    intro i hi
    have h1 : ∑ j, W χ l M i j * x j = ∑ j, (x j / 2 - (if j = i then x j / 2 else 0)
        + (if M i j then x j else 0) / 2) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ S
      · by_cases hij : j = i
        · subst hij
          have a : ¬ M j j := fun h => hMne _ _ h rfl
          have b : ¬ Hr χ l j j := fun h => h.1 rfl
          simp [W, a, b]
        · have b := hS i hi j hj (Ne.symm hij)
          by_cases hm : M i j
          · simp [W, hm, hij]
          · simp [W, hm, b, hij]; ring
      · simp [hxS j hj]
    rw [hst i hi, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, hx1,
      ← Finset.sum_div, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)] at h1
    linarith
  have mass : ∀ (T : Finset (Fin n)) (i : Fin n), ∑ j, (if M i j then x j else 0) ≤
      ∑ j ∈ T, (if M i j then x j else 0) + (1 - ∑ j ∈ T, x j) := by
    intro T i
    have h1 := Finset.sum_add_sum_compl T (fun j => (if M i j then x j else 0))
    have h2 := Finset.sum_add_sum_compl T x
    have h3 : ∑ j ∈ Tᶜ, (if M i j then x j else 0) ≤ ∑ j ∈ Tᶜ, x j := by
      apply Finset.sum_le_sum
      intro j _
      split_ifs
      · exact le_rfl
      · exact hx0 j
    linarith
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image S x hne
  have hmax' : ∀ i, x i ≤ x v := by
    intro i
    by_cases hi : i ∈ S
    · exact hmax i hi
    · rw [hxS i hi]; exact hx0 v
  obtain ⟨c1, c2, c12, c1v, c2v⟩ : ∃ c1 c2 : Fin 3, c1 ≠ c2 ∧ c1 ≠ l v ∧ c2 ≠ l v := by
    generalize l v = a; revert a; decide
  have key : ∀ c : Fin 3, ∀ i ∈ S.filter (fun i => M v i ∧ χ s(v, i) = c),
      ∀ j ∈ S.filter (fun i => M v i ∧ χ s(v, i) = c), i ≠ j →
      χ s(i, j) ≠ c ∧ χ s(i, j) ≠ l i ∧ χ s(i, j) ≠ l j ∧ c ≠ l i ∧ c ≠ l j := by
    intro c i hi j hj hij
    simp only [Finset.mem_filter] at hi hj
    obtain ⟨hi, mi, ci⟩ := hi
    obtain ⟨hj, mj, cj⟩ := hj
    have h1 := hS i hi j hj hij
    have h2 := hT v i j hij mi mj
    rw [ci, cj] at h2
    refine ⟨fun h => h2 ⟨rfl, h⟩, h1.2.1, h1.2.2, ?_, ?_⟩
    · rw [← ci]; exact (hH _ _ mi).2.2
    · rw [← cj]; exact (hH _ _ mj).2.2
  have uA : ∀ c : Fin 3, ∀ i ∈ S.filter (fun i => M v i ∧ χ s(v, i) = c),
      ∀ j ∈ S.filter (fun i => M v i ∧ χ s(v, i) = c),
      ∀ k ∈ S.filter (fun i => M v i ∧ χ s(v, i) = c), M i j → M i k → j = k := by
    intro c i hi j hj k hk mj mk
    by_contra hjk
    have h1 := key c i hi j hj (hMne _ _ mj)
    have h2 := key c i hi k hk (hMne _ _ mk)
    have h3 := key c j hj k hk hjk
    exact hT i j k hjk mj mk (col1 c (l i) (l j) _ _ _ h1.2.2.2.1 h1.2.2.2.2 h1.1 h1.2.1 h1.2.2.1
      h2.1 h2.2.1 h3.1 h3.2.1)
  obtain ⟨A, hA⟩ : ∃ A, A = S.filter (fun i => M v i ∧ χ s(v, i) = c1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = S.filter (fun i => M v i ∧ χ s(v, i) = c2) := ⟨_, rfl⟩
  have kA := key c1
  have kB := key c2
  have uAA := uA c1
  have uBB := uA c2
  rw [← hA] at kA uAA
  rw [← hB] at kB uBB
  have memA : ∀ i, i ∈ A ↔ i ∈ S ∧ M v i ∧ χ s(v, i) = c1 := by intro i; simp [hA]
  have memB : ∀ i, i ∈ B ↔ i ∈ S ∧ M v i ∧ χ s(v, i) = c2 := by intro i; simp [hB]
  have uBA : ∀ j ∈ B, ∀ i ∈ A, ∀ k ∈ A, (M j i ∧ χ s(j, i) = c2) → (M j k ∧ χ s(j, k) = c2) →
      i = k := by
    intro j _ i hi k hk h1 h2
    by_contra hik
    have h3 := kA i hi k hk hik
    have h4 : c2 ≠ l i := by rw [← h1.2]; exact (hH _ _ h1.1).2.2
    have h5 := col2 c1 c2 (l i) _ c12 h3.2.2.2.1 h4 h3.1 h3.2.1
    exact hT j i k hik h1.1 h2.1 ⟨h2.2.trans h1.2.symm, h5.trans h1.2.symm⟩
  have uAB : ∀ i ∈ A, ∀ j ∈ B, ∀ k ∈ B, (M i j ∧ χ s(i, j) ≠ c2) → (M i k ∧ χ s(i, k) ≠ c2) →
      j = k := by
    intro i _ j hj k hk h1 h2
    by_contra hjk
    have h3 := kB j hj k hk hjk
    have h4 := (hH _ _ h1.1).2.2
    have h5 := (hH _ _ h2.1).2.2
    have h6 := col2 c2 _ (l j) _ h1.2.symm h3.2.2.2.1 h4 h3.1 h3.2.1
    have h7 := col2 c2 _ (l k) _ h2.2.symm h3.2.2.2.2 h5 h3.1 h3.2.2.1
    exact hT i j k hjk h1.1 h2.1 ⟨h7.symm.trans h6, h6⟩
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact c12 (((memA i).1 h1).2.2.symm.trans ((memB i).1 h2).2.2)
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ i ∈ A, x i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ i ∈ B, x i := ⟨_, rfl⟩
  have hdab : σ + x v = a + b := by
    rw [← hd v hv, ha, hb, ← Finset.sum_union hAB]
    rw [← Finset.sum_filter]
    apply (Finset.sum_subset _ _).symm
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_union.1 hi with h | h
      · exact ((memA i).1 h).2.1
      · exact ((memB i).1 h).2.1
    · intro i hi hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      apply hxS
      intro hiS
      apply hi2
      by_cases hc : χ s(v, i) = c1
      · exact Finset.mem_union_left _ ((memA i).2 ⟨hiS, hi, hc⟩)
      · exact Finset.mem_union_right _ ((memB i).2 ⟨hiS, hi,
          col2 c1 c2 (l v) _ c12 c1v c2v hc (hH _ _ hi).2.1⟩)
  have ha0 : 0 ≤ a := ha ▸ Finset.sum_nonneg (fun i _ => hx0 i)
  have hb0 : 0 ≤ b := hb ▸ Finset.sum_nonneg (fun i _ => hx0 i)
  have deg : ∀ C ⊆ S, ∑ i ∈ C, x i * (∑ j, (if M i j then x j else 0)) =
      σ * (∑ i ∈ C, x i) + ∑ i ∈ C, x i ^ 2 := by
    intro C hC
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hd i (hC hi)]; ring
  have hASs : A ⊆ S := fun i hi => ((memA i).1 hi).1
  have hBSs : B ⊆ S := fun i hi => ((memB i).1 hi).1
  have up : ∀ (C T : Finset (Fin n)), ∑ i ∈ C, x i * (∑ j, (if M i j then x j else 0)) ≤
      ∑ i ∈ C, ∑ j ∈ T, (if M i j then x i * x j else 0) + (∑ i ∈ C, x i) * (1 - ∑ j ∈ T, x j) := by
    intro C T
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h1 := mul_le_mul_of_nonneg_left (mass T i) (hx0 i)
    have e : x i * ∑ j ∈ T, (if M i j then x j else 0) =
        ∑ j ∈ T, (if M i j then x i * x j else 0) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
    rw [mul_add, e] at h1
    exact h1
  have mAA := match_sum A M hs uAA x
  have mBB := match_sum B M hs uBB x
  have qA : a * σ ≤ a * (1 - a) := by
    have h1 := up A A
    rw [deg A hASs, ← ha] at h1
    linarith
  have qB : b * σ ≤ b * (1 - b) := by
    have h1 := up B B
    rw [deg B hBSs, ← hb] at h1
    linarith
  have qAB : ∀ mA mB : ℝ, 0 ≤ mA → 0 ≤ mB → (∀ i ∈ A, x i ≤ mA) → (∀ i ∈ B, x i ≤ mB) →
      (a + b) * (σ + (a + b) - 1) ≤ 2 * (b * mA + a * mB) := by
    intro mA mB hmA hmB h1 h2
    have s1 := bip_sum B A (fun j i => M j i ∧ χ s(j, i) = c2) uBA x hx0 mA hmA h1
    have s2 := bip_sum A B (fun i j => M i j ∧ χ s(i, j) ≠ c2) uAB x hx0 mB hmB h2
    rw [← hb] at s1
    rw [← ha] at s2
    have s3 : ∑ i ∈ A, ∑ j ∈ B, (if M i j then x i * x j else 0) =
        ∑ j ∈ B, ∑ i ∈ A, (if M j i then x j * x i else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      by_cases h : M i j
      · rw [if_pos h, if_pos (hs _ _ h)]; ring
      · rw [if_neg h, if_neg (fun h' => h (hs _ _ h'))]
    have s4 : ∑ i ∈ A, ∑ j ∈ B, (if M i j then x i * x j else 0) ≤
        ∑ i ∈ A, ∑ j ∈ B, (if (M i j ∧ χ s(i, j) ≠ c2) then x i * x j else 0) +
        ∑ j ∈ B, ∑ i ∈ A, (if (M j i ∧ χ s(j, i) = c2) then x j * x i else 0) := by
      rw [Finset.sum_comm (s := B), ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro j _
      by_cases h : M i j
      · have h' := hs _ _ h
        by_cases hc : χ s(i, j) = c2
        · have hc' : χ s(j, i) = c2 := by rw [sw]; exact hc
          rw [if_pos h, if_neg (fun h'' => h''.2 hc), if_pos ⟨h', hc'⟩]; linarith
        · have hc' : ¬ χ s(j, i) = c2 := by rw [sw]; exact hc
          rw [if_pos h, if_pos ⟨h, hc⟩, if_neg (fun h'' => hc' h''.2)]; linarith
      · have h' : ¬ M j i := fun h' => h (hs _ _ h')
        simp [h, h']
    have h3 := up A (A ∪ B)
    have h4 := up B (A ∪ B)
    rw [deg A hASs, Finset.sum_union hAB, ← ha, ← hb] at h3
    rw [deg B hBSs, Finset.sum_union hAB, ← ha, ← hb] at h4
    simp only [Finset.sum_union hAB, Finset.sum_add_distrib] at h3 h4
    rw [← s3] at h4
    nlinarith
  have hm0 := hx0 v
  have hm2 : σ + 2 * x v ≤ 1 := by
    have h1 := mass {v} v
    rw [hd v hv, Finset.sum_singleton, Finset.sum_singleton,
      if_neg (fun h => hMne _ _ h rfl)] at h1
    linarith
  have hσ35 : σ ≤ 3 / 5 := by
    by_contra hcon
    push Not at hcon
    have h1 := qAB (x v) (x v) hm0 hm0 (fun i _ => hmax' i) (fun i _ => hmax' i)
    have h2 : 0 < a + b := by linarith
    have h3 : (a + b) * (σ + (a + b) - 1) ≤ (a + b) * (2 * x v) := by linarith
    have h4 := le_of_mul_le_mul_left h3 h2
    linarith
  refine ⟨by linarith, ?_⟩
  intro hL
  have hσl : 599 / 1000 < σ := by linarith
  have hml : 198 / 1000 ≤ x v := by
    have h1 := qAB (x v) (x v) hm0 hm0 (fun i _ => hmax' i) (fun i _ => hmax' i)
    have h2 : 0 < a + b := by linarith
    have h3 : (a + b) * (σ + (a + b) - 1) ≤ (a + b) * (2 * x v) := by linarith
    have h4 := le_of_mul_le_mul_left h3 h2
    linarith
  have hmu : x v ≤ 2005 / 10000 := by linarith
  have hau : a ≤ 401 / 1000 := by
    rcases ha0.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have := le_of_mul_le_mul_left qA h; linarith
  have hbu : b ≤ 401 / 1000 := by
    rcases hb0.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have := le_of_mul_le_mul_left qB h; linarith
  have hal : 396 / 1000 ≤ a := by linarith
  have hbl : 396 / 1000 ≤ b := by linarith
  have hAn : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    rw [h, Finset.sum_empty] at ha; linarith
  have hBn : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    rw [h, Finset.sum_empty] at hb; linarith
  obtain ⟨a1, ha1, hma⟩ := Finset.exists_max_image A x hAn
  obtain ⟨b1, hb1, hmb⟩ := Finset.exists_max_image B x hBn
  have low : 797 / 1000 * (396 / 1000) ≤ (a + b) * (σ + (a + b) - 1) := by
    apply mul_le_mul <;> linarith
  have xa1 : 19 / 100 ≤ x a1 := by
    have h1 := qAB (x a1) (x v) (hx0 _) hm0 hma (fun i _ => hmax' i)
    have h2 : a * x v ≤ 401 / 1000 * (2005 / 10000) := by apply mul_le_mul <;> linarith
    have h3 : b * x a1 ≤ 401 / 1000 * x a1 := mul_le_mul_of_nonneg_right hbu (hx0 _)
    linarith
  have xb1 : 19 / 100 ≤ x b1 := by
    have h1 := qAB (x v) (x b1) hm0 (hx0 _) (fun i _ => hmax' i) hmb
    have h2 : b * x v ≤ 401 / 1000 * (2005 / 10000) := by apply mul_le_mul <;> linarith
    have h3 : a * x b1 ≤ 401 / 1000 * x b1 := mul_le_mul_of_nonneg_right hau (hx0 _)
    linarith
  have mate : ∀ (C : Finset (Fin n)) (c : ℝ) (a1 : Fin n), C ⊆ S → a1 ∈ C → c = ∑ i ∈ C, x i →
      396 / 1000 ≤ c → 19 / 100 ≤ x a1 →
      (∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, M i j → M i k → j = k) → ∃ a2 ∈ C, M a1 a2 ∧ 18 / 100 ≤ x a2 := by
    intro C c a1 hCS h1 hc hcl hx1 hu
    have h2 := mass C a1
    rw [hd a1 (hCS h1), ← hc] at h2
    by_cases hex : ∃ a2 ∈ C, M a1 a2
    · obtain ⟨a2, h3, h4⟩ := hex
      refine ⟨a2, h3, h4, ?_⟩
      have h5 := one_le_sum C (M a1) x (x a2) (hx0 _) (hu a1 h1)
        (fun j hj hm => by rw [hu a1 h1 j hj a2 h3 hm h4])
      linarith
    · push Not at hex
      rw [Finset.sum_eq_zero (fun j hj => if_neg (hex j hj))] at h2
      linarith
  obtain ⟨a2, ha2, ma, xa2⟩ := mate A a a1 hASs ha1 ha hal xa1 uAA
  obtain ⟨b2, hb2, mb, xb2⟩ := mate B b b1 hBSs hb1 hb hbl xb1 uBB
  have heavy : ∀ i ∈ S, ∀ j, i ≠ j → 18 / 100 ≤ x i → 18 / 100 ≤ x j → M i j := by
    intro i hi j hij h1 h2
    by_contra hm
    have h3 := mass {i, j} i
    rw [hd i hi, Finset.sum_pair hij, Finset.sum_pair hij, if_neg hm,
      if_neg (fun h => hMne _ _ h rfl)] at h3
    linarith
  have dAB : ∀ i ∈ A, ∀ j ∈ B, i ≠ j := fun i hi j hj h =>
    (Finset.disjoint_left.1 hAB hi) (h ▸ hj)
  have a1' := (memA a1).1 ha1
  have a2' := (memA a2).1 ha2
  have b1' := (memB b1).1 hb1
  have b2' := (memB b2).1 hb2
  have m11 := heavy a1 a1'.1 b1 (dAB _ ha1 _ hb1) (by linarith) (by linarith)
  have m12 := heavy a1 a1'.1 b2 (dAB _ ha1 _ hb2) (by linarith) (by linarith)
  have m21 := heavy a2 a2'.1 b1 (dAB _ ha2 _ hb1) (by linarith) (by linarith)
  have m22 := heavy a2 a2'.1 b2 (dAB _ ha2 _ hb2) (by linarith) (by linarith)
  have na := hMne _ _ ma
  have nb := hMne _ _ mb
  have ka := kA a1 ha1 a2 ha2 na
  have kb := kB b1 hb1 b2 hb2 nb
  have R := pentcol c1 c2 (l v) (l a1) (l a2) (l b1) (l b2) (χ s(a1, a2)) (χ s(b1, b2))
    (χ s(a1, b1)) (χ s(a1, b2)) (χ s(a2, b1)) (χ s(a2, b2)) c12 ka.2.2.2.1 ka.2.2.2.2
    kb.2.2.2.1 kb.2.2.2.2 ka.1 ka.2.1 ka.2.2.1 kb.1 kb.2.1 kb.2.2.1
    (hH _ _ m11).2.1 (hH _ _ m11).2.2 (hH _ _ m12).2.1 (hH _ _ m12).2.2
    (hH _ _ m21).2.1 (hH _ _ m21).2.2 (hH _ _ m22).2.1 (hH _ _ m22).2.2
    (hT a1 a2 b1 (dAB _ ha2 _ hb1) ma m11) (hT a1 a2 b2 (dAB _ ha2 _ hb2) ma m12)
    (by
      have := hT b1 b2 a1 (dAB _ ha1 _ hb2).symm mb (hs _ _ m11)
      rwa [sw b1 a1, sw b2 a1] at this)
    (by
      have := hT b1 b2 a2 (dAB _ ha2 _ hb2).symm mb (hs _ _ m21)
      rwa [sw b1 a2, sw b2 a2] at this)
  obtain ⟨r1, r2, r3 | r3⟩ := R
  · obtain ⟨q, h1, h2⟩ := pent (l := l) hs S (c1 := c1) (c2 := c2) hv a1'.1 b1'.1 b2'.1 a2'.1
      a1'.2.1 b1'.2.1 b2'.2.1 a2'.2.1 m11 m12 ma mb (hs _ _ m21) (hs _ _ m22) a1'.2.2 b1'.2.2
      b2'.2.2 a2'.2.2 r3.1 r3.2.1 r1 r2 (by rw [sw]; exact r3.2.2.1) (by rw [sw]; exact r3.2.2.2)
    exact ⟨q, c1, c2, c12, h1, h2⟩
  · obtain ⟨q, h1, h2⟩ := pent (l := l) hs S (c1 := c1) (c2 := c2) hv a1'.1 b2'.1 b1'.1 a2'.1
      a1'.2.1 b2'.2.1 b1'.2.1 a2'.2.1 m12 m11 ma (hs _ _ mb) (hs _ _ m22) (hs _ _ m21) a1'.2.2
      b2'.2.2 b1'.2.2 a2'.2.2 r3.2.1 r3.1 r1 (by rw [sw]; exact r2)
      (by rw [sw]; exact r3.2.2.2) (by rw [sw]; exact r3.2.2.1)
    exact ⟨q, c1, c2, c12, h1, h2⟩

noncomputable def GG {n : ℕ} (w : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, w i j * x j

noncomputable def FF {n : ℕ} (w : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ := ∑ i, x i * GG w x i

lemma FF_shift {n : ℕ} (w : Fin n → Fin n → ℝ) (hs : ∀ i j, w i j = w j i) (h0 : ∀ i, w i i = 0)
    (y : Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    FF w (fun k => y k + t * ((if k = i then 1 else 0) - (if k = j then 1 else 0))) =
      FF w y + 2 * t * (GG w y i - GG w y j) - 2 * t ^ 2 * w i j := by
  have h1 : ∀ a, GG w (fun k => y k + t * ((if k = i then 1 else 0) - (if k = j then 1 else 0))) a
      = GG w y a + t * (w a i - w a j) := by
    intro a
    unfold GG
    have : ∀ k, w a k * (y k + t * ((if k = i then 1 else 0) - (if k = j then 1 else 0))) =
        w a k * y k + ((if k = i then t * w a k else 0) - (if k = j then t * w a k else 0)) := by
      intro k; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  have h2 : ∀ b, ∑ a, y a * w a b = GG w y b := by
    intro b; unfold GG; apply Finset.sum_congr rfl; intro a _; rw [hs a b]; ring
  unfold FF
  simp only [h1]
  have : ∀ a, (y a + t * ((if a = i then 1 else 0) - (if a = j then 1 else 0))) *
      (GG w y a + t * (w a i - w a j)) = y a * GG w y a + t * (y a * w a i) - t * (y a * w a j) +
      ((if a = i then t * (GG w y a + t * (w a i - w a j)) else 0) -
        (if a = j then t * (GG w y a + t * (w a i - w a j)) else 0)) := by
    intro a; split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, ← Finset.mul_sum, h2, h0]
  rw [hs j i]; ring

lemma lag {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (hR : Rule χ l M) : ∀ (N : ℕ) (S : Finset (Fin n)), S.card = N → ∀ x : Fin n → ℝ,
    (∀ i, 0 ≤ x i) → (∀ i, i ∉ S → x i = 0) → ∑ i, x i = 1 →
    FF (W χ l M) x ≤ 4 / 5 ∧ (4 / 5 - 1 / 2000 < FF (W χ l M) x →
      ∃ q : Fin 5 → Fin n, ∃ c1 c2 : Fin 3, c1 ≠ c2 ∧
      (∀ i, q i ∈ S) ∧ ∀ i j, i ≠ j → M (q i) (q j) ∧ χ s(q i, q j) = tau c1 c2 i j) := by
  classical
  have hHs : ∀ x y, Hr χ l x y → Hr χ l y x := by
    rintro x y ⟨a, b, c⟩
    refine ⟨a.symm, ?_, ?_⟩
    · rw [Sym2.eq_swap]; exact c
    · rw [Sym2.eq_swap]; exact b
  have ws : ∀ i j, W χ l M i j = W χ l M j i := by
    intro i j
    have a : M i j ↔ M j i := ⟨hR.1 _ _, hR.1 _ _⟩
    have b : Hr χ l i j ↔ Hr χ l j i := ⟨hHs _ _, hHs _ _⟩
    unfold W
    simp only [a, b]
  have w0 : ∀ i, W χ l M i i = 0 := by
    intro i
    have a : ¬ M i i := fun h => (hR.2.1 _ _ h).1 rfl
    have b : ¬ Hr χ l i i := fun h => h.1 rfl
    simp [W, a, b]
  have w1 : ∀ i j, W χ l M i j ≤ 1 := by
    intro i j; unfold W; split_ifs <;> norm_num
  intro N
  induction N with
  | zero =>
    intro S hS x _ h2 h3
    rw [Finset.card_eq_zero] at hS
    subst hS
    rw [Finset.sum_eq_zero (fun i _ => h2 i (by simp))] at h3
    norm_num at h3
  | succ N ih =>
    intro S hS x hx0 hxS hx1
    let K : Set (Fin n → ℝ) := stdSimplex ℝ (Fin n) ∩ {x | ∀ i, i ∉ S → x i = 0}
    have hK : IsCompact K := by
      apply (isCompact_stdSimplex ℝ (Fin n)).inter_right
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    have hcont : Continuous (FF (W χ l M)) := by
      unfold FF GG; fun_prop
    obtain ⟨y, hyK, hymax⟩ := hK.exists_isMaxOn ⟨x, ⟨hx0, hx1⟩, hxS⟩ hcont.continuousOn
    have hmax : ∀ z : Fin n → ℝ, (∀ i, 0 ≤ z i) → ∑ i, z i = 1 → (∀ i, i ∉ S → z i = 0) →
        FF (W χ l M) z ≤ FF (W χ l M) y := fun z h1 h2 h3 => hymax ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨⟨hy0, hy1⟩, hyS⟩ := hyK
    have hyS : ∀ i, i ∉ S → y i = 0 := hyS
    have hxy := hmax x hx0 hx1 hxS
    -- reduction to smaller support
    have red : ∀ z : Fin n → ℝ, ∀ j ∈ S, (∀ i, 0 ≤ z i) → ∑ i, z i = 1 → (∀ i, i ∉ S → z i = 0) →
        z j = 0 → FF (W χ l M) y ≤ FF (W χ l M) z →
        FF (W χ l M) x ≤ 4 / 5 ∧ (4 / 5 - 1 / 2000 < FF (W χ l M) x →
      ∃ q : Fin 5 → Fin n, ∃ c1 c2 : Fin 3, c1 ≠ c2 ∧
      (∀ i, q i ∈ S) ∧ ∀ i j, i ≠ j → M (q i) (q j) ∧ χ s(q i, q j) = tau c1 c2 i j) := by
      intro z j hj h1 h2 h3 h4 h5
      have hc : (S.erase j).card = N := by rw [Finset.card_erase_of_mem hj, hS]; rfl
      obtain ⟨r1, r2⟩ := ih (S.erase j) hc z h1 (by
        intro i hi
        by_cases hij : i = j
        · rw [hij]; exact h4
        · exact h3 i (fun h => hi (Finset.mem_erase.2 ⟨hij, h⟩))) h2
      refine ⟨by linarith, fun h => ?_⟩
      obtain ⟨q, c1, c2, e1, e2, e3⟩ := r2 (by linarith)
      exact ⟨q, c1, c2, e1, fun i => Finset.mem_of_mem_erase (e2 i), e3⟩
    -- feasibility of shifts
    have feas : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ t : ℝ, 0 ≤ t → t ≤ y j →
        (∀ k, 0 ≤ y k + t * ((if k = i then 1 else 0) - (if k = j then 1 else 0))) ∧
        ∑ k, (y k + t * ((if k = i then 1 else 0) - (if k = j then 1 else 0))) = 1 ∧
        (∀ k, k ∉ S → y k + t * ((if k = i then 1 else 0) - (if k = j then 1 else 0)) = 0) := by
      intro i hi j hj hij t ht htj
      refine ⟨?_, ?_, ?_⟩
      · intro k
        have := hy0 k
        by_cases h1 : k = i
        · have h2 : k ≠ j := by rw [h1]; exact hij
          rw [if_pos h1, if_neg h2]; linarith
        · by_cases h2 : k = j
          · rw [if_neg h1, if_pos h2, h2]; linarith
          · rw [if_neg h1, if_neg h2]; linarith
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        simp [hy1]
      · intro k hk
        have h1 : k ≠ i := fun h => hk (h ▸ hi)
        have h2 : k ≠ j := fun h => hk (h ▸ hj)
        rw [if_neg h1, if_neg h2, hyS k hk]; ring
    by_cases hz : ∃ i ∈ S, y i = 0
    · obtain ⟨i, hi, h⟩ := hz
      exact red y i hi hy0 hy1 hyS h le_rfl
    push Not at hz
    by_cases hcl : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ¬ Hr χ l i j ∧
        GG (W χ l M) y j ≤ GG (W χ l M) y i
    · obtain ⟨i, hi, j, hj, hij, hH, hg⟩ := hcl
      have hw : W χ l M i j = 0 := by
        have : ¬ M i j := fun h => hH (hR.2.1 _ _ h)
        simp [W, this, hH]
      obtain ⟨f1, f2, f3⟩ := feas i hi j hj hij (y j) (hy0 j) le_rfl
      refine red _ j hj f1 f2 f3 ?_ ?_
      · simp [hij.symm]
      · rw [FF_shift _ ws w0, hw]
        have := mul_nonneg (hy0 j) (sub_nonneg.2 hg)
        linarith
    push Not at hcl
    have clq : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Hr χ l i j := by
      intro i hi j hj hij
      by_contra h
      have h1 := hcl i hi j hj hij h
      have h2 := hcl j hj i hi hij.symm (fun h' => h (hHs _ _ h'))
      linarith
    have stat : ∀ i ∈ S, ∀ j ∈ S, GG (W χ l M) y i ≤ GG (W χ l M) y j := by
      intro i hi j hj
      by_contra hcon
      push Not at hcon
      have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hcon
      have hyj : 0 < y j := lt_of_le_of_ne (hy0 j) (Ne.symm (hz j hj))
      obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ y j ∧
          t < GG (W χ l M) y i - GG (W χ l M) y j := by
        refine ⟨min (y j) ((GG (W χ l M) y i - GG (W χ l M) y j) / 2), ?_, min_le_left _ _, ?_⟩
        · apply lt_min hyj; linarith
        · apply lt_of_le_of_lt (min_le_right _ _); linarith
      obtain ⟨f1, f2, f3⟩ := feas i hi j hj hij t ht0.le ht1
      have h1 := hmax _ f1 f2 f3
      rw [FF_shift _ ws w0] at h1
      have h2 := mul_pos ht0 (sub_pos.2 ht2)
      have h3 : t ^ 2 * W χ l M i j ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left (w1 i j) (sq_nonneg t)
      nlinarith
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i0, hi0⟩ := hne
    have hF : FF (W χ l M) y = GG (W χ l M) y i0 := by
      unfold FF
      have : ∀ i, y i * GG (W χ l M) y i = y i * GG (W χ l M) y i0 := by
        intro i
        by_cases hi : i ∈ S
        · rw [le_antisymm (stat i hi i0 hi0) (stat i0 hi0 i hi)]
        · rw [hyS i hi]; ring
      simp only [this]
      rw [← Finset.sum_mul, hy1, one_mul]
    obtain ⟨r1, r2⟩ := core_lemma hR S clq y hy0 hyS hy1 (GG (W χ l M) y i0)
      (fun i hi => le_antisymm (stat i hi i0 hi0) (stat i0 hi0 i hi)) ⟨i0, hi0⟩
    exact ⟨by linarith, fun h => r2 (by linarith)⟩


lemma read1 : ∀ f0 f1 f2 f3 f4 g0 g1 g2 g3 g4 : Bool,
    ((!g0 || (!(f1 == f0 && f0) && !(f4 == f0 && f0) && !(f2 == f0 && !f0) && !(f3 == f0 && !f0))) &&
    (!g1 || (!(f2 == f1 && f1) && !(f0 == f1 && f1) && !(f3 == f1 && !f1) && !(f4 == f1 && !f1))) &&
    (!g2 || (!(f3 == f2 && f2) && !(f1 == f2 && f2) && !(f4 == f2 && !f2) && !(f0 == f2 && !f2))) &&
    (!g3 || (!(f4 == f3 && f3) && !(f2 == f3 && f3) && !(f0 == f3 && !f3) && !(f1 == f3 && !f3))) &&
    (!g4 || (!(f0 == f4 && f4) && !(f3 == f4 && f4) && !(f1 == f4 && !f4) && !(f2 == f4 && !f4))))
      = true → g0.toNat + g1.toNat + g2.toNat + g3.toNat + g4.toNat ≤ 2 := by
  decide

lemma read2 : ∀ (i : Fin 5) (f : Fin 5 → Bool),
    (∀ j k, j ≠ i → k ≠ i → j ≠ k → ¬ (f k = f j ∧ adj5 j k = f j)) → ∀ j, j ≠ i → f j = adj5 i j := by
  decide

lemma adj_ex : ∀ (i : Fin 5) (b : Bool), ∃ j, j ≠ i ∧ adj5 i j = b := by decide

lemma adj_common : ∀ i j : Fin 5, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ adj5 i k = !adj5 i j ∧
    adj5 j k = !adj5 i j := by decide

lemma unif {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (hR : Rule χ l M) (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∑ i ∈ S, ∑ j ∈ S, W χ l M i j ≤ 4 / 5 * (S.card : ℝ) ^ 2 ∧
    ((4 / 5 - 1 / 2000) * (S.card : ℝ) ^ 2 < ∑ i ∈ S, ∑ j ∈ S, W χ l M i j →
      ∃ q : Fin 5 → Fin n, ∃ c1 c2 : Fin 3, c1 ≠ c2 ∧
      (∀ i, q i ∈ S) ∧ ∀ i j, i ≠ j → M (q i) (q j) ∧ χ s(q i, q j) = tau c1 c2 i j) := by
  classical
  have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 hS
  have h := lag hR _ S rfl (fun i => if i ∈ S then 1 / (S.card : ℝ) else 0)
    (by intro i; split_ifs <;> positivity) (by intro i hi; simp [hi])
    (by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; field_simp)
  have hF : FF (W χ l M) (fun i => if i ∈ S then 1 / (S.card : ℝ) else 0) =
      (∑ i ∈ S, ∑ j ∈ S, W χ l M i j) / (S.card : ℝ) ^ 2 := by
    unfold FF GG
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul]
    field_simp
  rw [hF] at h
  have hc2 : (0 : ℝ) < (S.card : ℝ) ^ 2 := by positivity
  refine ⟨(div_le_iff₀ hc2).1 h.1, fun h' => h.2 ((lt_div_iff₀ hc2).2 h')⟩

set_option maxHeartbeats 4000000 in
lemma stageA (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ χ : ThreeColoring n,
    2 / 5 * (n : ℝ) ^ 2 ≤ coverNumber χ → ∃ (c1 c2 c3 : Fin 3) (X : Fin 5 → Finset (Fin n)),
      Core χ c1 c2 c3 X ε := by
  classical
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 10000 ∧ 20 * δ ≤ ε := by
    refine ⟨min (1 / 10000) (ε / 20), by positivity, min_le_left _ _, ?_⟩
    have := min_le_right (1 / 10000) (ε / 20)
    linarith
  obtain ⟨N1, hN1⟩ := prelim (δ ^ 2 / 2) (by positivity)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (5 / δ)
  refine ⟨max N1 (N2 + 1), ?_⟩
  intro n hn χ hcov
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnδ : 5 < δ * n := by
    have h1 : (N2 : ℝ) ≤ n := by exact_mod_cast (by omega : N2 ≤ n)
    rw [div_lt_iff₀ hδ0] at hN2
    nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨l, m0, hC0, hm0⟩ := hN1 n hn1 χ
  obtain ⟨M, m, hR, hC, hm⟩ := pairW χ l
  have hR' := hR
  obtain ⟨hs, hH, hT⟩ := hR'
  have sw : ∀ x y : Fin n, χ s(x, y) = χ s(y, x) := by intro x y; rw [Sym2.eq_swap]
  have hcn : coverNumber χ ≤ m0 + m := by
    apply cov_cover
    refine cov_union hC0 hC ?_
    intro x y hxy _
    by_cases h1 : χ s(x, y) = l x
    · exact Or.inl h1
    · by_cases h2 : χ s(x, y) = l y
      · refine Or.inr (Or.inr (Or.inl ?_)); rw [sw]; exact h2
      · exact Or.inr (Or.inl ⟨hxy, h1, h2⟩)
  have htot : (4 / 5 - δ ^ 2) * (n : ℝ) ^ 2 ≤ ∑ x, ∑ y, W χ l M x y := by
    have : (coverNumber χ : ℝ) ≤ m0 + m := by exact_mod_cast hcn
    nlinarith
  have w0 : ∀ i j, 0 ≤ W χ l M i j := by
    intro i j; unfold W; split_ifs <;> norm_num
  have w1 : ∀ i j, W χ l M i j ≤ 1 := by
    intro i j; unfold W; split_ifs <;> norm_num
  have hHs : ∀ x y, Hr χ l x y → Hr χ l y x := by
    rintro x y ⟨a, b, c⟩
    exact ⟨a.symm, by rw [sw]; exact c, by rw [sw]; exact b⟩
  have ws : ∀ i j, W χ l M i j = W χ l M j i := by
    intro i j
    have a : M i j ↔ M j i := ⟨hs _ _, hs _ _⟩
    have b : Hr χ l i j ↔ Hr χ l j i := ⟨hHs _ _, hHs _ _⟩
    unfold W
    simp only [a, b]
  have wz : ∀ i j, ¬ Hr χ l i j → W χ l M i j = 0 := by
    intro i j h
    have a : ¬ M i j := fun h' => h (hH _ _ h')
    simp [W, a, h]
  have split : ∀ B : Finset (Fin n), ∑ x, ∑ y, W χ l M x y ≤
      ∑ x ∈ Bᶜ, ∑ y ∈ Bᶜ, W χ l M x y + 2 * ∑ x ∈ B, ∑ y, W χ l M x y := by
    intro B
    rw [← Finset.sum_add_sum_compl B]
    have h1 : ∑ x ∈ Bᶜ, ∑ y, W χ l M x y =
        ∑ x ∈ Bᶜ, ∑ y ∈ B, W χ l M x y + ∑ x ∈ Bᶜ, ∑ y ∈ Bᶜ, W χ l M x y := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_add_sum_compl]
    have h2 : ∑ x ∈ Bᶜ, ∑ y ∈ B, W χ l M x y ≤ ∑ x ∈ B, ∑ y, W χ l M x y := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro y _
      calc ∑ x ∈ Bᶜ, W χ l M x y ≤ ∑ x, W χ l M x y :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => w0 i y)
        _ = ∑ x, W χ l M y x := Finset.sum_congr rfl (fun x _ => ws x y)
    linarith
  obtain ⟨B0, hB0⟩ : ∃ B0, B0 = (Finset.univ : Finset (Fin n)).filter
      (fun i => ∑ j, W χ l M i j < (4 / 5 - δ) * n) := ⟨_, rfl⟩
  have hBc : (B0.card : ℝ) ≤ 12 / 10 * δ * n := by
    by_contra hcon
    push Not at hcon
    obtain ⟨b, hb⟩ : ∃ b, b = ⌈δ * n⌉₊ := ⟨_, rfl⟩
    have b1 : δ * n ≤ b := hb ▸ Nat.le_ceil _
    have b2 : (b : ℝ) < δ * n + 1 := hb ▸ Nat.ceil_lt_add_one (by positivity)
    have b3 : b ≤ B0.card := by
      have : (b : ℝ) ≤ B0.card := by linarith
      exact_mod_cast this
    obtain ⟨B, hBB, hBcard⟩ := Finset.exists_subset_card_eq b3
    have h1 := split B
    have hcc : (Bᶜ.card : ℝ) = n - b := by
      have := Finset.card_add_card_compl B
      rw [Fintype.card_fin, hBcard] at this
      have : (b : ℝ) + Bᶜ.card = n := by exact_mod_cast this
      linarith
    have hne : Bᶜ.Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < Bᶜ.card := by rw [hcc]; nlinarith
      exact_mod_cast this
    have h2 := (unif hR Bᶜ hne).1
    rw [hcc] at h2
    have h3 : ∑ x ∈ B, ∑ y, W χ l M x y ≤ b * ((4 / 5 - δ) * n) := by
      rw [← hBcard, ← nsmul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro x hx
      have := hBB hx
      rw [hB0, Finset.mem_filter] at this
      exact this.2.le
    have h4 : ((b : ℝ) - δ * n) * (b - 12 / 10 * (δ * n)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h5 : 0 < δ * n := by linarith
    have h6 : (δ * n) * (δ * n) ≤ (δ * n) * b := mul_le_mul_of_nonneg_left b1 h5.le
    have h7 : 0 < (δ * n) * (δ * n) := by positivity
    nlinarith
  have hBn : (B0ᶜ.card : ℝ) = n - B0.card := by
    have := Finset.card_add_card_compl B0
    rw [Fintype.card_fin] at this
    have : (B0.card : ℝ) + B0ᶜ.card = n := by exact_mod_cast this
    linarith
  have hSne : B0ᶜ.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < B0ᶜ.card := by rw [hBn]; nlinarith
    exact_mod_cast this
  obtain ⟨q, c1, c2, c12, hqS, hq⟩ := (unif hR B0ᶜ hSne).2 (by
    have h1 := split B0
    have h3 : ∑ x ∈ B0, ∑ y, W χ l M x y ≤ B0.card * (n : ℝ) := by
      rw [← nsmul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro x _
      calc ∑ y, W χ l M x y ≤ ∑ y : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun y _ => w1 x y)
        _ = n := by simp
    have h4 : (B0.card : ℝ) * n ≤ 12 / 10 * δ * n * n := mul_le_mul_of_nonneg_right hBc hn0.le
    have h5 : (B0ᶜ.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [hBn]; have : (0 : ℝ) ≤ B0.card := by positivity
      linarith
    have h6 : δ * (n : ℝ) ^ 2 ≤ 1 / 10000 * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hδ1 (by positivity)
    have h7 : δ ^ 2 * (n : ℝ) ^ 2 ≤ 1 / 10000 * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have h8 : 0 < (n : ℝ) ^ 2 := by positivity
    nlinarith)
  obtain ⟨c3, c13, c23, hall⟩ := third c1 c2 c12
  have hdeg : ∀ i ∈ B0ᶜ, (4 / 5 - δ) * n ≤ ∑ j, W χ l M i j := by
    intro i hi
    rw [Finset.mem_compl, hB0, Finset.mem_filter] at hi
    push Not at hi
    exact hi (Finset.mem_univ _)
  have tau1 : ∀ i j, adj5 i j = true → tau c1 c2 i j = c1 := by intro i j h; simp [tau, h]
  have tau2 : ∀ i j, adj5 i j = false → tau c1 c2 i j = c2 := by intro i j h; simp [tau, h]
  have lq : ∀ i, l (q i) = c3 := by
    intro i
    obtain ⟨j, hj, hj'⟩ := adj_ex i true
    obtain ⟨k, hk, hk'⟩ := adj_ex i false
    have h1 := hq i j hj.symm
    have h2 := hq i k hk.symm
    have h3 := (hH _ _ h1.1).2.1
    have h4 := (hH _ _ h2.1).2.1
    rw [h1.2, tau1 _ _ hj'] at h3
    rw [h2.2, tau2 _ _ hk'] at h4
    rcases hall (l (q i)) with h | h | h
    · exact absurd h.symm h3
    · exact absurd h.symm h4
    · exact h
  have colq : ∀ x i, Hr χ l x (q i) → χ s(x, q i) = c1 ∨ χ s(x, q i) = c2 := by
    intro x i h
    have h1 := h.2.2
    rw [lq] at h1
    rcases hall (χ s(x, q i)) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h h1
  -- the boolean rule
  have brule : ∀ x i j, i ≠ j → M x (q i) → Hr χ l x (q j) →
      ¬ (decide (χ s(x, q j) = c1) = decide (χ s(x, q i) = c1) ∧
        adj5 i j = decide (χ s(x, q i) = c1)) := by
    rintro x i j hij hM hHj ⟨h1, h2⟩
    have h3 := (hq i j hij)
    -- triangle at q i : x, q j
    have hr := hT (q i) x (q j) (hHj.1) (hs _ _ hM) h3.1
    apply hr
    rw [h3.2, sw (q i) x]
    rcases colq x i (hH _ _ hM) with h | h
    · rw [h] at h1 h2 ⊢
      simp only [decide_true] at h1 h2
      exact ⟨tau1 _ _ h2, by simpa using h1⟩
    · have hne : ¬ χ s(x, q i) = c1 := by rw [h]; exact c12.symm
      simp only [hne, decide_false] at h1 h2
      have h4 : ¬ χ s(x, q j) = c1 := by simpa using h1
      rw [h]
      exact ⟨tau2 _ _ h2, (colq x j hHj).resolve_left h4⟩
  obtain ⟨X, hX⟩ : ∃ X : Fin 5 → Finset (Fin n), X = fun i => (Finset.univ : Finset (Fin n)).filter
      (fun x => x ∈ B0ᶜ ∧ ¬ Hr χ l x (q i) ∧ ∀ j, j ≠ i → M x (q j)) := ⟨_, rfl⟩
  have memX : ∀ i x, x ∈ X i ↔ x ∈ B0ᶜ ∧ ¬ Hr χ l x (q i) ∧ ∀ j, j ≠ i → M x (q j) := by
    intro i x; rw [hX]; simp
  obtain ⟨Bad, hBad⟩ : ∃ Bad, Bad = (Finset.univ : Finset (Fin n)).filter
      (fun x => ¬ ∃ i, ¬ Hr χ l x (q i) ∧ ∀ j, j ≠ i → M x (q j)) := ⟨_, rfl⟩
  have hQ : ∀ x, ∑ i, W χ l M x (q i) ≤ 4 - (if x ∈ Bad then 1 / 2 else 0) := by
    intro x
    by_cases hall5 : ∀ i, Hr χ l x (q i)
    · have hb : ∑ i, W χ l M x (q i) ≤ 7 / 2 := by
        have e : ∀ i, W χ l M x (q i) = 1 / 2 + ((decide (M x (q i))).toNat : ℝ) / 2 := by
          intro i
          by_cases h : M x (q i)
          · simp [W, h]; norm_num
          · simp [W, h, hall5 i]
        have B := brule x
        have r := read1 (decide (χ s(x, q 0) = c1)) (decide (χ s(x, q 1) = c1))
          (decide (χ s(x, q 2) = c1)) (decide (χ s(x, q 3) = c1)) (decide (χ s(x, q 4) = c1))
          (decide (M x (q 0))) (decide (M x (q 1))) (decide (M x (q 2))) (decide (M x (q 3)))
          (decide (M x (q 4))) (by
            have B' : ∀ i j, i ≠ j → decide (M x (q i)) = true →
              ¬ (decide (χ s(x, q j) = c1) = decide (χ s(x, q i) = c1) ∧
              adj5 i j = decide (χ s(x, q i) = c1)) := fun i j hij hm =>
                B i j hij (of_decide_eq_true hm) (hall5 j)
            generalize hf : (fun i => decide (χ s(x, q i) = c1)) = f at *
            have hf' : ∀ i, decide (χ s(x, q i) = c1) = f i := fun i => congrFun hf i
            generalize hg : (fun i => decide (M x (q i))) = g at *
            have hg' : ∀ i, decide (M x (q i)) = g i := fun i => congrFun hg i
            simp only [hf', hg'] at B' ⊢
            have z01 := B' 0 1 (by decide)
            have z02 := B' 0 2 (by decide)
            have z03 := B' 0 3 (by decide)
            have z04 := B' 0 4 (by decide)
            have z10 := B' 1 0 (by decide)
            have z12 := B' 1 2 (by decide)
            have z13 := B' 1 3 (by decide)
            have z14 := B' 1 4 (by decide)
            have z20 := B' 2 0 (by decide)
            have z21 := B' 2 1 (by decide)
            have z23 := B' 2 3 (by decide)
            have z24 := B' 2 4 (by decide)
            have z30 := B' 3 0 (by decide)
            have z31 := B' 3 1 (by decide)
            have z32 := B' 3 2 (by decide)
            have z34 := B' 3 4 (by decide)
            have z40 := B' 4 0 (by decide)
            have z41 := B' 4 1 (by decide)
            have z42 := B' 4 2 (by decide)
            have z43 := B' 4 3 (by decide)
            rw [show adj5 0 1 = true by decide] at z01
            rw [show adj5 0 2 = false by decide] at z02
            rw [show adj5 0 3 = false by decide] at z03
            rw [show adj5 0 4 = true by decide] at z04
            rw [show adj5 1 0 = true by decide] at z10
            rw [show adj5 1 2 = true by decide] at z12
            rw [show adj5 1 3 = false by decide] at z13
            rw [show adj5 1 4 = false by decide] at z14
            rw [show adj5 2 0 = false by decide] at z20
            rw [show adj5 2 1 = true by decide] at z21
            rw [show adj5 2 3 = true by decide] at z23
            rw [show adj5 2 4 = false by decide] at z24
            rw [show adj5 3 0 = false by decide] at z30
            rw [show adj5 3 1 = false by decide] at z31
            rw [show adj5 3 2 = true by decide] at z32
            rw [show adj5 3 4 = true by decide] at z34
            rw [show adj5 4 0 = true by decide] at z40
            rw [show adj5 4 1 = false by decide] at z41
            rw [show adj5 4 2 = false by decide] at z42
            rw [show adj5 4 3 = true by decide] at z43
            simp only [Bool.and_eq_true]
            refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
            · clear z10 z12 z13 z14 z20 z21 z23 z24 z30 z31 z32 z34 z40 z41 z42 z43
              revert z01 z02 z03 z04
              cases g 0 <;> cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> simp
            · clear z01 z02 z03 z04 z20 z21 z23 z24 z30 z31 z32 z34 z40 z41 z42 z43
              revert z10 z12 z13 z14
              cases g 1 <;> cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> simp
            · clear z01 z02 z03 z04 z10 z12 z13 z14 z30 z31 z32 z34 z40 z41 z42 z43
              revert z20 z21 z23 z24
              cases g 2 <;> cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> simp
            · clear z01 z02 z03 z04 z10 z12 z13 z14 z20 z21 z23 z24 z40 z41 z42 z43
              revert z30 z31 z32 z34
              cases g 3 <;> cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> simp
            · clear z01 z02 z03 z04 z10 z12 z13 z14 z20 z21 z23 z24 z30 z31 z32 z34
              revert z40 z41 z42 z43
              cases g 4 <;> cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> simp)
        have r' : ((decide (M x (q 0))).toNat : ℝ) + (decide (M x (q 1))).toNat +
          (decide (M x (q 2))).toNat + (decide (M x (q 3))).toNat + (decide (M x (q 4))).toNat ≤ 2 := by
          exact_mod_cast r
        simp only [Fin.sum_univ_five, e]
        linarith
      split_ifs <;> linarith
    · push Not at hall5
      obtain ⟨i, hi⟩ := hall5
      have hW0 := wz x (q i) hi
      by_cases hx : x ∈ Bad
      · rw [if_pos hx]
        rw [hBad, Finset.mem_filter] at hx
        have h2 := hx.2
        push Not at h2
        obtain ⟨j, hj, hM⟩ := h2 i hi
        have hj2 : W χ l M x (q j) ≤ 1 / 2 := by
          unfold W; rw [if_neg hM]; split_ifs <;> norm_num
        calc ∑ k, W χ l M x (q k) ≤ ∑ k : Fin 5, (1 - (if k = i then (1 : ℝ) else 0) -
              (if k = j then (1 / 2 : ℝ) else 0)) := by
              apply Finset.sum_le_sum
              intro k _
              by_cases h1 : k = i
              · have h3 : k ≠ j := by rw [h1]; exact hj.symm
                rw [if_pos h1, if_neg h3, h1, hW0]; norm_num
              · by_cases h3 : k = j
                · rw [if_neg h1, if_pos h3, h3]; linarith
                · rw [if_neg h1, if_neg h3]; have := w1 x (q k); linarith
          _ = 4 - 1 / 2 := by
              simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              norm_num
      · rw [if_neg hx]
        calc ∑ k, W χ l M x (q k) ≤ ∑ k : Fin 5, (1 - (if k = i then (1 : ℝ) else 0)) := by
              apply Finset.sum_le_sum
              intro k _
              by_cases h1 : k = i
              · rw [if_pos h1, h1, hW0]; norm_num
              · rw [if_neg h1]; have := w1 x (q k); linarith
          _ = 4 - 0 := by
              simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              norm_num
  have hBadc : (Bad.card : ℝ) ≤ 10 * δ * n := by
    have h1 := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (Fin n))) => hQ x)
    rw [Finset.sum_comm, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      nsmul_eq_mul] at h1
    have h2 : ∑ i : Fin 5, ((4 / 5 - δ) * n) ≤ ∑ i : Fin 5, ∑ x, W χ l M x (q i) := by
      apply Finset.sum_le_sum
      intro i _
      calc _ ≤ _ := hdeg (q i) (hqS i)
        _ = _ := Finset.sum_congr rfl (fun x _ => ws _ _)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    push_cast at h2
    linarith
  have hdisj : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact ((memX i x).1 h1).2.1 (hH _ _ (((memX j x).1 h2).2.2 i hij))
  have colX : ∀ i x, x ∈ X i → ∀ j, j ≠ i → χ s(x, q j) = tau c1 c2 i j := by
    intro i x hx j hj
    have h1 := ((memX i x).1 hx).2.2
    have h2 := read2 i (fun j => decide (χ s(x, q j) = c1)) (by
      intro j k hj hk hjk
      exact brule x j k hjk (h1 j hj) (hH _ _ (h1 k hk))) j hj
    rcases colq x j (hH _ _ (h1 j hj)) with h | h
    · rw [h] at h2 ⊢
      rw [tau1 i j (by simpa using h2.symm)]
    · have hne : ¬ χ s(x, q j) = c1 := by rw [h]; exact c12.symm
      simp only [hne, decide_false] at h2
      rw [h, tau2 i j h2.symm]
  have lX : ∀ i x, x ∈ X i → l x = c3 := by
    intro i x hx
    have h1 := ((memX i x).1 hx).2.2
    obtain ⟨j, hj, hj'⟩ := adj_ex i true
    obtain ⟨k, hk, hk'⟩ := adj_ex i false
    have h3 := (hH _ _ (h1 j hj)).2.1
    have h4 := (hH _ _ (h1 k hk)).2.1
    rw [colX i x hx j hj, tau1 _ _ hj'] at h3
    rw [colX i x hx k hk, tau2 _ _ hk'] at h4
    rcases hall (l x) with h | h | h
    · exact absurd h.symm h3
    · exact absurd h.symm h4
    · exact h
  -- a common neighbour excludes a colour
  have excl : ∀ i j x y k, x ∈ X i → y ∈ X j → x ≠ y → k ≠ i → k ≠ j →
      tau c1 c2 i k = tau c1 c2 j k → χ s(x, y) ≠ tau c1 c2 i k := by
    intro i j x y k hx hy hxy hki hkj ht hcol
    have h1 := ((memX i x).1 hx).2.2 k hki
    have h2 := ((memX j y).1 hy).2.2 k hkj
    apply hT (q k) x y hxy (hs _ _ h1) (hs _ _ h2)
    rw [sw (q k) y, sw (q k) x, colX i x hx k hki, colX j y hy k hkj]
    exact ⟨ht.symm, hcol⟩
  have inX : ∀ i, ∀ x ∈ X i, ∀ y ∈ X i, x ≠ y → χ s(x, y) = c3 := by
    intro i x hx y hy hxy
    obtain ⟨j, hj, hj'⟩ := adj_ex i true
    obtain ⟨k, hk, hk'⟩ := adj_ex i false
    have h1 := excl i i x y j hx hy hxy hj hj rfl
    have h2 := excl i i x y k hx hy hxy hk hk rfl
    rw [tau1 _ _ hj'] at h1
    rw [tau2 _ _ hk'] at h2
    exact ((hall _).resolve_left h1).resolve_left h2
  have crX : ∀ i j, i ≠ j → ∀ x ∈ X i, ∀ y ∈ X j, χ s(x, y) ≠ tau c1 c2 i j → χ s(x, y) = c3 := by
    intro i j hij x hx y hy hne
    have hxy : x ≠ y := by
      rintro rfl
      exact Finset.disjoint_left.1 (hdisj i j hij) hx hy
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := adj_common i j hij
    have h1 := excl i j x y k hx hy hxy hk1 hk2 (by simp [tau, hk3, hk4])
    cases hb : adj5 i j
    · rw [hb] at hk3
      rw [tau2 _ _ hb] at hne
      rw [tau1 _ _ hk3] at h1
      exact ((hall _).resolve_left h1).resolve_left hne
    · rw [hb] at hk3
      rw [tau1 _ _ hb] at hne
      rw [tau2 _ _ hk3] at h1
      exact ((hall _).resolve_left hne).resolve_left h1
  have zc : ∀ x ∈ B0ᶜ, ∀ Z : Finset (Fin n), (∀ y ∈ Z, W χ l M x y = 0) →
      (Z.card : ℝ) ≤ (1 / 5 + δ) * n := by
    intro x hx Z hZ
    have h1 := hdeg x hx
    have h2 : ∑ y, W χ l M x y ≤ ∑ y : Fin n, (1 - (if y ∈ Z then (1 : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro y _
      split_ifs with h
      · rw [hZ y h]; norm_num
      · have := w1 x y; linarith
    rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
    linarith
  have zX : ∀ i, ∀ x ∈ X i, ∀ y ∈ X i, W χ l M x y = 0 := by
    intro i x hx y hy
    apply wz
    intro h
    exact h.2.1 (by rw [lX i x hx]; exact inX i x hx y hy h.1)
  have upX : ∀ i, ((X i).card : ℝ) ≤ (1 / 5 + δ) * n := by
    intro i
    rcases (X i).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]; simp; positivity
    · exact zc x ((memX i x).1 hx).1 _ (zX i x hx)
  have hsumX : (n : ℝ) ≤ ∑ i, ((X i).card : ℝ) + B0.card + Bad.card := by
    have h1 : (Finset.univ : Finset (Fin n)) ⊆ (Finset.univ.biUnion X ∪ B0) ∪ Bad := by
      intro x _
      by_cases hb : x ∈ B0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb)
      · by_cases hb2 : x ∈ Bad
        · exact Finset.mem_union_right _ hb2
        · rw [hBad, Finset.mem_filter] at hb2
          push Not at hb2
          obtain ⟨i, h3, h4⟩ := hb2 (Finset.mem_univ _)
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2
            ⟨i, Finset.mem_univ _, (memX i x).2 ⟨Finset.mem_compl.2 hb, h3, h4⟩⟩))
    have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right Finset.card_biUnion_le _)) _))
    rw [Finset.card_univ, Fintype.card_fin] at h2
    exact_mod_cast h2
  have loX : ∀ i, (1 / 5 - 152 / 10 * δ) * n ≤ ((X i).card : ℝ) := by
    intro i
    rw [Fin.sum_univ_five] at hsumX
    have h0 := upX 0
    have h1 := upX 1
    have h2 := upX 2
    have h3 := upX 3
    have h4 := upX 4
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have hεn : 20 * δ * n ≤ ε * n := mul_le_mul_of_nonneg_right hδ2 hn0.le
  refine ⟨c1, c2, c3, X, c12, c13, c23, hdisj, ?_, ?_, inX, crX, ?_⟩
  · intro i; have := loX i; linarith
  · intro i; have := upX i; linarith
  · intro i j hij x hx
    have h1 := zc x ((memX i x).1 hx).1
      (X i ∪ (X j).filter (fun y => χ s(x, y) ≠ tau c1 c2 i j)) (by
        intro y hy
        rcases Finset.mem_union.1 hy with hy | hy
        · exact zX i x hx y hy
        · rw [Finset.mem_filter] at hy
          apply wz
          intro h
          exact h.2.1 (by rw [lX i x hx]; exact crX i j hij x hx y hy.1 hy.2))
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hdisj i j hij))] at h1
    push_cast at h1
    have h2 := loX i
    linarith


def cross {n : ℕ} (p : Fin n → Fin 5) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun q => q.1 < q.2 ∧ q.1 ∈ S ∧ q.2 ∈ S ∧ p q.1 ≠ p q.2)

lemma cross_count {n : ℕ} (p : Fin n → Fin 5) (S : Finset (Fin n)) :
    2 * ((cross p S).card : ℝ) = (S.card : ℝ) ^ 2 -
      ∑ i, ((S.filter (fun x => p x = i)).card : ℝ) ^ 2 := by
  classical
  have h1 := sum_half (fun x y : Fin n => if x ∈ S ∧ y ∈ S ∧ p x ≠ p y then (1 : ℝ) else 0)
    (by
      intro x y
      have : (x ∈ S ∧ y ∈ S ∧ p x ≠ p y) ↔ (y ∈ S ∧ x ∈ S ∧ p y ≠ p x) :=
        ⟨fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩, fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩⟩
      simp only [this])
    (by intro x; simp)
  have h2 : ∑ q ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
      (if q.1 ∈ S ∧ q.2 ∈ S ∧ p q.1 ≠ p q.2 then (1 : ℝ) else 0) = (cross p S).card := by
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [h2] at h1
  rw [← h1]
  have h3 : ∀ x : Fin n, ∑ y, (if x ∈ S ∧ y ∈ S ∧ p x ≠ p y then (1 : ℝ) else 0) =
      if x ∈ S then (S.card : ℝ) - ((S.filter (fun y => p y = p x)).card : ℝ) else 0 := by
    intro x
    by_cases hx : x ∈ S
    · rw [if_pos hx, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h4 := Finset.card_filter_add_card_filter_not (s := S) (fun y => p y = p x)
      have h5 : (Finset.univ.filter (fun y => x ∈ S ∧ y ∈ S ∧ p x ≠ p y)) =
          S.filter (fun y => ¬ p y = p x) := by
        ext y; simp [hx, eq_comm]
      rw [h5, ← h4]; push_cast; ring
    · simp [hx]
  simp only [h3]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have h6 : ∑ x ∈ S, ((S.filter (fun y => p y = p x)).card : ℝ) =
      ∑ i, ((S.filter (fun x => p x = i)).card : ℝ) ^ 2 := by
    rw [← Finset.sum_fiberwise S p]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_congr rfl (g := fun _ => ((S.filter (fun y => p y = i)).card : ℝ))]
    · rw [Finset.sum_const, nsmul_eq_mul]; ring
    · intro x hx
      rw [(Finset.mem_filter.1 hx).2]
  rw [h6]; ring

lemma cross_le {n : ℕ} (p : Fin n → Fin 5) (S : Finset (Fin n)) :
    ((cross p S).card : ℝ) ≤ 2 / 5 * (S.card : ℝ) ^ 2 := by
  have h1 := cross_count p S
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 5)))
    (f := fun i => ((S.filter (fun x => p x = i)).card : ℝ))
  have h3 : (S.card : ℝ) = ∑ i, ((S.filter (fun x => p x = i)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := p) (s := S) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  rw [← h3, Finset.card_univ, Fintype.card_fin] at h2
  push_cast at h2
  linarith

lemma pent_base {n : ℕ} {χ : ThreeColoring n} (p : Fin n → Fin 5) (c3 : Fin 3)
    (S : Finset (Fin n)) (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → p x = p y → χ s(x, y) = c3) :
    Cov χ (fun x y => x ∈ S ∧ y ∈ S) (5 + (cross p S).card) := by
  classical
  have h1 := cov_family (χ := χ) (Finset.univ : Finset (Fin 5)) (fun i => S.filter (fun x => p x = i))
    (by
      intro i _
      refine ⟨c3, ?_⟩
      intro x hx y hy hxy
      rw [Finset.mem_filter] at hx hy
      exact h x hx.1 y hy.1 hxy (hx.2.trans hy.2.symm))
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine cov_union h1 (cov_single χ (cross p S)) ?_
  rintro x y hxy ⟨hx, hy⟩
  by_cases hp : p x = p y
  · exact Or.inl ⟨p x, Finset.mem_univ _, by simp [hx], by simp [hy, hp]⟩
  · rcases lt_or_gt_of_ne hxy with h2 | h2
    · exact Or.inr (Or.inl (by simp [cross, h2, hx, hy, hp]))
    · exact Or.inr (Or.inr (Or.inr (by simp [cross, h2, hx, hy, Ne.symm hp])))

lemma adj5_tri : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
    ¬ (adj5 i k = adj5 i j ∧ adj5 j k = adj5 i j) := by decide

lemma cyc_adj : ∀ i j : Fin 5, (SimpleGraph.cycleGraph 5).Adj i j ↔ adj5 i j = true := by decide

lemma balanced_count {n : ℕ} (p : Fin n → Fin 5)
    (hbal : ∀ i j : Fin 5, partSize p i ≤ partSize p j + 1) :
    (cross p Finset.univ).card = 2 * n ^ 2 / 5 := by
  classical
  have h1 := cross_count p Finset.univ
  have h3 : n = ∑ i, partSize p i := by
    have := Finset.card_eq_sum_card_fiberwise (f := p) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 5)) (partSize p)
    Finset.univ_nonempty
  have hd : ∀ i, ∃ d : ℕ, partSize p i = partSize p i0 + d ∧ d ≤ 1 := by
    intro i
    have a := hi0 i (Finset.mem_univ _)
    have b := hbal i i0
    exact ⟨partSize p i - partSize p i0, by omega, by omega⟩
  choose d hd1 hd2 using hd
  have hdd : ∀ i, (d i : ℝ) ^ 2 = d i := by
    intro i
    have := hd2 i
    interval_cases (d i) <;> norm_num
  generalize partSize p i0 = q at *
  have h4 : ∑ i, ((Finset.univ.filter (fun x => p x = i)).card : ℝ) ^ 2 =
      5 * (q : ℝ) ^ 2 + (2 * q + 1) * ∑ i, (d i : ℝ) := by
    have : ∀ i, ((Finset.univ.filter (fun x => p x = i)).card : ℝ) ^ 2 =
        (q : ℝ) ^ 2 + (2 * q + 1) * (d i : ℝ) := by
      intro i
      have h := hd1 i
      unfold partSize at h
      rw [h]; push_cast
      have := hdd i
      linear_combination this
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  have h5 : (n : ℝ) = 5 * q + ∑ i, (d i : ℝ) := by
    have : (n : ℝ) = ∑ i, ((q : ℝ) + d i) := by
      conv_lhs => rw [h3]
      push_cast
      apply Finset.sum_congr rfl
      intro i _; rw [hd1 i]; push_cast; ring
    rw [this, Finset.sum_add_distrib]; simp
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ i, d i := ⟨_, rfl⟩
  have hD' : ∑ i, (d i : ℝ) = D := by rw [hD]; push_cast; rfl
  have hD5 : D ≤ 5 := by
    rw [hD, Fin.sum_univ_five]
    have := hd2 0; have := hd2 1; have := hd2 2; have := hd2 3; have := hd2 4
    omega
  rw [h4, hD', Finset.card_univ, Fintype.card_fin] at h1
  rw [hD'] at h5
  have h6 : 10 * ((cross p Finset.univ).card : ℝ) + 5 * D = 4 * (n : ℝ) ^ 2 + D * D := by
    have : (n : ℝ) ^ 2 = (5 * q + D) ^ 2 := by rw [h5]
    linear_combination 5 * h1 + this
  have h7 : 10 * (cross p Finset.univ).card + 5 * D = 4 * n ^ 2 + D * D := by exact_mod_cast h6
  generalize n ^ 2 = N at *
  interval_cases D <;> omega

lemma forward {n : ℕ} (hn : 10 ≤ n) (χ : ThreeColoring n) (h : HasPentagonForm χ) :
    coverNumber χ = (2 * n ^ 2) / 5 + 5 := by
  classical
  obtain ⟨p, σ, hsurj, hbal, hin, hcr0, hmat, htri⟩ := h
  have sw : ∀ x y : Fin n, χ s(x, y) = χ s(y, x) := by intro x y; rw [Sym2.eq_swap]
  have hcr : ∀ x y : Fin n, p x ≠ p y → χ s(x, y) = σ 0 ∨
      χ s(x, y) = tau (σ 1) (σ 2) (p x) (p y) := by
    intro x y hxy
    rcases hcr0 x y hxy with h | h
    · exact Or.inl h
    · right
      rw [h]
      unfold tau
      by_cases ha : adj5 (p x) (p y) = true
      · rw [if_pos ha, if_pos ((cyc_adj _ _).2 ha)]
      · rw [if_neg ha, if_neg (fun h => ha ((cyc_adj _ _).1 h))]
  have hs12 : σ 1 ≠ σ 2 := fun h => by simpa using σ.injective h
  have notri : ∀ x y z : Fin n, x ≠ z → y ≠ z → p x ≠ p y →
      ¬ (χ s(x, z) = χ s(x, y) ∧ χ s(y, z) = χ s(x, y)) := by
    rintro x y z hxz hyz hxy ⟨h1, h2⟩
    by_cases a : p x = p z
    · have h3 := hin x z hxz a
      rw [h3] at h1
      exact hxz (hmat y x z hxy.symm a (by rw [sw]; exact h1.symm) (h2.trans h1.symm))
    by_cases b : p y = p z
    · have h3 := hin y z hyz b
      rw [h3] at h2
      exact hyz (hmat x y z hxy b h2.symm (h1.trans h2.symm))
    rcases hcr x y hxy with h | h
    · exact htri x y z hxy a b h (h1.trans h) (h2.trans h)
    · rcases hcr x z a with h' | h'
      · have h4 := h1.symm.trans h'
        exact htri x y z hxy a b h4 h' (h2.trans h4)
      · rcases hcr y z b with h'' | h''
        · have h4 := h2.symm.trans h''
          exact htri x y z hxy a b h4 (h1.trans h4) h''
        · apply adj5_tri (p x) (p y) (p z) hxy a b
          rw [h, h'] at h1
          rw [h, h''] at h2
          have inj : ∀ i j k l, tau (σ 1) (σ 2) i j = tau (σ 1) (σ 2) k l → adj5 i j = adj5 k l := by
            intro i j k l h
            unfold tau at h
            cases h5 : adj5 i j <;> cases h6 : adj5 k l <;> simp [h5, h6] at h ⊢ <;>
              first | exact hs12 h.symm | exact hs12 h
          exact ⟨inj _ _ _ _ h1, inj _ _ _ _ h2⟩
  have hcount := balanced_count p hbal
  have hup : coverNumber χ ≤ 5 + (cross p Finset.univ).card := by
    apply cov_cover
    refine cov_mono (pent_base (χ := χ) p (σ 0) Finset.univ (fun x _ y _ => hin x y)) ?_ le_rfl
    intro x y _ _
    exact Or.inl ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have hbig : ∀ i, 1 < partSize p i := by
    intro i
    have h3 : n = ∑ i, partSize p i := by
      have := Finset.card_eq_sum_card_fiberwise (f := p) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact this
    rw [Fin.sum_univ_five] at h3
    have := hbal 0 i; have := hbal 1 i; have := hbal 2 i; have := hbal 3 i; have := hbal 4 i
    by_contra hcon
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;> omega
  have hlow : ∀ C, IsMonochromaticCover χ C → 5 + (cross p Finset.univ).card ≤ C.card := by
    rintro C ⟨hC1, hC2⟩
    have only : ∀ K ∈ C, ∀ x ∈ K, ∀ y ∈ K, p x ≠ p y → ∀ z ∈ K, z = x ∨ z = y := by
      intro K hK x hx y hy hxy z hz
      by_contra hcon
      push Not at hcon
      obtain ⟨_, c, hc⟩ := hC1 K hK
      have hne : x ≠ y := fun h => hxy (by rw [h])
      apply notri x y z hcon.1.symm hcon.2.symm hxy
      rw [hc x hx y hy hne, hc x hx z hz hcon.1.symm, hc y hy z hz hcon.2.symm]
      exact ⟨rfl, rfl⟩
    have e1 : ∀ q : Fin n × Fin n, ∃ K, q ∈ cross p Finset.univ → K ∈ C ∧ q.1 ∈ K ∧ q.2 ∈ K := by
      intro q
      by_cases hq : q ∈ cross p Finset.univ
      · have h1 : q.1 < q.2 := by simp [cross] at hq; exact hq.1
        obtain ⟨K, a, b, c⟩ := hC2 q.1 q.2 h1.ne
        exact ⟨K, fun _ => ⟨a, b, c⟩⟩
      · exact ⟨∅, fun h => absurd h hq⟩
    choose φ hφ using e1
    have e2 : ∀ i : Fin 5, ∃ K x y, K ∈ C ∧ x ∈ K ∧ y ∈ K ∧ x ≠ y ∧ p x = i ∧ p y = i := by
      intro i
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (hbig i)
      obtain ⟨K, a, b, c⟩ := hC2 x y hxy
      exact ⟨K, x, y, a, b, c, hxy, (Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2⟩
    choose ψ u v hψ using e2
    have memc : ∀ q, q ∈ cross p Finset.univ → q.1 < q.2 ∧ p q.1 ≠ p q.2 := by
      intro q hq; simpa [cross] using hq
    have i1 : ((cross p Finset.univ).image φ).card = (cross p Finset.univ).card := by
      apply Finset.card_image_of_injOn
      intro q hq q' hq' heq
      have hq := Finset.mem_coe.1 hq
      have hq' := Finset.mem_coe.1 hq'
      obtain ⟨a1, a2, a3⟩ := hφ q hq
      obtain ⟨b1, b2, b3⟩ := hφ q' hq'
      rw [← heq] at b2 b3
      have l1 := memc q hq
      have l2 := (memc q' hq').1
      have c1 := only _ a1 _ a2 _ a3 l1.2 _ b2
      have c2 := only _ a1 _ a2 _ a3 l1.2 _ b3
      have l1 := l1.1
      rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
      · rw [c1, c2] at l2; exact absurd l2 (lt_irrefl _)
      · exact Prod.ext c1.symm c2.symm
      · rw [c1, c2] at l2; exact absurd l2 (not_lt.2 l1.le)
      · rw [c1, c2] at l2; exact absurd l2 (lt_irrefl _)
    have i2 : ((Finset.univ : Finset (Fin 5)).image ψ).card = 5 := by
      rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro i j heq
      by_contra hij
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hψ i
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hψ j
      rw [← heq] at b2 b3
      rcases only _ a1 _ a2 _ b2 (by rw [a5, b5]; exact hij) _ a3 with h | h
      · exact a4 h.symm
      · rw [h, b5] at a6; exact hij a6.symm
    have i3 : Disjoint ((Finset.univ : Finset (Fin 5)).image ψ) ((cross p Finset.univ).image φ) := by
      rw [Finset.disjoint_left]
      intro K h1 h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨q, hq, heq⟩ := Finset.mem_image.1 h2
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hψ i
      obtain ⟨b1, b2, b3⟩ := hφ q hq
      rw [heq] at b2 b3
      have l := (memc q hq).2
      rcases only _ a1 _ b2 _ b3 l _ a2 with h | h <;>
        rcases only _ a1 _ b2 _ b3 l _ a3 with h' | h'
      · exact a4 (h.trans h'.symm)
      · rw [← h, ← h', a5, a6] at l; exact l rfl
      · rw [← h, ← h', a5, a6] at l; exact l rfl
      · exact a4 (h.trans h'.symm)
    have i4 := Finset.card_union_of_disjoint i3
    rw [i1, i2] at i4
    rw [← i4]
    apply Finset.card_le_card
    apply Finset.union_subset
    · intro K hK
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hK
      exact (hψ i).1
    · intro K hK
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hK
      exact (hφ q hq).1
  have hmem : coverNumber χ ∈ {k : ℕ | ∃ C, IsMonochromaticCover χ C ∧ C.card = k} := by
    apply Nat.sInf_mem
    refine ⟨_, (Finset.univ.filter (fun K : Finset (Fin n) => 2 ≤ K.card ∧ ∃ c : Fin 3,
      ∀ x ∈ K, ∀ y ∈ K, x ≠ y → χ s(x, y) = c)), ⟨?_, ?_⟩, rfl⟩
    · intro K hK; exact (Finset.mem_filter.1 hK).2
    · intro x y hxy
      refine ⟨{x, y}, ?_, by simp, by simp⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [Finset.card_pair hxy], mono_pair χ x y⟩
  obtain ⟨C, hC, hCc⟩ := hmem
  have := hlow C hC
  omega


def VM {n : ℕ} (G : Fin n → Fin n → Prop) (N : Finset (Fin n)) (P : Finset (Fin n × Fin n)) : Prop :=
  (∀ p ∈ P, G p.1 p.2 ∧ p.1 ∈ N ∧ p.2 ∈ N) ∧
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

lemma VM_insert {n : ℕ} {G : Fin n → Fin n → Prop} {N : Finset (Fin n)}
    {P : Finset (Fin n × Fin n)} (h : VM G N P) {a b : Fin n} (hG : G a b) (ha : a ∈ N) (hb : b ∈ N)
    (h1 : ∀ q ∈ P, a ≠ q.1 ∧ a ≠ q.2) (h2 : ∀ q ∈ P, b ≠ q.1 ∧ b ≠ q.2) :
    VM G N (insert (a, b) P) ∧ (insert (a, b) P).card = P.card + 1 := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact ⟨hG, ha, hb⟩
    · exact h.1 p hp
  · intro p hp q hq hpq
    rcases Finset.mem_insert.1 hp with hp' | hp' <;> rcases Finset.mem_insert.1 hq with hq' | hq'
    · exact absurd (hp'.trans hq'.symm) hpq
    · rw [hp']; exact ⟨(h1 q hq').1, (h1 q hq').2, (h2 q hq').1, (h2 q hq').2⟩
    · rw [hq']; exact ⟨(h1 p hp').1.symm, (h2 p hp').1.symm, (h1 p hp').2.symm, (h2 p hp').2.symm⟩
    · exact h.2 p hp' q hq' hpq
  · exact Finset.card_insert_of_notMem (fun h' => (h1 _ h').1 rfl)

lemma max_match {n : ℕ} (G : Fin n → Fin n → Prop) (hs : ∀ x y, G x y → G y x)
    (hi : ∀ x, ¬ G x x) (N : Finset (Fin n)) :
    ∃ (P : Finset (Fin n × Fin n)) (U : Finset (Fin n)), U ⊆ N ∧ U.card + 2 * P.card = N.card ∧
      VM G N P ∧ (∀ p ∈ P, p.1 ∉ U ∧ p.2 ∉ U) ∧ (∀ x ∈ N, x ∈ U ∨ ∃ p ∈ P, x = p.1 ∨ x = p.2) ∧
      (∀ u ∈ U, ∀ v ∈ U, ¬ G u v) ∧
      (∀ p ∈ P, ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ (G p.1 u ∧ G p.2 v)) := by
  classical
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (Fin n × Fin n))).filter (VM G N)) Finset.card
    ⟨∅, by simp [VM]⟩
  have hP : VM G N P := (Finset.mem_filter.1 hP).2
  have hmax : ∀ Q, VM G N Q → Q.card ≤ P.card := fun Q hQ =>
    hmax Q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ⟩)
  obtain ⟨U, hU⟩ : ∃ U, U = N \ (P.image Prod.fst ∪ P.image Prod.snd) := ⟨_, rfl⟩
  have memU : ∀ x, x ∈ U ↔ x ∈ N ∧ ∀ q ∈ P, x ≠ q.1 ∧ x ≠ q.2 := by
    intro x
    rw [hU, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun q hq => ⟨fun h => h2 (Or.inl ⟨q, hq, h.symm⟩), fun h => h2 (Or.inr ⟨q, hq, h.symm⟩)⟩⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro (⟨q, hq, h⟩ | ⟨q, hq, h⟩)
      · exact (h2 q hq).1 h.symm
      · exact (h2 q hq).2 h.symm
  have hPU : ∀ p ∈ P, p.1 ∉ U ∧ p.2 ∉ U := fun p hp =>
    ⟨fun h => (((memU _).1 h).2 p hp).1 rfl, fun h => (((memU _).1 h).2 p hp).2 rfl⟩
  refine ⟨P, U, ?_, ?_, hP, hPU, ?_, ?_, ?_⟩
  · intro x hx; exact ((memU x).1 hx).1
  · have hsub : P.image Prod.fst ∪ P.image Prod.snd ⊆ N := by
      apply Finset.union_subset
      · intro x hx
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
        exact (hP.1 q hq).2.1
      · intro x hx
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
        exact (hP.1 q hq).2.2
    have c1 : (P.image Prod.fst).card = P.card := Finset.card_image_of_injOn (by
      intro p hp q hq h
      by_contra hpq
      exact (hP.2 p hp q hq hpq).1 h)
    have c2 : (P.image Prod.snd).card = P.card := Finset.card_image_of_injOn (by
      intro p hp q hq h
      by_contra hpq
      exact (hP.2 p hp q hq hpq).2.2.2 h)
    have c3 : Disjoint (P.image Prod.fst) (P.image Prod.snd) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      obtain ⟨p, hp, h3⟩ := Finset.mem_image.1 h1
      obtain ⟨q, hq, h4⟩ := Finset.mem_image.1 h2
      by_cases hpq : p = q
      · subst hpq
        have := (hP.1 p hp).1
        rw [h3, h4] at this
        exact hi _ this
      · exact (hP.2 p hp q hq hpq).2.1 (h3.trans h4.symm)
    have c4 := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_union_of_disjoint c3, c1, c2, ← hU] at c4
    omega
  · intro x hx
    by_cases h : x ∈ U
    · exact Or.inl h
    · right
      by_contra hcon
      push Not at hcon
      exact h ((memU x).2 ⟨hx, hcon⟩)
  · intro u hu v hv hG
    have hu := (memU u).1 hu
    have hv := (memU v).1 hv
    obtain ⟨h1, h2⟩ := VM_insert hP hG hu.1 hv.1 hu.2 hv.2
    have := hmax _ h1
    omega
  · rintro p hp u hu v hv huv ⟨h1, h2⟩
    have hu' := (memU u).1 hu
    have hv' := (memU v).1 hv
    have e0 : VM G N (P.erase p) := ⟨fun q hq => hP.1 q (Finset.mem_of_mem_erase hq),
      fun q hq r hr => hP.2 q (Finset.mem_of_mem_erase hq) r (Finset.mem_of_mem_erase hr)⟩
    have e1 : ∀ q ∈ P.erase p, p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := fun q hq =>
      hP.2 p hp q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq).symm
    obtain ⟨f1, f2⟩ := VM_insert e0 h1 (hP.1 p hp).2.1 hu'.1
      (fun q hq => ⟨(e1 q hq).1, (e1 q hq).2.1⟩) (fun q hq => hu'.2 q (Finset.mem_of_mem_erase hq))
    obtain ⟨g1, g2⟩ := VM_insert f1 h2 (hP.1 p hp).2.2 hv'.1
      (by
        intro q hq
        rcases Finset.mem_insert.1 hq with rfl | hq
        · refine ⟨fun h => ?_, fun h => (hPU p hp).2 ?_⟩
          · have := (hP.1 p hp).1
            rw [h] at this; exact hi _ this
          · rw [h]; exact hu
        · exact ⟨(e1 q hq).2.2.1, (e1 q hq).2.2.2⟩)
      (by
        intro q hq
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact ⟨(hv'.2 p hp).1, huv.symm⟩
        · exact hv'.2 q (Finset.mem_of_mem_erase hq))
    have := hmax _ g1
    have := Finset.card_erase_add_one hp
    omega

lemma pick {n : ℕ} {G : Fin n → Fin n → Prop} {N : Finset (Fin n)}
    {P : Finset (Fin n × Fin n)} (h : VM G N P) (Q U : Finset (Fin n)) (hUQ : U ⊆ Q)
    (hU : ∀ p ∈ P, p.1 ∉ U ∧ p.2 ∉ U) (hQ : ∀ p ∈ P, p.1 ∈ Q ∨ p.2 ∈ Q) :
    P.card + U.card ≤ Q.card := by
  classical
  let f : Fin n × Fin n → Fin n := fun p => if p.1 ∈ Q then p.1 else p.2
  have f1 : ∀ p, f p = p.1 ∨ f p = p.2 := by
    intro p; dsimp only [f]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have f2 : ∀ p ∈ P, f p ∈ Q := by
    intro p hp; dsimp only [f]; split_ifs with h
    · exact h
    · exact (hQ p hp).resolve_left h
  have c1 : (P.image f).card = P.card := Finset.card_image_of_injOn (by
    intro p hp q hq he
    by_contra hpq
    obtain ⟨a, b, c, d⟩ := h.2 p hp q hq hpq
    rcases f1 p with h1 | h1 <;> rcases f1 q with h2 | h2 <;> rw [h1, h2] at he
    · exact a he
    · exact b he
    · exact c he
    · exact d he)
  have c2 : Disjoint (P.image f) U := by
    rw [Finset.disjoint_left]
    intro x hx hxU
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    rcases f1 p with h1 | h1 <;> rw [h1] at hxU
    · exact (hU p hp).1 hxU
    · exact (hU p hp).2 hxU
  rw [← c1, ← Finset.card_union_of_disjoint c2]
  apply Finset.card_le_card
  apply Finset.union_subset _ hUQ
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
  exact f2 p hp

lemma adj5_aug : ∀ (β : Bool) (i j a b : Fin 5), i ≠ j → adj5 i j = !β → a ≠ b → a ≠ i → a ≠ j →
    b ≠ i → b ≠ j → adj5 a b = β → (adj5 a i = β ∧ adj5 b j = β) ∨ (adj5 a j = β ∧ adj5 b i = β) := by
  decide

lemma adj5_tri' : ∀ (β : Bool) (i j k : Fin 5), i ≠ j → i ≠ k → j ≠ k →
    adj5 i j = !β → adj5 i k = !β → adj5 j k = !β → False := by decide

lemma colour_cost {n : ℕ} {χ : ThreeColoring n} {c1 c2 c3 : Fin 3} {X : Fin 5 → Finset (Fin n)} {ε : ℝ}
    (hε : 0 ≤ ε) (hC : Core χ c1 c2 c3 X ε) (x : Fin n) (c : Fin 3) (β : Bool) (hc3 : c ≠ c3)
    (ht : ∀ i j, tau c1 c2 i j = c ↔ adj5 i j = β) :
    ∃ m : ℕ, Cov χ (fun a b => a = x ∧ (∃ i, b ∈ X i) ∧ χ s(x, b) = c) m ∧
      ((∃ i j, i ≠ j ∧ adj5 i j = !β ∧ (m : ℝ) ≤
        ((X i).filter (fun y => y ≠ x ∧ χ s(x, y) = c)).card +
        ((X j).filter (fun y => y ≠ x ∧ χ s(x, y) = c)).card + 5 * (ε * n)) ∨
      ∃ k, 2 * (m : ℝ) ≤ ∑ i, (((X i).filter (fun y => y ≠ x ∧ χ s(x, y) = c)).card : ℝ) +
        ((X k).filter (fun y => y ≠ x ∧ χ s(x, y) = c)).card + 5 * (ε * n)) := by
  classical
  obtain ⟨c12, c13, c23, hdisj, hlo, hup, hin, hcr, hex⟩ := hC
  have hεn : 0 ≤ ε * n := by positivity
  obtain ⟨N, hN⟩ : ∃ N, N = (Finset.univ.biUnion X).filter (fun y => y ≠ x ∧ χ s(x, y) = c) := ⟨_, rfl⟩
  have memN : ∀ y, y ∈ N ↔ (∃ i, y ∈ X i) ∧ y ≠ x ∧ χ s(x, y) = c := by intro y; rw [hN]; simp
  obtain ⟨P, U, hUN, hcard, hVM, hPU, hcovN, hind, haug⟩ := max_match
    (fun y z => y ≠ z ∧ χ s(y, z) = c)
    (fun y z h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩) (fun y h => h.1 rfl) N
  refine ⟨P.card + U.card, ?_, ?_⟩
  · have g1 := cov_family (χ := χ) P (fun p => {x, p.1, p.2}) (by
      intro p hp
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hVM.1 p hp
      have b1 := ((memN _).1 a3).2.2
      have b2 := ((memN _).1 a4).2.2
      exact mono_triple χ _ _ _ (b2.trans b1.symm) (a2.trans b1.symm))
    have g2 := cov_family (χ := χ) U (fun u => {x, u}) (fun u _ => mono_pair χ _ _)
    refine cov_union g1 g2 ?_
    rintro a b hab ⟨rfl, hb, hb2⟩
    rcases hcovN b ((memN b).2 ⟨hb, hab.symm, hb2⟩) with h | ⟨p, hp, h⟩
    · exact Or.inr (Or.inl ⟨b, h, by simp, by simp⟩)
    · exact Or.inl ⟨p, hp, by simp, by rcases h with h | h <;> simp [h]⟩
  -- finding neighbours
  have find : ∀ i j, i ≠ j → adj5 i j = β → ∀ y ∈ X i,
      ε * n < ((U.filter (fun z => z ∈ X j)).card : ℝ) → ∃ u ∈ U, u ∈ X j ∧ y ≠ u ∧ χ s(y, u) = c := by
    intro i j hij hadj y hy hh
    by_contra hcon
    push Not at hcon
    have h1 := hex i j hij y hy
    have h2 : U.filter (fun z => z ∈ X j) ⊆ (X j).filter (fun z => χ s(y, z) ≠ tau c1 c2 i j) := by
      intro z hz
      rw [Finset.mem_filter] at hz ⊢
      refine ⟨hz.2, ?_⟩
      rw [(ht i j).2 hadj]
      refine hcon z hz.1 hz.2 ?_
      rintro rfl
      exact Finset.disjoint_left.1 (hdisj i j hij) hy hz.2
    have h3 : ((U.filter (fun z => z ∈ X j)).card : ℝ) ≤
        ((X j).filter (fun z => χ s(y, z) ≠ tau c1 c2 i j)).card := by
      exact_mod_cast Finset.card_le_card h2
    linarith
  have hindep : ∀ i j, i ≠ j → ε * n < ((U.filter (fun z => z ∈ X i)).card : ℝ) →
      ε * n < ((U.filter (fun z => z ∈ X j)).card : ℝ) → adj5 i j = !β := by
    intro i j hij hi hj
    by_contra hcon
    have hadj : adj5 i j = β := by cases h : adj5 i j <;> cases β <;> simp_all
    have : (U.filter (fun z => z ∈ X i)).Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < ((U.filter (fun z => z ∈ X i)).card : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨y, hy⟩ := this
    rw [Finset.mem_filter] at hy
    obtain ⟨u, hu, _, h3, h4⟩ := find i j hij hadj y hy.2 hj
    exact hind y hy.1 u hu ⟨h3, h4⟩
  have hNi : ∀ i, N.filter (fun z => z ∈ X i) = (X i).filter (fun y => y ≠ x ∧ χ s(x, y) = c) := by
    intro i; ext y
    simp only [Finset.mem_filter, memN]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨i, h.1⟩, h.2⟩, h.1⟩⟩
  have hUi : ∀ i, ((U.filter (fun z => z ∈ X i)).card : ℝ) ≤
      ((X i).filter (fun y => y ≠ x ∧ χ s(x, y) = c)).card := by
    intro i
    rw [← hNi i]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hUN)
  by_cases h2 : ∃ i j, i ≠ j ∧ ε * n < ((U.filter (fun z => z ∈ X i)).card : ℝ) ∧
      ε * n < ((U.filter (fun z => z ∈ X j)).card : ℝ)
  · left
    obtain ⟨i, j, hij, hi, hj⟩ := h2
    have hadj := hindep i j hij hi hj
    refine ⟨i, j, hij, hadj, ?_⟩
    have hp := pick hVM (N.filter (fun z => z ∈ X i ∨ z ∈ X j)) (U.filter (fun z => z ∈ X i ∨ z ∈ X j))
      (Finset.filter_subset_filter _ hUN)
      (fun p hp => ⟨fun h => (hPU p hp).1 (Finset.mem_filter.1 h).1,
        fun h => (hPU p hp).2 (Finset.mem_filter.1 h).1⟩) (by
        intro p hp
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hVM.1 p hp
        by_contra hcon
        simp only [Finset.mem_filter, a3, a4, true_and] at hcon
        push Not at hcon
        obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hcon
        obtain ⟨a, ha⟩ := ((memN _).1 a3).1
        obtain ⟨b, hb⟩ := ((memN _).1 a4).1
        have ai : a ≠ i := by rintro rfl; exact n1 ha
        have aj : a ≠ j := by rintro rfl; exact n2 ha
        have bi : b ≠ i := by rintro rfl; exact n3 hb
        have bj : b ≠ j := by rintro rfl; exact n4 hb
        have hab : a ≠ b := by
          rintro rfl
          exact hc3 (a2.symm.trans (hin a _ ha _ hb a1))
        have hadj2 : adj5 a b = β := by
          rw [← ht]
          by_contra hne
          exact hc3 (a2.symm.trans (hcr a b hab _ ha _ hb (by rw [a2]; exact fun h => hne h.symm)))
        rcases adj5_aug β i j a b hij hadj hab ai aj bi bj hadj2 with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · obtain ⟨u, hu, hu1, hu2, hu3⟩ := find a i ai q1 _ ha hi
          obtain ⟨v, hv, hv1, hv2, hv3⟩ := find b j bj q2 _ hb hj
          refine haug p hp u hu v hv ?_ ⟨⟨hu2, hu3⟩, ⟨hv2, hv3⟩⟩
          rintro rfl; exact Finset.disjoint_left.1 (hdisj i j hij) hu1 hv1
        · obtain ⟨u, hu, hu1, hu2, hu3⟩ := find a j aj q1 _ ha hj
          obtain ⟨v, hv, hv1, hv2, hv3⟩ := find b i bi q2 _ hb hi
          refine haug p hp u hu v hv ?_ ⟨⟨hu2, hu3⟩, ⟨hv2, hv3⟩⟩
          rintro rfl; exact Finset.disjoint_left.1 (hdisj i j hij) hv1 hu1)
    have k1 : (N.filter (fun z => z ∈ X i ∨ z ∈ X j)).card ≤
        ((X i).filter (fun y => y ≠ x ∧ χ s(x, y) = c)).card +
        ((X j).filter (fun y => y ≠ x ∧ χ s(x, y) = c)).card := by
      rw [← hNi, ← hNi, Finset.filter_or]
      exact Finset.card_union_le _ _
    have k2 := Finset.card_filter_add_card_filter_not (s := U) (fun z => z ∈ X i ∨ z ∈ X j)
    have k3 : ((U.filter (fun z => ¬ (z ∈ X i ∨ z ∈ X j))).card : ℝ) ≤ 5 * (ε * n) := by
      have l1 : U.filter (fun z => ¬ (z ∈ X i ∨ z ∈ X j)) ⊆ (Finset.univ : Finset (Fin 5)).biUnion
          (fun k => U.filter (fun z => ¬ (z ∈ X i ∨ z ∈ X j) ∧ z ∈ X k)) := by
        intro z hz
        rw [Finset.mem_filter] at hz
        obtain ⟨k, hk⟩ := ((memN z).1 (hUN hz.1)).1
        exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_filter.2 ⟨hz.1, hz.2, hk⟩⟩
      have l2 := (Finset.card_le_card l1).trans Finset.card_biUnion_le
      have l3 : ∀ k : Fin 5, ((U.filter (fun z => ¬ (z ∈ X i ∨ z ∈ X j) ∧ z ∈ X k)).card : ℝ) ≤ ε * n := by
        intro k
        by_cases h : ∃ z, z ∈ U.filter (fun z => ¬ (z ∈ X i ∨ z ∈ X j) ∧ z ∈ X k)
        · obtain ⟨z, hz⟩ := h
          rw [Finset.mem_filter] at hz
          have ki : i ≠ k := by rintro rfl; exact hz.2.1 (Or.inl hz.2.2)
          have kj : j ≠ k := by rintro rfl; exact hz.2.1 (Or.inr hz.2.2)
          have : ((U.filter (fun z => z ∈ X k)).card : ℝ) ≤ ε * n := by
            by_contra hcon
            push Not at hcon
            exact adj5_tri' β i j k hij ki kj hadj (hindep i k ki hi hcon) (hindep j k kj hj hcon)
          refine le_trans ?_ this
          exact_mod_cast Finset.card_le_card (fun z hz => by
            rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.2⟩)
        · rw [Finset.eq_empty_of_forall_notMem (fun z hz => h ⟨z, hz⟩)]
          simpa using hεn
      calc ((U.filter (fun z => ¬ (z ∈ X i ∨ z ∈ X j))).card : ℝ) ≤
          ∑ k : Fin 5, ((U.filter (fun z => ¬ (z ∈ X i ∨ z ∈ X j) ∧ z ∈ X k)).card : ℝ) := by
            exact_mod_cast l2
        _ ≤ ∑ k : Fin 5, ε * n := Finset.sum_le_sum (fun k _ => l3 k)
        _ = 5 * (ε * n) := by simp
    have k4 : ((P.card : ℝ) + (U.filter (fun z => z ∈ X i ∨ z ∈ X j)).card) ≤
        ((X i).filter (fun y => y ≠ x ∧ χ s(x, y) = c)).card +
        ((X j).filter (fun y => y ≠ x ∧ χ s(x, y) = c)).card := by exact_mod_cast hp.trans k1
    have k5 : ((U.filter (fun z => z ∈ X i ∨ z ∈ X j)).card : ℝ) +
      (U.filter (fun z => ¬ (z ∈ X i ∨ z ∈ X j))).card = U.card := by exact_mod_cast k2
    push_cast
    linarith
  · right
    push Not at h2
    obtain ⟨k, hk⟩ : ∃ k, ∀ i, i ≠ k → ((U.filter (fun z => z ∈ X i)).card : ℝ) ≤ ε * n := by
      by_cases h : ∃ k, ε * n < ((U.filter (fun z => z ∈ X k)).card : ℝ)
      · obtain ⟨k, hk⟩ := h
        exact ⟨k, fun i hi => h2 k i hi.symm hk⟩
      · push Not at h
        exact ⟨0, fun i _ => h i⟩
    refine ⟨k, ?_⟩
    have l0 : ∀ S : Finset (Fin n), S ⊆ N → S.card ≤ ∑ i, (S.filter (fun z => z ∈ X i)).card := by
      intro S hS
      refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
      intro z hz
      obtain ⟨i, hi⟩ := ((memN z).1 (hS hz)).1
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hz, hi⟩⟩
    have l1 : (N.card : ℝ) ≤ ∑ i, (((X i).filter (fun y => y ≠ x ∧ χ s(x, y) = c)).card : ℝ) := by
      have := l0 N subset_rfl
      simp only [hNi] at this
      exact_mod_cast this
    have l2 : (U.card : ℝ) ≤ ∑ i, ((U.filter (fun z => z ∈ X i)).card : ℝ) := by
      exact_mod_cast l0 U hUN
    have l3 : ∑ i, ((U.filter (fun z => z ∈ X i)).card : ℝ) ≤ ∑ i : Fin 5, (ε * n +
        (if i = k then (((X k).filter (fun y => y ≠ x ∧ χ s(x, y) = c)).card : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : i = k
      · rw [if_pos h, h]; have := hUi k; linarith
      · rw [if_neg h]; have := hk i h; linarith
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at l3
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at l3
    push_cast at l3 ⊢
    have l4 : (U.card : ℝ) + 2 * P.card = N.card := by exact_mod_cast hcard
    linarith

lemma centre1 : ∀ (β : Bool) (i j : Fin 5), i ≠ j → adj5 i j = !β → ∃ o, ∀ k, k ≠ o →
    (adj5 o k = β → k = i ∨ k = j) ∧ (adj5 o k = !β → k ≠ i ∧ k ≠ j) := by decide

lemma centre2' : ∀ (β : Bool) (i j k l : Fin 5), (i ≠ j ∧ adj5 i j = !β ∧ k ≠ l ∧ adj5 k l = β ∧
    k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j) → ∃ o, ∀ m, m ≠ o →
    (adj5 o m = β → m = i ∨ m = j) ∧ (adj5 o m = !β → m = k ∨ m = l) := by decide

lemma centre2 (β : Bool) (i j k l : Fin 5) (h1 : i ≠ j) (h2 : adj5 i j = !β) (h3 : k ≠ l)
    (h4 : adj5 k l = β) (h5 : k ≠ i) (h6 : k ≠ j) (h7 : l ≠ i) (h8 : l ≠ j) : ∃ o, ∀ m, m ≠ o →
    (adj5 o m = β → m = i ∨ m = j) ∧ (adj5 o m = !β → m = k ∨ m = l) :=
  centre2' β i j k l ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

lemma lpcase (β : Bool) (r b : Fin 5 → ℝ) (κ e g A B : ℝ) (i j : Fin 5) (hij : i ≠ j)
    (hadj : adj5 i j = !β) (hr : ∀ i, 0 ≤ r i) (hb : ∀ i, 0 ≤ b i) (hrb : ∀ i, r i + b i ≤ κ)
    (he : 0 ≤ e) (hg : 0 ≤ g) (hA : A ≤ r i + r j + e)
    (hB : (∃ k l, k ≠ l ∧ adj5 k l = β ∧ B ≤ b k + b l + e) ∨ ∃ k, 2 * B ≤ ∑ i, b i + b k + e)
    (htot : 4 * κ - g ≤ A + B) (hsm : 2 * (g + 2 * e) < κ) :
    ∃ o, ∀ k, k ≠ o → (adj5 o k = β → κ - (2 * g + 3 * e) ≤ r k) ∧
      (adj5 o k = !β → κ - (2 * g + 3 * e) ≤ b k) := by
  have rk : ∀ i, r i ≤ κ := fun i => by have := hrb i; have := hb i; linarith
  have bk : ∀ i, b i ≤ κ := fun i => by have := hrb i; have := hr i; linarith
  have ri := rk i
  have rj := rk j
  rcases hB with ⟨k, l, hkl, hadj2, hB⟩ | ⟨k, hB⟩
  · have b1 := bk k
    have b2 := bk l
    have q1 : k ≠ i := by rintro rfl; have := hrb k; linarith
    have q2 : k ≠ j := by rintro rfl; have := hrb k; linarith
    have q3 : l ≠ i := by rintro rfl; have := hrb l; linarith
    have q4 : l ≠ j := by rintro rfl; have := hrb l; linarith
    obtain ⟨o, ho⟩ := centre2 β i j k l hij hadj hkl hadj2 q1 q2 q3 q4
    refine ⟨o, fun m hm => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rcases (ho m hm).1 h with rfl | rfl <;> linarith
    · rcases (ho m hm).2 h with rfl | rfl <;> linarith
  · obtain ⟨o, ho⟩ := centre1 β i j hij hadj
    have b1 := bk k
    have s1 : ∑ m, b m ≤ ∑ m : Fin 5, (κ - (if m = i then r i else 0) - (if m = j then r j else 0)) := by
      apply Finset.sum_le_sum
      intro m _
      by_cases h1 : m = i
      · rw [if_pos h1, if_neg (by rw [h1]; exact hij), h1]; have := hrb i; linarith
      · by_cases h2 : m = j
        · rw [if_neg h1, if_pos h2, h2]; have := hrb j; linarith
        · rw [if_neg h1, if_neg h2]; have := bk m; linarith
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s1
    push_cast at s1
    refine ⟨o, fun m hm => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rcases (ho m hm).1 h with rfl | rfl <;> linarith
    · obtain ⟨n1, n2⟩ := (ho m hm).2 h
      have s2 : ∑ m', b m' ≤ ∑ m' : Fin 5, (κ - (if m' = i then r i else 0) -
          (if m' = j then r j else 0) - (if m' = m then κ - b m else 0)) := by
        apply Finset.sum_le_sum
        intro m' _
        by_cases h1 : m' = i
        · rw [if_pos h1, if_neg (by rw [h1]; exact hij), if_neg (by rw [h1]; exact n1.symm), h1]
          have := hrb i; linarith
        · by_cases h2 : m' = j
          · rw [if_neg h1, if_pos h2, if_neg (by rw [h2]; exact n2.symm), h2]
            have := hrb j; linarith
          · by_cases h3 : m' = m
            · rw [if_neg h1, if_neg h2, if_pos h3, h3]; linarith
            · rw [if_neg h1, if_neg h2, if_neg h3]; have := bk m'; linarith
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s2
      push_cast at s2
      linarith

def Typ {n : ℕ} (χ : ThreeColoring n) (c1 c2 : Fin 3) (X : Fin 5 → Finset (Fin n))
    (i : Fin 5) (x : Fin n) : Prop :=
  ∀ j, j ≠ i → (((X j).filter (fun y => y ≠ x ∧ χ s(x, y) = tau c1 c2 i j)).card : ℝ) ≥
    (X j).card - 1 / 100 * (n : ℝ)

lemma star {n : ℕ} {χ : ThreeColoring n} {c1 c2 c3 : Fin 3} {X : Fin 5 → Finset (Fin n)}
    (hC : Core χ c1 c2 c3 X (1 / 100000)) (hn : 100000 ≤ n) (x : Fin n) :
    (∃ i, Typ χ c1 c2 X i x) ∨ ∃ m : ℕ, Cov χ (fun a b => a = x ∧ (∃ i, b ∈ X i)) m ∧
      (m : ℝ) ≤ (4 / 5 - 1 / 1000) * n := by
  classical
  have hC' := hC
  obtain ⟨c12, c13, c23, hdisj, hlo, hup, hin, hcr, hex⟩ := hC'
  have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have t1 : ∀ i j, tau c1 c2 i j = c1 ↔ adj5 i j = true := by
    intro i j; unfold tau
    cases adj5 i j <;> simp [c12.symm]
  have t2 : ∀ i j, tau c1 c2 i j = c2 ↔ adj5 i j = false := by
    intro i j; unfold tau
    cases adj5 i j <;> simp [c12]
  obtain ⟨m1, hm1, d1⟩ := colour_cost (by norm_num) hC x c1 true c13 t1
  obtain ⟨m2, hm2, d2⟩ := colour_cost (by norm_num) hC x c2 false c23 t2
  have h3 := cov_family (χ := χ) (Finset.univ : Finset (Fin 5))
    (fun i => insert x ((X i).filter (fun y => χ s(x, y) = c3))) (by
      intro i _
      refine ⟨c3, ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact (Finset.mem_filter.1 hb').2
      · rw [hb', Sym2.eq_swap]; exact (Finset.mem_filter.1 ha').2
      · exact hin i a (Finset.mem_filter.1 ha').1 b (Finset.mem_filter.1 hb').1 hab)
  rw [Finset.card_univ, Fintype.card_fin] at h3
  by_cases hbig : ((m1 + m2 + 5 : ℕ) : ℝ) ≤ (4 / 5 - 1 / 1000) * n
  · right
    refine ⟨m1 + m2 + 5, cov_union (cov_union (E := fun a b => a = x ∧ (∃ i, b ∈ X i) ∧ χ s(x, b) ≠ c3)
      hm1 hm2 ?_) h3 ?_, hbig⟩
    · rintro a b hab ⟨h1, h2, h3⟩
      by_cases h4 : χ s(x, b) = c1
      · exact Or.inl ⟨h1, h2, h4⟩
      · refine Or.inr (Or.inl ⟨h1, h2, ?_⟩)
        have := col2 c1 c2 c3 _ c12 c13 c23 h4 h3
        exact this
    · rintro a b hab ⟨h1, h2⟩
      by_cases h4 : χ s(x, b) = c3
      · obtain ⟨i, hi⟩ := h2
        exact Or.inr (Or.inl ⟨i, Finset.mem_univ _, by simp [h1], by simp [hi, h4]⟩)
      · exact Or.inl ⟨h1, h2, h4⟩
  · left
    push Not at hbig
    push_cast at hbig
    obtain ⟨r, hr⟩ : ∃ r : Fin 5 → ℝ, r = fun i =>
      (((X i).filter (fun y => y ≠ x ∧ χ s(x, y) = c1)).card : ℝ) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin 5 → ℝ, b = fun i =>
      (((X i).filter (fun y => y ≠ x ∧ χ s(x, y) = c2)).card : ℝ) := ⟨_, rfl⟩
    have hr' : ∀ i, (((X i).filter (fun y => y ≠ x ∧ χ s(x, y) = c1)).card : ℝ) = r i := by
      intro i; rw [hr]
    have hb' : ∀ i, (((X i).filter (fun y => y ≠ x ∧ χ s(x, y) = c2)).card : ℝ) = b i := by
      intro i; rw [hb]
    simp only [hr'] at d1
    simp only [hb'] at d2
    have r0 : ∀ i, 0 ≤ r i := fun i => by rw [← hr']; positivity
    have b0 : ∀ i, 0 ≤ b i := fun i => by rw [← hb']; positivity
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (1 / 5 + 1 / 100000) * n := ⟨_, rfl⟩
    have rb : ∀ i, r i + b i ≤ κ := by
      intro i
      rw [← hr', ← hb', hκ]
      refine le_trans ?_ (hup i)
      have hd : Disjoint ((X i).filter (fun y => y ≠ x ∧ χ s(x, y) = c1))
          ((X i).filter (fun y => y ≠ x ∧ χ s(x, y) = c2)) := by
        rw [Finset.disjoint_left]
        intro y h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact c12 (h1.2.2.symm.trans h2.2.2)
      have := Finset.card_le_card (Finset.union_subset
        (Finset.filter_subset (fun y => y ≠ x ∧ χ s(x, y) = c1) (X i))
        (Finset.filter_subset (fun y => y ≠ x ∧ χ s(x, y) = c2) (X i)))
      rw [Finset.card_union_of_disjoint hd] at this
      exact_mod_cast this
    have hXκ : ∀ i, ((X i).card : ℝ) ≤ κ := fun i => hκ ▸ hup i
    have fin1 : ∀ o : Fin 5, (∀ k, k ≠ o →
        (adj5 o k = true → κ - 1 / 100 * n ≤ r k) ∧ (adj5 o k = false → κ - 1 / 100 * n ≤ b k)) →
        ∃ i, Typ χ c1 c2 X i x := by
      intro o ho
      refine ⟨o, fun j hj => ?_⟩
      have h1 := hXκ j
      cases h : adj5 o j
      · rw [(t2 o j).2 h, hb']; have := (ho j hj).2 h; linarith
      · rw [(t1 o j).2 h, hr']; have := (ho j hj).1 h; linarith
    have hrs : ∑ i, r i + ∑ i, b i ≤ 5 * κ := by
      rw [← Finset.sum_add_distrib]
      calc _ ≤ ∑ i : Fin 5, κ := Finset.sum_le_sum (fun i _ => rb i)
        _ = 5 * κ := by simp
    rcases d1 with ⟨i, j, hij, hadj, hA⟩ | hA
    · obtain ⟨o, ho⟩ := lpcase true r b κ (5 * (1 / 100000 * n)) (12 / 10000 * n) m1 m2 i j hij hadj r0 b0 rb
        (by positivity) (by positivity) hA (by simpa using d2)
        (by rw [hκ]; linarith) (by rw [hκ]; linarith)
      apply fin1 o
      intro k hk
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := (ho k hk).1 h; linarith
      · have := (ho k hk).2 (by simpa using h); linarith
    · rcases d2 with ⟨i, j, hij, hadj, hB⟩ | hB
      · obtain ⟨o, ho⟩ := lpcase false b r κ (5 * (1 / 100000 * n)) (12 / 10000 * n) m2 m1 i j hij hadj b0 r0
          (fun i => by have := rb i; linarith)
          (by positivity) (by positivity) hB (Or.inr hA)
          (by rw [hκ]; linarith) (by rw [hκ]; linarith)
        apply fin1 o
        intro k hk
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := (ho k hk).2 (by simpa using h); linarith
        · have := (ho k hk).1 h; linarith
      · exfalso
        obtain ⟨k, hA⟩ := hA
        obtain ⟨k', hB⟩ := hB
        have h1 := rb k
        have h2 := rb k'
        have h3 := r0 k'
        have h4 := b0 k
        linarith


lemma two_good {n : ℕ} {χ : ThreeColoring n} {c1 c2 : Fin 3} {X : Fin 5 → Finset (Fin n)}
    {i i' : Fin 5} {x y : Fin n} (h1 : Typ χ c1 c2 X i x) (h2 : Typ χ c1 c2 X i' y) (j : Fin 5)
    (hj : j ≠ i) (hj' : j ≠ i') : ((X j).card : ℝ) - 1 / 50 * n ≤
      (((X j).filter (fun z => (z ≠ x ∧ χ s(x, z) = tau c1 c2 i j) ∧
        (z ≠ y ∧ χ s(y, z) = tau c1 c2 i' j))).card : ℝ) := by
  classical
  have a1 := h1 j hj
  have a2 := h2 j hj'
  have a3 := Finset.card_union_add_card_inter
    ((X j).filter (fun z => z ≠ x ∧ χ s(x, z) = tau c1 c2 i j))
    ((X j).filter (fun z => z ≠ y ∧ χ s(y, z) = tau c1 c2 i' j))
  rw [← Finset.filter_and] at a3
  have a4 := Finset.card_le_card (Finset.union_subset
    (Finset.filter_subset (fun z => z ≠ x ∧ χ s(x, z) = tau c1 c2 i j) (X j))
    (Finset.filter_subset (fun z => z ≠ y ∧ χ s(y, z) = tau c1 c2 i' j) (X j)))
  have a5 : (((X j).filter (fun z => z ≠ x ∧ χ s(x, z) = tau c1 c2 i j)).card : ℝ) +
    ((X j).filter (fun z => z ≠ y ∧ χ s(y, z) = tau c1 c2 i' j)).card ≤ (X j).card +
    ((X j).filter (fun z => (z ≠ x ∧ χ s(x, z) = tau c1 c2 i j) ∧
        (z ≠ y ∧ χ s(y, z) = tau c1 c2 i' j))).card := by
    have : ((X j).filter (fun z => z ≠ x ∧ χ s(x, z) = tau c1 c2 i j)).card +
      ((X j).filter (fun z => z ≠ y ∧ χ s(y, z) = tau c1 c2 i' j)).card ≤ (X j).card +
      ((X j).filter (fun z => (z ≠ x ∧ χ s(x, z) = tau c1 c2 i j) ∧
        (z ≠ y ∧ χ s(y, z) = tau c1 c2 i' j))).card := by omega
    exact_mod_cast this
  linarith

lemma adj_two : ∀ (i : Fin 5) (b : Bool), ∃ j k, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ adj5 i j = b ∧ adj5 i k = b := by
  decide

lemma adj_sep : ∀ i i' : Fin 5, i ≠ i' → ∃ j, j ≠ i ∧ j ≠ i' ∧ adj5 i j ≠ adj5 i' j := by decide

lemma pair_cost {n : ℕ} {χ : ThreeColoring n} {c1 c2 c3 : Fin 3} {X : Fin 5 → Finset (Fin n)}
    (hn : 100000 ≤ n) (c12 : c1 ≠ c2) (c13 : c1 ≠ c3) (c23 : c2 ≠ c3)
    (hup : ∀ i, ((X i).card : ℝ) ≤ (1 / 5 + 1 / 100000) * n)
    (p : Fin n → Fin 5) (hpX : ∀ k, ∀ z ∈ X k, p z = k) (U : Finset (Fin n)) (u v : Fin n) (i : Fin 5)
    (tu : Typ χ c1 c2 X i u) (tv : Typ χ c1 c2 X i v) (huv : χ s(u, v) ≠ c3)
    (hgr : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → p a = p b → χ s(a, b) = c3)
    (haug : ∀ d ∈ U, ∀ d' ∈ U, d ≠ d' → ¬ ((p d = i ∧ χ s(u, d) ≠ c3) ∧ (p d' = i ∧ χ s(v, d') ≠ c3)))
    (hXU : ∀ k, (1 / 5 - 1 / 1000) * (n : ℝ) ≤ (((X k) ∩ U).card : ℝ)) :
    ∃ m : ℕ, Cov χ (fun a b => (a = u ∨ a = v) ∧ b ∈ U) m ∧ (m : ℝ) ≤ 145 / 100 * n := by
  classical
  have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨D, hD⟩ : ∃ D, D = U.filter (fun z => p z = i) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = U.filter (fun z => ¬ p z = i) := ⟨_, rfl⟩
  have hDE : D.card + E.card = U.card := by
    rw [hD, hE]; exact Finset.card_filter_add_card_filter_not _
  have memD : ∀ z, z ∈ D ↔ z ∈ U ∧ p z = i := by intro z; simp [hD]
  have memE : ∀ z, z ∈ E ↔ z ∈ U ∧ ¬ p z = i := by intro z; simp [hE]
  -- green cliques
  have g1 : ∀ w, Cov χ (fun a b => a = w ∧ b ∈ D ∧ χ s(w, b) = c3) 1 := by
    intro w
    refine ⟨{insert w (D.filter (fun d => χ s(w, d) = c3))}, ?_, ?_, by simp⟩
    · intro K hK
      rw [Finset.mem_singleton] at hK
      subst hK
      refine ⟨c3, ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact (Finset.mem_filter.1 hb').2
      · rw [hb', Sym2.eq_swap]; exact (Finset.mem_filter.1 ha').2
      · have q1 := (memD a).1 (Finset.mem_filter.1 ha').1
        have q2 := (memD b).1 (Finset.mem_filter.1 hb').1
        exact hgr a q1.1 b q2.1 hab (q1.2.trans q2.2.symm)
    · rintro a b hab ⟨h1, h2, h3⟩
      exact ⟨_, Finset.mem_singleton_self _, by simp [h1], by simp [h2, h3]⟩
  have sg : ∀ (w : Fin n) (S : Finset (Fin n)), Cov χ (fun a b => a = w ∧ b ∈ S) S.card := by
    intro w S
    refine cov_mono (cov_family (χ := χ) S (fun d => {w, d}) (fun d _ => mono_pair χ _ _)) ?_ le_rfl
    rintro a b _ ⟨h1, h2⟩
    exact Or.inl ⟨b, h2, by simp [h1], by simp⟩
  obtain ⟨NU, hNU⟩ : ∃ NU, NU = D.filter (fun d => χ s(u, d) ≠ c3) := ⟨_, rfl⟩
  obtain ⟨NV, hNV⟩ : ∃ NV, NV = D.filter (fun d => χ s(v, d) ≠ c3) := ⟨_, rfl⟩
  have hNN : NU.card + NV.card ≤ D.card + 2 := by
    have key : ∀ d ∈ NU, ∀ d' ∈ NV, d = d' := by
      intro d hd d' hd'
      by_contra hne
      rw [hNU, Finset.mem_filter] at hd
      rw [hNV, Finset.mem_filter] at hd'
      have q1 := (memD d).1 hd.1
      have q2 := (memD d').1 hd'.1
      exact haug d q1.1 d' q2.1 hne ⟨⟨q1.2, hd.2⟩, ⟨q2.2, hd'.2⟩⟩
    have b1 : NU.card ≤ D.card := by rw [hNU]; exact Finset.card_filter_le _ _
    have b2 : NV.card ≤ D.card := by rw [hNV]; exact Finset.card_filter_le _ _
    rcases NU.eq_empty_or_nonempty with h | ⟨d, hd⟩
    · rw [h, Finset.card_empty]; omega
    rcases NV.eq_empty_or_nonempty with h | ⟨d', hd'⟩
    · rw [h, Finset.card_empty]; omega
    have e1 : NU.card ≤ 1 := Finset.card_le_one.2 (fun a ha b hb =>
      (key a ha d' hd').trans (key b hb d' hd').symm)
    have e2 : NV.card ≤ 1 := Finset.card_le_one.2 (fun a ha b hb =>
      (key d hd a ha).symm.trans (key d hd b hb))
    omega
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = E.filter (fun z => χ s(u, z) = χ s(u, v) ∧ χ s(v, z) = χ s(u, v)) :=
    ⟨_, rfl⟩
  have hZE : Z ⊆ E := by rw [hZ]; exact Finset.filter_subset _ _
  have hZc := Finset.card_sdiff_add_card_eq_card hZE
  have g2 := cov_family (χ := χ) Z (fun z => {u, v, z}) (by
    intro z hz
    rw [hZ, Finset.mem_filter] at hz
    exact mono_triple χ u v z hz.2.1 hz.2.2)
  have t := cov_union (E := fun a b => (a = u ∨ a = v) ∧ b ∈ D)
    (cov_union (E := fun a b => a = u ∧ b ∈ D) (g1 u) (sg u NU) (by
      rintro a b _ ⟨h1, h2⟩
      by_cases h : χ s(u, b) = c3
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr (Or.inl ⟨h1, by rw [hNU]; exact Finset.mem_filter.2 ⟨h2, h⟩⟩)))
    (cov_union (E := fun a b => a = v ∧ b ∈ D) (g1 v) (sg v NV) (by
      rintro a b _ ⟨h1, h2⟩
      by_cases h : χ s(v, b) = c3
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr (Or.inl ⟨h1, by rw [hNV]; exact Finset.mem_filter.2 ⟨h2, h⟩⟩)))
    (by rintro a b _ ⟨h1 | h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h1, h2⟩))
  have t2 := cov_union (E := fun a b => (a = u ∨ a = v) ∧ b ∈ E \ Z) (sg u (E \ Z)) (sg v (E \ Z))
    (by rintro a b _ ⟨h1 | h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h1, h2⟩))
  have t3 := cov_union (E := fun a b => (a = u ∨ a = v) ∧ b ∈ E) t2 g2
    (by rintro a b _ ⟨h1, h2⟩
        by_cases h : b ∈ Z
        · exact Or.inr (Or.inl ⟨b, h, by rcases h1 with h1 | h1 <;> simp [h1], by simp⟩)
        · exact Or.inl ⟨h1, Finset.mem_sdiff.2 ⟨h2, h⟩⟩)
  refine ⟨_, cov_union t t3 ?_, ?_⟩
  · rintro a b _ ⟨h1, h2⟩
    by_cases h : p b = i
    · exact Or.inl ⟨h1, (memD b).2 ⟨h2, h⟩⟩
    · exact Or.inr (Or.inl ⟨h1, (memE b).2 ⟨h2, h⟩⟩)
  · -- counting
    have hDl : (1 / 5 - 1 / 1000) * (n : ℝ) ≤ D.card := by
      refine (hXU i).trans ?_
      exact_mod_cast Finset.card_le_card (fun z hz => by
        rw [Finset.mem_inter] at hz
        exact (memD z).2 ⟨hz.2, hpX i z hz.1⟩)
    have hUl : (U.card : ℝ) ≤ n := by
      have := Finset.card_le_univ U
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    obtain ⟨β, hβ⟩ : ∃ β : Bool, ∀ j, adj5 i j = β → tau c1 c2 i j = χ s(u, v) := by
      by_cases h : χ s(u, v) = c1
      · exact ⟨true, fun j hj => by simp [tau, hj, h]⟩
      · have := col2 c1 c2 c3 _ c12 c13 c23 h huv
        exact ⟨false, fun j hj => by simp [tau, hj, this]⟩
    obtain ⟨j, k, hjk, hj, hk, aj, ak⟩ := adj_two i β
    have part : ∀ j, j ≠ i → adj5 i j = β →
        (1 / 5 - 1 / 1000 - 1 / 100000 - 1 / 50) * (n : ℝ) ≤ ((Z ∩ X j).card : ℝ) := by
      intro j hj aj
      have w1 := two_good tu tv j hj hj
      have w2 := hXU j
      have w3 := hup j
      have w4 := Finset.card_union_add_card_inter (X j ∩ U)
        ((X j).filter (fun z => (z ≠ u ∧ χ s(u, z) = tau c1 c2 i j) ∧
        (z ≠ v ∧ χ s(v, z) = tau c1 c2 i j)))
      have w5 := Finset.card_le_card (Finset.union_subset (Finset.inter_subset_left (s₁ := X j) (s₂ := U))
        (Finset.filter_subset (fun z => (z ≠ u ∧ χ s(u, z) = tau c1 c2 i j) ∧
        (z ≠ v ∧ χ s(v, z) = tau c1 c2 i j)) (X j)))
      have w6 : (X j ∩ U) ∩ ((X j).filter (fun z => (z ≠ u ∧ χ s(u, z) = tau c1 c2 i j) ∧
        (z ≠ v ∧ χ s(v, z) = tau c1 c2 i j))) ⊆ Z ∩ X j := by
        intro z hz
        rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_filter, hβ j aj] at hz
        obtain ⟨⟨h1, h2⟩, _, ⟨_, h3⟩, _, h4⟩ := hz
        rw [Finset.mem_inter, hZ, Finset.mem_filter]
        exact ⟨⟨(memE z).2 ⟨h2, by rw [hpX j z h1]; exact hj⟩, h3, h4⟩, h1⟩
      have w7 := Finset.card_le_card w6
      have w8 : ((X j ∩ U).card : ℝ) + ((X j).filter (fun z => (z ≠ u ∧ χ s(u, z) = tau c1 c2 i j) ∧
        (z ≠ v ∧ χ s(v, z) = tau c1 c2 i j))).card ≤ (X j).card + (Z ∩ X j).card := by
        exact_mod_cast (by omega : (X j ∩ U).card + ((X j).filter (fun z => (z ≠ u ∧ χ s(u, z) = tau c1 c2 i j) ∧
        (z ≠ v ∧ χ s(v, z) = tau c1 c2 i j))).card ≤ (X j).card + (Z ∩ X j).card)
      linarith
    have pj := part j hj aj
    have pk := part k hk ak
    have hZZ : (Z ∩ X j).card + (Z ∩ X k).card ≤ Z.card := by
      rw [← Finset.card_union_of_disjoint]
      · exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      · rw [Finset.disjoint_left]
        intro z h1 h2
        exact hjk ((hpX j z (Finset.mem_inter.1 h1).2).symm.trans (hpX k z (Finset.mem_inter.1 h2).2))
    have hZZ' : ((Z ∩ X j).card : ℝ) + (Z ∩ X k).card ≤ Z.card := by exact_mod_cast hZZ
    have r1 : (NU.card : ℝ) + NV.card ≤ D.card + 2 := by exact_mod_cast hNN
    have r2 : (D.card : ℝ) + E.card = U.card := by exact_mod_cast hDE
    have r3 : ((E \ Z).card : ℝ) + Z.card = E.card := by exact_mod_cast hZc
    push_cast
    linarith

lemma perm_ex : ∀ c1 c2 c3 : Fin 3, c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = c3 ∧ σ 1 = c1 ∧ σ 2 = c2 := by decide

lemma cross_unbal {n : ℕ} (p : Fin n → Fin 5) (i j : Fin 5) (h : partSize p j + 2 ≤ partSize p i) :
    (cross p Finset.univ).card + 1 ≤ 2 * n ^ 2 / 5 := by
  classical
  have hij : i ≠ j := by rintro rfl; omega
  have h1 := cross_count p Finset.univ
  have h3 : (n : ℝ) = ∑ i, (partSize p i : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (f := p) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 5)))
    (f := fun k => (partSize p k : ℝ) + ((if k = j then 1 else 0) - (if k = i then 1 else 0)))
  have e1 : ∑ k : Fin 5, ((partSize p k : ℝ) + ((if k = j then 1 else 0) - (if k = i then 1 else 0)))
      = n := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← h3]; simp
  have e2 : ∑ k : Fin 5, ((partSize p k : ℝ) + ((if k = j then 1 else 0) - (if k = i then 1 else 0))) ^ 2
      = ∑ k, (partSize p k : ℝ) ^ 2 + ((2 * (partSize p j : ℝ) + 1) - (2 * (partSize p i : ℝ) - 1)) := by
    have : ∀ k : Fin 5, ((partSize p k : ℝ) + ((if k = j then 1 else 0) - (if k = i then 1 else 0))) ^ 2 =
        (partSize p k : ℝ) ^ 2 + ((if k = j then (2 * (partSize p j : ℝ) + 1) else 0) -
          (if k = i then (2 * (partSize p i : ℝ) - 1) else 0)) := by
      intro k
      by_cases h1 : k = j
      · rw [if_pos h1, if_neg (by rw [h1]; exact hij.symm), if_pos h1,
          if_neg (by rw [h1]; exact hij.symm), h1]; ring
      · by_cases h2 : k = i
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, h2]; ring
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  rw [e1, e2, Finset.card_univ, Fintype.card_fin] at h2
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h4 : (partSize p j : ℝ) + 2 ≤ partSize p i := by exact_mod_cast h
  have h5 : 5 * ((cross p Finset.univ).card : ℝ) + 5 ≤ 2 * (n : ℝ) ^ 2 := by
    have : ∑ i, ((Finset.univ.filter (fun x => p x = i)).card : ℝ) ^ 2 =
      ∑ k, (partSize p k : ℝ) ^ 2 := rfl
    rw [this] at h1
    push_cast at h2
    linarith
  have h6 : 5 * (cross p Finset.univ).card + 5 ≤ 2 * n ^ 2 := by exact_mod_cast h5
  omega

lemma pent_save {n : ℕ} {χ : ThreeColoring n} (p : Fin n → Fin 5) (c3 : Fin 3)
    (h : ∀ x y, x ≠ y → p x = p y → χ s(x, y) = c3) (x y z : Fin n) (hyz : y ≠ z)
    (hxy : p x ≠ p y) (hxz : p x ≠ p z) (h1 : χ s(x, z) = χ s(x, y)) (h2 : χ s(y, z) = χ s(x, y)) :
    coverNumber χ + 1 ≤ 5 + (cross p Finset.univ).card := by
  classical
  let o : Fin n → Fin n → Fin n × Fin n := fun a b => if a < b then (a, b) else (b, a)
  have ho : ∀ a b, p a ≠ p b → o a b ∈ cross p Finset.univ := by
    intro a b hab
    have hne : a ≠ b := fun h => hab (by rw [h])
    dsimp only [o]
    split_ifs with hl
    · simp [cross, hl, hab]
    · simp [cross, lt_of_le_of_ne (not_lt.1 hl) hne.symm, Ne.symm hab]
  have hne : o x y ≠ o x z := by
    have a1 : x ≠ y := fun h => hxy (by rw [h])
    have a2 : x ≠ z := fun h => hxz (by rw [h])
    dsimp only [o]
    split_ifs <;> simp [Prod.ext_iff] <;> tauto
  have m1 := ho x y hxy
  have m2 : o x z ∈ (cross p Finset.univ).erase (o x y) := Finset.mem_erase.2 ⟨hne.symm, ho x z hxz⟩
  have k1 := Finset.card_erase_add_one m1
  have k2 := Finset.card_erase_add_one m2
  have g1 := cov_family (χ := χ) (Finset.univ : Finset (Fin 5))
    (fun i => Finset.univ.filter (fun x => p x = i)) (by
      intro i _
      refine ⟨c3, ?_⟩
      intro a ha b hb hab
      rw [Finset.mem_filter] at ha hb
      exact h a b hab (ha.2.trans hb.2.symm))
  rw [Finset.card_univ, Fintype.card_fin] at g1
  have g2 : Cov χ (fun a b => a ∈ ({x, y, z} : Finset (Fin n)) ∧ b ∈ ({x, y, z} : Finset (Fin n))) 1 :=
    ⟨{{x, y, z}}, by simpa using mono_triple χ x y z h1 h2, fun a b _ h => ⟨_, Finset.mem_singleton_self _, h.1, h.2⟩,
      by simp⟩
  have g3 := cov_union (E := fun a b => a ∈ ({x, y, z} : Finset (Fin n)) ∧ b ∈ ({x, y, z} : Finset (Fin n)) ∨
      (a, b) ∈ cross p Finset.univ) g2
    (cov_single χ (((cross p Finset.univ).erase (o x y)).erase (o x z))) (by
      rintro a b _ (h | h)
      · exact Or.inl h
      · by_cases q1 : (a, b) = o x y
        · left
          dsimp only [o] at q1
          split_ifs at q1 <;> simp only [Prod.mk.injEq] at q1 <;> simp [q1.1, q1.2]
        · by_cases q2 : (a, b) = o x z
          · left
            dsimp only [o] at q2
            split_ifs at q2 <;> simp only [Prod.mk.injEq] at q2 <;> simp [q2.1, q2.2]
          · exact Or.inr (Or.inl (Finset.mem_erase.2 ⟨q2, Finset.mem_erase.2 ⟨q1, h⟩⟩)))
  have g4 := cov_cover (cov_union (E := fun _ _ => True) g1 g3 (by
    intro a b hab _
    by_cases hp : p a = p b
    · exact Or.inl ⟨p a, Finset.mem_univ _, by simp, by simp [hp]⟩
    · rcases lt_or_gt_of_ne hab with h2 | h2
      · exact Or.inr (Or.inl (Or.inr (by simp [cross, h2, hp])))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [cross, h2, Ne.symm hp]))))))
  omega

set_option maxHeartbeats 2000000 in
lemma stageB {n : ℕ} (hn : 100000 ≤ n) {χ : ThreeColoring n} {c1 c2 c3 : Fin 3}
    {X : Fin 5 → Finset (Fin n)} (hC : Core χ c1 c2 c3 X (1 / 100000))
    (hcov : 2 * n ^ 2 / 5 + 5 ≤ coverNumber χ) : HasPentagonForm χ := by
  classical
  have hC' := hC
  obtain ⟨c12, c13, c23, hdisj, hlo, hup, hin, hcr, hex⟩ := hC'
  have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have hXT : ∀ i, ∀ x ∈ X i, Typ χ c1 c2 X i x := by
    intro i x hx j hj
    have h1 := hex i j hj.symm x hx
    have h2 := Finset.card_filter_add_card_filter_not (s := X j) (fun y => χ s(x, y) ≠ tau c1 c2 i j)
    have h3 : (X j).filter (fun y => ¬ χ s(x, y) ≠ tau c1 c2 i j) ⊆
        (X j).filter (fun y => y ≠ x ∧ χ s(x, y) = tau c1 c2 i j) := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨hy.1, ?_, not_not.1 hy.2⟩
      rintro rfl
      exact Finset.disjoint_left.1 (hdisj i j hj.symm) hx hy.1
    have h4 := Finset.card_le_card h3
    have h5 : ((X j).card : ℝ) ≤ ((X j).filter (fun y => χ s(x, y) ≠ tau c1 c2 i j)).card +
      ((X j).filter (fun y => y ≠ x ∧ χ s(x, y) = tau c1 c2 i j)).card := by
      have h6 : (X j).card ≤ ((X j).filter (fun y => χ s(x, y) ≠ tau c1 c2 i j)).card +
        ((X j).filter (fun y => y ≠ x ∧ χ s(x, y) = tau c1 c2 i j)).card := by omega
      exact_mod_cast h6
    have : (1 : ℝ) / 100000 * n ≤ 1 / 100 * n := by linarith
    simp only [ge_iff_le]
    linarith
  have pos_good : ∀ i i' x y, Typ χ c1 c2 X i x → Typ χ c1 c2 X i' y → ∀ j, j ≠ i → j ≠ i' →
      ∃ z ∈ X j, (z ≠ x ∧ χ s(x, z) = tau c1 c2 i j) ∧ (z ≠ y ∧ χ s(y, z) = tau c1 c2 i' j) := by
    intro i i' x y h1 h2 j hj hj'
    have h3 := two_good h1 h2 j hj hj'
    have h4 := hlo j
    have h5 : (0 : ℝ) < (((X j).filter (fun z => (z ≠ x ∧ χ s(x, z) = tau c1 c2 i j) ∧
        (z ≠ y ∧ χ s(y, z) = tau c1 c2 i' j))).card : ℝ) := by linarith
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (by exact_mod_cast h5)
    rw [Finset.mem_filter] at hz
    exact ⟨z, hz.1, hz.2⟩
  have tinj : ∀ i j i' j', tau c1 c2 i j = tau c1 c2 i' j' → adj5 i j = adj5 i' j' := by
    intro i j i' j' h
    unfold tau at h
    cases h5 : adj5 i j <;> cases h6 : adj5 i' j' <;> simp [h5, h6] at h ⊢ <;>
      first | exact c12 h.symm | exact c12 h
  have uniq : ∀ i i' x, Typ χ c1 c2 X i x → Typ χ c1 c2 X i' x → i = i' := by
    intro i i' x h1 h2
    by_contra hne
    obtain ⟨j, j1, j2, j3⟩ := adj_sep i i' hne
    obtain ⟨z, _, ⟨_, h3⟩, _, h4⟩ := pos_good i i' x x h1 h2 j j1 j2
    exact j3 (tinj _ _ _ _ (h3.symm.trans h4))
  obtain ⟨p, hp⟩ : ∃ p : Fin n → Fin 5, ∀ x, (∃ i, Typ χ c1 c2 X i x) → Typ χ c1 c2 X (p x) x := by
    have : ∀ x, ∃ i, (∃ i, Typ χ c1 c2 X i x) → Typ χ c1 c2 X i x := by
      intro x
      by_cases h : ∃ i, Typ χ c1 c2 X i x
      · obtain ⟨i, hi⟩ := h; exact ⟨i, fun _ => hi⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    exact ⟨fun x => (this x).choose, fun x => (this x).choose_spec⟩
  have hpX : ∀ k, ∀ z ∈ X k, p z = k := fun k z hz =>
    uniq _ _ z (hp z ⟨k, hXT k z hz⟩) (hXT k z hz)
  obtain ⟨F, hF⟩ : ∃ F, F = (Finset.univ : Finset (Fin n)).filter (fun x => ¬ ∃ i, Typ χ c1 c2 X i x) :=
    ⟨_, rfl⟩
  have memF : ∀ x, x ∈ F ↔ ¬ ∃ i, Typ χ c1 c2 X i x := by intro x; simp [hF]
  obtain ⟨P, U, hUN, hcard, hVM, hPU, hcovN, hind, haug⟩ := max_match
    (fun x y => x ≠ y ∧ p x = p y ∧ χ s(x, y) ≠ c3)
    (fun x y h => ⟨h.1.symm, h.2.1.symm, by rw [Sym2.eq_swap]; exact h.2.2⟩) (fun y h => h.1 rfl) Fᶜ
  have hgr : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → p a = p b → χ s(a, b) = c3 := by
    intro a ha b hb hab hpab
    by_contra h
    exact hind a ha b hb ⟨hab, hpab, h⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (Finset.univ.biUnion X)ᶜ := ⟨_, rfl⟩
  have memR : ∀ x, x ∈ R ↔ ∀ i, x ∉ X i := by intro x; simp [hR]
  have hRc : (R.card : ℝ) ≤ 5 / 100000 * n := by
    have h1 := Finset.card_add_card_compl (Finset.univ.biUnion X)
    rw [Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij), ← hR, Fintype.card_fin] at h1
    have h2 : ∑ i, ((X i).card : ℝ) + R.card = n := by exact_mod_cast h1
    have h3 : ∑ i : Fin 5, (1 / 5 - 1 / 100000) * (n : ℝ) ≤ ∑ i, ((X i).card : ℝ) :=
      Finset.sum_le_sum (fun i _ => hlo i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    push_cast at h3
    linarith
  have hFR : F ⊆ R := by
    intro x hx
    rw [memR]
    intro i hi
    exact (memF x).1 hx ⟨i, hXT i x hi⟩
  have hFc : (F.card : ℝ) ≤ 5 / 100000 * n :=
    le_trans (by exact_mod_cast Finset.card_le_card hFR) hRc
  have hPc : (P.card : ℝ) ≤ 5 / 100000 * n := by
    have h1 := pick hVM R ∅ (Finset.empty_subset _) (fun _ _ => by simp) (by
      intro q hq
      by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2⟩ := hcon
      rw [memR] at h1 h2
      push Not at h1 h2
      obtain ⟨i, hi⟩ := h1
      obtain ⟨j, hj⟩ := h2
      obtain ⟨a1, a2, a3⟩ := (hVM.1 q hq).1
      have : i = j := by rw [← hpX i _ hi, ← hpX j _ hj]; exact a2
      subst this
      exact a3 (hin i _ hi _ hj a1))
    rw [Finset.card_empty, add_zero] at h1
    exact le_trans (by exact_mod_cast h1) hRc
  have hFn := Finset.card_add_card_compl F
  rw [Fintype.card_fin] at hFn
  have hUn : (U.card : ℝ) = n - F.card - 2 * P.card := by
    have : U.card + 2 * P.card + F.card = n := by omega
    have : (U.card : ℝ) + 2 * P.card + F.card = n := by exact_mod_cast this
    linarith
  obtain ⟨Wd, hWd⟩ : ∃ Wd, Wd = Fᶜ \ U := ⟨_, rfl⟩
  have hWc : Wd.card = 2 * P.card := by
    have := Finset.card_sdiff_add_card_eq_card hUN
    rw [← hWd] at this; omega
  have hXU : ∀ k, (1 / 5 - 1 / 1000) * (n : ℝ) ≤ (((X k) ∩ U).card : ℝ) := by
    intro k
    have h1 : X k ⊆ (X k ∩ U) ∪ Wd := by
      intro z hz
      by_cases h : z ∈ U
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hz, h⟩)
      · refine Finset.mem_union_right _ ?_
        rw [hWd, Finset.mem_sdiff, Finset.mem_compl, memF]
        exact ⟨not_not.2 ⟨k, hXT k z hz⟩, h⟩
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    rw [hWc] at h2
    have h3 : ((X k).card : ℝ) ≤ (X k ∩ U).card + 2 * P.card := by exact_mod_cast h2
    have h4 := hlo k
    linarith
  -- pieces
  have pcs : ∀ q : Fin n × Fin n, ∃ m : ℕ, q ∈ P →
      Cov χ (fun a b => (a = q.1 ∨ a = q.2) ∧ b ∈ U) m ∧ (m : ℝ) ≤ 145 / 100 * n := by
    intro q
    by_cases hq : q ∈ P
    · obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := hVM.1 q hq
      rw [Finset.mem_compl, memF, not_not] at a4 a5
      have t1 := hp _ a4
      have t2 := hp _ a5
      rw [← a2] at t2
      obtain ⟨m, hm⟩ := pair_cost hn c12 c13 c23 hup p hpX U q.1 q.2 (p q.1) t1 t2 a3 hgr (by
        rintro d hd d' hd' hdd ⟨⟨h1, h2⟩, h3, h4⟩
        refine haug q hq d hd d' hd' hdd ⟨⟨?_, h1.symm, h2⟩, ?_, a2.symm.trans h3.symm, h4⟩
        · rintro h; exact (hPU q hq).1 (h ▸ hd)
        · rintro h; exact (hPU q hq).2 (h ▸ hd')) hXU
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose mp hmp using pcs
  have stars : ∀ x : Fin n, ∃ m : ℕ, x ∈ F → Cov χ (fun a _ => a = x) m ∧
      (m : ℝ) ≤ (4 / 5 - 1 / 2000) * n := by
    intro x
    by_cases hx : x ∈ F
    · rcases star hC hn x with h | ⟨m, h1, h2⟩
      · exact absurd h ((memF x).1 hx)
      · have h3 := cov_family (χ := χ) R (fun u => {x, u}) (fun u _ => mono_pair χ _ _)
        refine ⟨m + R.card, fun _ => ⟨cov_union h1 h3 ?_, ?_⟩⟩
        · rintro a b _ hax
          by_cases hb : b ∈ R
          · exact Or.inr (Or.inl ⟨b, hb, by simp [hax], by simp⟩)
          · rw [memR] at hb
            push Not at hb
            exact Or.inl ⟨hax, hb⟩
        · push_cast; linarith
    · exact ⟨0, fun h => absurd h hx⟩
  choose ms hms using stars
  have T1 := pent_base (χ := χ) p c3 U hgr
  have T2 := cov_sum P (fun q a b => (a = q.1 ∨ a = q.2) ∧ b ∈ U) mp (fun q hq => (hmp q hq).1)
  have T3 := cov_single χ (Wd ×ˢ Wd)
  have T4 := cov_sum F (fun x a _ => a = x) ms (fun q hq => (hms q hq).1)
  have T := cov_cover (cov_union (E := fun _ _ => True)
    (cov_union (E := fun a b => a ∉ F ∧ b ∉ F)
    (cov_union (E := fun a b => a ∉ F ∧ b ∈ U) T1 T2 (by
      rintro a b _ ⟨h1, h2⟩
      rcases hcovN a (Finset.mem_compl.2 h1) with h | ⟨q, hq, h⟩
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr (Or.inl ⟨q, hq, h, h2⟩))) T3 (by
      rintro a b _ ⟨h1, h2⟩
      by_cases ha : a ∈ U
      · exact Or.inr (Or.inr (Or.inl ⟨h2, ha⟩))
      · by_cases hb : b ∈ U
        · exact Or.inl ⟨h1, hb⟩
        · refine Or.inr (Or.inl (Finset.mem_product.2 ⟨?_, ?_⟩)) <;> rw [hWd, Finset.mem_sdiff,
            Finset.mem_compl]
          · exact ⟨h1, ha⟩
          · exact ⟨h2, hb⟩)) T4 (by
      intro a b _ _
      by_cases ha : a ∈ F
      · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
      · by_cases hb : b ∈ F
        · exact Or.inr (Or.inr (Or.inr ⟨b, hb, rfl⟩))
        · exact Or.inl ⟨ha, hb⟩))
  rw [Finset.card_product, hWc] at T
  have S2 : ∑ q ∈ P, (mp q : ℝ) ≤ P.card * (145 / 100 * n) := by
    rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ (fun q hq => (hmp q hq).2)
  have S4 : ∑ q ∈ F, (ms q : ℝ) ≤ F.card * ((4 / 5 - 1 / 2000) * n) := by
    rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ (fun q hq => (hms q hq).2)
  have S1 := cross_le p U
  have hTR : (coverNumber χ : ℝ) ≤ 5 + (cross p U).card + ∑ q ∈ P, (mp q : ℝ) +
      2 * P.card * (2 * P.card) + ∑ q ∈ F, (ms q : ℝ) := by exact_mod_cast T
  have hcovR : 2 / 5 * (n : ℝ) ^ 2 + 4 ≤ coverNumber χ := by
    have h1 : 2 * n ^ 2 ≤ 5 * (2 * n ^ 2 / 5) + 4 := by omega
    have h2 : 2 * n ^ 2 + 20 ≤ 5 * coverNumber χ := by omega
    have h3 : 2 * (n : ℝ) ^ 2 + 20 ≤ 5 * (coverNumber χ : ℝ) := by exact_mod_cast h2
    linarith
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = F.card := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = P.card := ⟨_, rfl⟩
  have hf0 : 0 ≤ f := by rw [hf]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  rw [hUn] at S1
  rw [← hf] at S4 hFc
  rw [← hs] at S2 hPc hTR
  rw [← hf, ← hs] at S1
  have main : 1 / 4000 * n * (f + s) ≤ 1 := by
    have g1 : (f + 2 * s) * (f + 2 * s) ≤ (15 / 100000 * n) * (f + 2 * s) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have g2 : s * s ≤ (5 / 100000 * n) * s := mul_le_mul_of_nonneg_right hPc hs0
    have g3 : 0 ≤ n * s := by positivity
    have g4 : 0 ≤ n * f := by positivity
    nlinarith
  have hfs : f + s < 1 := by
    by_contra hcon
    push Not at hcon
    have : (25 : ℝ) * 1 ≤ 1 / 4000 * n * (f + s) := mul_le_mul (by linarith) hcon (by norm_num) (by linarith)
    linarith
  have hF0 : F.card = 0 := by
    have : (F.card : ℝ) < 1 := by rw [← hf]; linarith
    have : F.card < 1 := by exact_mod_cast this
    omega
  have hP0 : P.card = 0 := by
    have : (P.card : ℝ) < 1 := by rw [← hs]; linarith
    have : P.card < 1 := by exact_mod_cast this
    omega
  have hUuniv : U = Finset.univ := by
    apply (Finset.card_eq_iff_eq_univ U).1
    rw [Fintype.card_fin]; omega
  have hTyp : ∀ x, Typ χ c1 c2 X (p x) x := by
    intro x
    apply hp
    by_contra h
    rw [Finset.card_eq_zero] at hF0
    have := (memF x).2 h
    rw [hF0] at this
    simp at this
  have hgreen : ∀ x y, x ≠ y → p x = p y → χ s(x, y) = c3 := by
    intro x y hxy h
    exact hgr x (by rw [hUuniv]; exact Finset.mem_univ _) y (by rw [hUuniv]; exact Finset.mem_univ _) hxy h
  have hcU : coverNumber χ ≤ 5 + (cross p Finset.univ).card := by
    rw [hUuniv] at T1
    exact cov_cover (cov_mono T1 (fun x y _ _ => Or.inl ⟨Finset.mem_univ _, Finset.mem_univ _⟩) le_rfl)
  have hcl : (cross p Finset.univ).card ≤ 2 * n ^ 2 / 5 := by
    have h1 := cross_le p Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 : 5 * ((cross p Finset.univ).card : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by linarith
    have h3 : 5 * (cross p Finset.univ).card ≤ 2 * n ^ 2 := by exact_mod_cast h2
    omega
  have notri : ∀ x y z, y ≠ z → p x ≠ p y → p x ≠ p z →
      ¬ (χ s(x, z) = χ s(x, y) ∧ χ s(y, z) = χ s(x, y)) := by
    rintro x y z hyz hxy hxz ⟨h1, h2⟩
    have := pent_save p c3 hgreen x y z hyz hxy hxz h1 h2
    omega
  obtain ⟨σ, s0, s1, s2⟩ := perm_ex c1 c2 c3 c12 c13 c23
  refine ⟨p, σ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have h1 := hlo i
    have h2 : (0 : ℝ) < (X i).card := by linarith
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (by exact_mod_cast h2)
    exact ⟨z, hpX i z hz⟩
  · intro i j
    by_contra hcon
    have := cross_unbal p i j (by omega)
    omega
  · intro x y hxy h
    rw [s0]; exact hgreen x y hxy h
  · intro x y hxy
    rw [s0, s1, s2]
    have key : χ s(x, y) = c3 ∨ χ s(x, y) = tau c1 c2 (p x) (p y) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2⟩ := hcon
      obtain ⟨k, k1, k2, k3, k4⟩ := adj_common (p x) (p y) hxy
      obtain ⟨z, hz, ⟨_, h3⟩, _, h4⟩ := pos_good _ _ x y (hTyp x) (hTyp y) k k1 k2
      have hpz := hpX k z hz
      have h5 : χ s(x, y) = tau c1 c2 (p x) k := by
        unfold tau at h2 ⊢
        rw [k3]
        cases h : adj5 (p x) (p y)
        · rw [h] at h2
          simp at h2 ⊢
          exact col2 c2 c1 c3 _ c12.symm c23 c13 h2 h1
        · rw [h] at h2
          simp at h2 ⊢
          exact col2 c1 c2 c3 _ c12 c13 c23 h2 h1
      have h6 : tau c1 c2 (p y) k = tau c1 c2 (p x) k := by unfold tau; rw [k3, k4]
      apply notri z x y (fun h => hxy (by rw [h])) (by rw [hpz]; exact k1) (by rw [hpz]; exact k2)
      rw [Sym2.eq_swap (a := z) (b := y), Sym2.eq_swap (a := z) (b := x), h3, h4, h5, h6]
      exact ⟨rfl, rfl⟩
    rcases key with h | h
    · exact Or.inl h
    · right
      rw [h]
      unfold tau
      by_cases ha : adj5 (p x) (p y) = true
      · rw [if_pos ha, if_pos ((cyc_adj _ _).2 ha)]
      · rw [if_neg ha, if_neg (fun h => ha ((cyc_adj _ _).1 h))]
  · intro x y z hxy hyz h1 h2
    rw [s0] at h1 h2
    by_contra hne
    exact notri x y z hne hxy (by rw [← hyz]; exact hxy)
      ⟨h2.trans h1.symm, (hgreen y z hne hyz).trans h1.symm⟩
  · intro x y z hxy hxz hyz h1 h2 h3
    rw [s0] at h1 h2 h3
    exact notri x y z (fun h => hyz (by rw [h])) hxy hxz ⟨h2.trans h1.symm, h3.trans h1.symm⟩

end Prove2MeErdosThreeColorCliqueCover.Proof_eventual_equality_iff

open Prove2MeErdosThreeColorCliqueCover.Proof_eventual_equality_iff

theorem Prove2MeErdosThreeColorCliqueCover.eventual_equality_iff :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ χ : ThreeColoring n,
      coverNumber χ = (2 * n ^ 2) / 5 + 5 ↔ HasPentagonForm χ := by
  obtain ⟨N, hN⟩ := stageA (1 / 100000) (by norm_num)
  refine ⟨max N 100000, fun n hn χ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 : N ≤ n := le_trans (le_max_left _ _) hn
    have h2 : 100000 ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨c1, c2, c3, X, hX⟩ := hN n h1 χ (by
      have h3 : 2 * n ^ 2 ≤ 5 * coverNumber χ := by omega
      have h4 : 2 * (n : ℝ) ^ 2 ≤ 5 * (coverNumber χ : ℝ) := by exact_mod_cast h3
      linarith)
    exact stageB h2 hX h.ge
  · have h2 : 100000 ≤ n := le_trans (le_max_right _ _) hn
    exact forward (by omega) χ h
