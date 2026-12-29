-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeNovelliThibonMonomialProduct.Proof_monomial_product.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeNovelliThibonMonomialProduct

open Prove2MeNovelliThibonMonomialProduct

open scoped BigOperators

namespace Prove2MeNovelliThibonMonomialProduct.Proof_monomial_product

noncomputable def P2 {ι R : Type*} [DecidableEq ι] [CommRing R] (wt : ι → ι → R) (A : Finset ι) (x y : R) : R :=
  ∑ S ∈ A.powerset, (∏ u ∈ A, if u ∈ S then y else x) *
    ∏ u ∈ A, ∏ v ∈ A, if u ∈ S ∧ v ∉ S then wt u v else 1

lemma P2_insert_one {ι R : Type*} [DecidableEq ι] [CommRing R] (wt : ι → ι → R) (B : Finset ι) (u : ι) (hu : u ∉ B)
    (g : Finset ι → R) (x y : R) :
    ∑ S ∈ B.powerset, ((∏ w ∈ insert u B, if w ∈ insert u S then y else x) *
      ∏ w ∈ insert u B, ∏ v ∈ insert u B, if w ∈ insert u S ∧ v ∉ insert u S then wt w v else 1) * g S
    = y * ∑ S ∈ B.powerset, ((∏ w ∈ B, if w ∈ S then y else x) *
      ∏ w ∈ B, ∏ v ∈ B, if w ∈ S ∧ v ∉ S then wt w v else 1) * ((∏ v ∈ B, if v ∉ S then wt u v else 1) * g S) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSB := Finset.mem_powerset.1 hS
  have huS : u ∉ S := fun h => hu (hSB h)
  have hne : ∀ v ∈ B, v ≠ u := fun v hv h => hu (h ▸ hv)
  rw [Finset.prod_insert hu, Finset.prod_insert hu, Finset.prod_insert hu]
  have e1 : (∏ w ∈ B, if w ∈ insert u S then y else x) = ∏ w ∈ B, if w ∈ S then y else x :=
    Finset.prod_congr rfl fun w hw => by simp [hne w hw]
  have e2 : (∏ v ∈ B, if u ∈ insert u S ∧ v ∉ insert u S then wt u v else 1) = ∏ v ∈ B, if v ∉ S then wt u v else 1 :=
    Finset.prod_congr rfl fun w hw => by simp [hne w hw]
  have e3 : (∏ w ∈ B, ∏ v ∈ insert u B, if w ∈ insert u S ∧ v ∉ insert u S then wt w v else 1)
      = ∏ w ∈ B, ∏ v ∈ B, if w ∈ S ∧ v ∉ S then wt w v else 1 := by
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [Finset.prod_insert hu]
    simp only [Finset.mem_insert_self, not_true, and_false, if_false, one_mul]
    exact Finset.prod_congr rfl fun v hv => by simp [hne w hw, hne v hv]
  rw [e1, e2, e3]
  simp
  ring

lemma P2_insert_zero {ι R : Type*} [DecidableEq ι] [CommRing R] (wt : ι → ι → R) (B : Finset ι) (u : ι) (hu : u ∉ B)
    (g : Finset ι → R) (x y : R) :
    ∑ S ∈ B.powerset, ((∏ w ∈ insert u B, if w ∈ S then y else x) *
      ∏ w ∈ insert u B, ∏ v ∈ insert u B, if w ∈ S ∧ v ∉ S then wt w v else 1) * g S
    = x * ∑ S ∈ B.powerset, ((∏ w ∈ B, if w ∈ S then y else x) *
      ∏ w ∈ B, ∏ v ∈ B, if w ∈ S ∧ v ∉ S then wt w v else 1) * ((∏ v ∈ B, if v ∈ S then wt v u else 1) * g S) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSB := Finset.mem_powerset.1 hS
  have huS : u ∉ S := fun h => hu (hSB h)
  rw [Finset.prod_insert hu, Finset.prod_insert hu, Finset.prod_insert hu]
  have e3 : (∏ w ∈ B, ∏ v ∈ insert u B, if w ∈ S ∧ v ∉ S then wt w v else 1)
      = (∏ w ∈ B, if w ∈ S then wt w u else 1) * ∏ w ∈ B, ∏ v ∈ B, if w ∈ S ∧ v ∉ S then wt w v else 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [Finset.prod_insert hu]
    simp [huS]
  rw [e3]
  simp [huS]
  ring

lemma P2_symm {ι R : Type*} [DecidableEq ι] [CommRing R] (κ : ι → ℕ) (hκ : Function.Injective κ) (wt : ι → ι → R) (q : R)
    (h1 : ∀ u v, ¬ κ u < κ v → wt u v = 1)
    (h2 : ∀ u v w, κ u < κ v → κ v < κ w → wt u w ≠ 1 → wt u v = q ∧ wt v w = q) :
    ∀ (k : ℕ) (A : Finset ι), A.card = k → ∀ x y : R, P2 wt A x y = P2 wt A y x := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro A hA x y
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [P2]
  obtain ⟨N, hN, hmax⟩ := A.exists_max_image κ hne
  obtain ⟨B, hNB, rfl⟩ : ∃ B, N ∉ B ∧ insert N B = A := ⟨A.erase N, by simp, Finset.insert_erase hN⟩
  have hBc : B.card < k := by rw [← hA, Finset.card_insert_of_notMem hNB]; omega
  have hBN : ∀ v ∈ B, κ v < κ N := fun v hv =>
    lt_of_le_of_ne (hmax v (by simp [hv])) (fun h => hNB (hκ h ▸ hv))
  have claim : ∀ C : Finset ι, C ⊆ B → (∀ v ∈ B, ∀ c ∈ C, κ c < κ v → v ∈ C) →
      ∃ K : R, ∀ p : R × R, (p = (x, y) ∨ p = (y, x)) →
      ∑ S ∈ B.powerset, ((∏ w ∈ B, if w ∈ S then p.2 else p.1) *
        ∏ w ∈ B, ∏ v ∈ B, if w ∈ S ∧ v ∉ S then wt w v else 1) * (∏ v ∈ C, if v ∈ S then wt v N else 1)
      = P2 wt B x y + p.2 * K := by
    intro C
    induction C using Finset.induction_on_min_value κ with
    | empty =>
      intro _ _
      refine ⟨0, ?_⟩
      rintro p (rfl | rfl)
      · simp [P2]
      · rw [IH _ hBc B rfl x y]; simp [P2]
    | insert a s has hmin ih =>
      intro hsB hup
      have haB : a ∈ B := hsB (by simp)
      obtain ⟨K, hK⟩ := ih (fun v hv => hsB (by simp [hv])) (by
        intro v hv c hc hcv
        have := hup v hv c (by simp [hc]) hcv
        rcases Finset.mem_insert.1 this with rfl | h
        · have := hmin c hc; omega
        · exact h)
      by_cases ha : wt a N = 1
      · refine ⟨K, fun p hp => ?_⟩
        rw [← hK p hp]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.prod_insert has, ha]; simp
      obtain ⟨D, haD, rfl⟩ : ∃ D, a ∉ D ∧ insert a D = B := ⟨B.erase a, by simp, Finset.insert_erase haB⟩
      have hDc : D.card < k := by
        have := Finset.card_insert_of_notMem haD; omega
      have hsD : s ⊆ D := by
        intro v hv
        have := hsB (Finset.mem_insert_of_mem hv)
        rcases Finset.mem_insert.1 this with rfl | h
        · exact absurd hv has
        · exact h
      refine ⟨K + (wt a N - 1) * (q ^ s.card * P2 wt D x y), fun p hp => ?_⟩
      have hDs : P2 wt D p.1 p.2 = P2 wt D x y := by
        rcases hp with rfl | rfl
        · rfl
        · exact IH _ hDc D rfl y x
      have key : ∑ S ∈ D.powerset, ((∏ w ∈ insert a D, if w ∈ insert a S then p.2 else p.1) *
        ∏ w ∈ insert a D, ∏ v ∈ insert a D, if w ∈ insert a S ∧ v ∉ insert a S then wt w v else 1) *
          (∏ v ∈ s, if v ∈ insert a S then wt v N else 1) = p.2 * (q ^ s.card * P2 wt D x y) := by
        rw [P2_insert_one wt D a haD, ← hDs, P2, Finset.mul_sum (a := q ^ s.card)]
        congr 1
        refine Finset.sum_congr rfl fun S hS => ?_
        have : (∏ v ∈ D, if v ∉ S then wt a v else 1) * (∏ v ∈ s, if v ∈ insert a S then wt v N else 1) = q ^ s.card := by
          rw [← Finset.prod_subset hsD (f := fun v => if v ∉ S then wt a v else 1), ← Finset.prod_mul_distrib, ← Finset.prod_const]
          · refine Finset.prod_congr rfl fun v hv => ?_
            have hva : v ≠ a := fun h => has (h ▸ hv)
            have hlt : κ a < κ v := lt_of_le_of_ne (hmin v hv) (fun h => hva (hκ h).symm)
            have := h2 a v N hlt (hBN v (hsB (by simp [hv]))) ha
            by_cases hvS : v ∈ S <;> simp [hvS, hva, this.1, this.2]
          · intro v hv hvs
            have : ¬ κ a < κ v := by
              intro h
              have := hup v (by simp [hv]) a (by simp) h
              rcases Finset.mem_insert.1 this with rfl | h
              · exact haD hv
              · exact hvs h
            simp [h1 _ _ this]
        rw [this]; ring
      have e := hK p hp
      rw [Finset.sum_powerset_insert haD] at e ⊢
      rw [key] at e
      have e2 : ∀ S ∈ D.powerset, (∏ v ∈ insert a s, if v ∈ S then wt v N else 1) = ∏ v ∈ s, if v ∈ S then wt v N else 1 := by
        intro S hS
        have : a ∉ S := fun h => haD (Finset.mem_powerset.1 hS h)
        rw [Finset.prod_insert has]; simp [this]
      have e3 : ∀ S ∈ D.powerset, (∏ v ∈ insert a s, if v ∈ insert a S then wt v N else 1) = wt a N * ∏ v ∈ s, if v ∈ insert a S then wt v N else 1 := by
        intro S hS
        rw [Finset.prod_insert has]; simp
      have e4 : ∑ S ∈ D.powerset, ((∏ w ∈ insert a D, if w ∈ insert a S then p.2 else p.1) *
        ∏ w ∈ insert a D, ∏ v ∈ insert a D, if w ∈ insert a S ∧ v ∉ insert a S then wt w v else 1) *
          (∏ v ∈ insert a s, if v ∈ insert a S then wt v N else 1) = wt a N * (p.2 * (q ^ s.card * P2 wt D x y)) := by
        rw [← key, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [e3 S hS]; ring
      rw [e4, Finset.sum_congr rfl fun S hS => by rw [e2 S hS]]
      linear_combination e
  obtain ⟨K, hK⟩ := claim B (le_refl _) (fun v hv _ _ _ => hv)
  have rec' : ∀ p : R × R, (p = (x, y) ∨ p = (y, x)) → P2 wt (insert N B) p.1 p.2 = p.1 * (P2 wt B x y + p.2 * K) + p.2 * P2 wt B x y := by
    intro p hp
    have a1 := P2_insert_zero wt B N hNB (fun _ => 1) p.1 p.2
    have a2 := P2_insert_one wt B N hNB (fun _ => 1) p.1 p.2
    simp only [mul_one] at a1 a2
    rw [P2, Finset.sum_powerset_insert hNB, a1, a2, hK p hp]
    congr 2
    have : P2 wt B x y = P2 wt B p.1 p.2 := by
      rcases hp with rfl | rfl
      · rfl
      · exact IH _ hBc B rfl x y
    rw [this, P2]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_eq_one (s := B) (f := fun v => if v ∉ S then wt N v else 1), mul_one]
    intro v hv
    simp [h1 N v (by have := hBN v hv; omega)]
  have r1 := rec' (x, y) (Or.inl rfl)
  have r2 := rec' (y, x) (Or.inr rfl)
  simp only at r1 r2
  rw [r1, r2]; ring


noncomputable def WF {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {m : ℕ} (wt : ι → ι → R) (x : Fin m → R) : R :=
  ∑ f : ι → Fin m, (∏ u, ∏ v, if f v < f u then wt u v else 1) * ∏ u, x (f u)

lemma WF_fiber {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {m : ℕ} (a b : Fin m) (hab : a ≠ b)
    (F : (ι → Fin m) → R) :
    ∑ f, F f = ∑ g ∈ Finset.univ.filter (fun g : ι → Fin m => ∀ u, g u ≠ b),
      ∑ S ∈ (Finset.univ.filter (fun u => g u = a)).powerset, F (fun u => if u ∈ S then b else g u) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun (p : (_ : ι → Fin m) × Finset ι) _ => fun u => if u ∈ p.2 then b else p.1 u)
    (fun f _ => ⟨fun u => if f u = b then a else f u, Finset.univ.filter (fun u => f u = b)⟩) ?_ ?_ ?_ ?_ ?_
  · intros; simp
  · intro f _
    rw [Finset.mem_sigma]
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u
      split_ifs with h
      · exact hab
      · exact h
    · rw [Finset.mem_powerset]
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      simp [hu]
  · rintro ⟨g, S⟩ h
    rw [Finset.mem_sigma] at h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : (fun u => if (if u ∈ S then b else g u) = b then a else (if u ∈ S then b else g u)) = g := by
      funext u
      by_cases hu : u ∈ S
      · have := h2 hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        simp [hu, this]
      · simp [hu, h1 u]
    have e2 : Finset.univ.filter (fun u => (if u ∈ S then b else g u) = b) = S := by
      ext u
      by_cases hu : u ∈ S <;> simp [hu, h1 u]
    simp only [e1, e2]
  · intro f _
    funext u
    by_cases hu : f u = b <;> simp [hu]
  · intros; rfl

lemma WF_swap {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (κ : ι → ℕ) (hκ : Function.Injective κ) (wt : ι → ι → R) (q : R)
    (h1 : ∀ u v, ¬ κ u < κ v → wt u v = 1)
    (h2 : ∀ u v w, κ u < κ v → κ v < κ w → wt u w ≠ 1 → wt u v = q ∧ wt v w = q)
    {m : ℕ} (x : Fin m → R) (a b : Fin m) (hab : a < b) (hc : ∀ c, c ≠ a → c ≠ b → (c < a ↔ c < b)) :
    WF wt (x ∘ Equiv.swap a b) = WF wt x := by
  have main : ∀ x : Fin m → R, WF wt x = ∑ g ∈ Finset.univ.filter (fun g : ι → Fin m => ∀ u, g u ≠ b),
      ((∏ u, ∏ v, if g v < g u then wt u v else 1) * ∏ u ∈ Finset.univ.filter (fun u => ¬ g u = a), x (g u)) *
        P2 wt (Finset.univ.filter (fun u => g u = a)) (x a) (x b) := by
    intro x
    rw [WF, WF_fiber a b hab.ne]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg : ∀ u, g u ≠ b := by simpa using hg
    rw [P2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSa : ∀ u ∈ S, g u = a := fun u hu => by
      have := (Finset.mem_powerset.1 hS) hu; simpa using this
    have e1 : (∏ u, x (if u ∈ S then b else g u)) = (∏ u ∈ Finset.univ.filter (fun u => g u = a), if u ∈ S then x b else x a) *
        ∏ u ∈ Finset.univ.filter (fun u => ¬ g u = a), x (g u) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u => g u = a)]
      congr 1
      · refine Finset.prod_congr rfl fun u hu => ?_
        have : g u = a := by simpa using hu
        by_cases huS : u ∈ S <;> simp [huS, this]
      · refine Finset.prod_congr rfl fun u hu => ?_
        have : ¬ g u = a := by simpa using hu
        have huS : u ∉ S := fun h => this (hSa u h)
        simp [huS]
    have e2 : (∏ u, ∏ v, if (if v ∈ S then b else g v) < (if u ∈ S then b else g u) then wt u v else 1) =
        (∏ u, ∏ v, if g v < g u then wt u v else 1) *
        ∏ u ∈ Finset.univ.filter (fun u => g u = a), ∏ v ∈ Finset.univ.filter (fun u => g u = a), if u ∈ S ∧ v ∉ S then wt u v else 1 := by
      have e3 : (∏ u ∈ Finset.univ.filter (fun u => g u = a), ∏ v ∈ Finset.univ.filter (fun u => g u = a), if u ∈ S ∧ v ∉ S then wt u v else 1)
          = ∏ u, ∏ v, if (g u = a ∧ g v = a) ∧ u ∈ S ∧ v ∉ S then wt u v else 1 := by
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun u _ => ?_
        by_cases hu : g u = a
        · rw [if_pos hu, Finset.prod_filter]
          refine Finset.prod_congr rfl fun v _ => ?_
          by_cases hv : g v = a <;> simp [hu, hv]
        · simp [hu]
      rw [e3, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases huS : u ∈ S
      · have hu := hSa u huS
        by_cases hvS : v ∈ S
        · have hv := hSa v hvS
          simp [huS, hvS, hu, hv]
        · by_cases hv : g v = a
          · simp [huS, hvS, hu, hv, hab]
          · have := hc (g v) hv (hg v)
            simp [huS, hvS, hu, hv, this]
      · by_cases hvS : v ∈ S
        · have hv := hSa v hvS
          have : b < g u ↔ a < g u := by
            by_cases hu : g u = a
            · rw [hu]; simp [hab.le]
            · have h3 := hc (g u) hu (hg u)
              have h4 := hg u
              constructor
              · intro h; exact hab.trans h
              · intro h
                rcases lt_trichotomy (g u) b with h' | h' | h'
                · exact absurd (h3.2 h') (not_lt.2 h.le)
                · exact absurd h' h4
                · exact h'
          simp [huS, hvS, hv, this]
        · simp [huS, hvS]
    rw [e1, e2]; ring
  rw [main, main]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hg : ∀ u, g u ≠ b := by simpa using hg
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun u hu => ?_
    have : ¬ g u = a := by simpa using hu
    simp [Equiv.swap_apply_of_ne_of_ne this (hg u)]
  · simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact P2_symm κ hκ wt q h1 h2 _ _ rfl _ _

lemma WF_perm {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (κ : ι → ℕ) (hκ : Function.Injective κ) (wt : ι → ι → R) (q : R)
    (h1 : ∀ u v, ¬ κ u < κ v → wt u v = 1)
    (h2 : ∀ u v w, κ u < κ v → κ v < κ w → wt u w ≠ 1 → wt u v = q ∧ wt v w = q)
    {k : ℕ} (σ : Equiv.Perm (Fin (k+1))) : ∀ (x : Fin (k+1) → R), WF wt (x ∘ σ) = WF wt x := by
  have h : σ ∈ Submonoid.closure (Set.range fun i : Fin k => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction h using Submonoid.closure_induction with
  | mem s hs =>
    obtain ⟨i, rfl⟩ := hs
    intro x
    refine WF_swap κ hκ wt q h1 h2 x _ _ (Fin.castSucc_lt_succ) ?_
    intro c hc1 hc2
    have e1 := Fin.val_ne_of_ne hc1
    have e2 := Fin.val_ne_of_ne hc2
    rw [Fin.lt_def, Fin.lt_def]
    rw [Fin.val_castSucc] at e1 ⊢
    rw [Fin.val_succ] at e2 ⊢
    omega
  | one => intro x; rfl
  | mul s t _ _ hs ht =>
    intro x
    have : x ∘ ⇑(s * t) = (x ∘ s) ∘ t := rfl
    rw [this, ht, hs]


lemma alt_rec {R : Type*} [CommRing R] (m : ℕ) (x : Fin (m+1) → R) (α : Fin (m+1) → ℕ) (hα : StrictMono α) :
    (Matrix.of fun i j => x i ^ α j).det =
      (∏ i : Fin m, (x i.castSucc - x (Fin.last m))) *
      ∑ β ∈ Fintype.piFinset (fun j : Fin m => Finset.Ico (α j.castSucc) (α j.succ)),
        (x (Fin.last m)) ^ (α 0 + ∑ j : Fin m, (α j.succ - 1 - β j)) *
          (Matrix.of fun (i j : Fin m) => x i.castSucc ^ β j).det * (-1) ^ m := by
  set y := x (Fin.last m) with hy
  let B : Matrix (Fin (m+1)) (Fin (m+1)) R := Matrix.of fun i j =>
    Fin.cases (x i ^ α 0) (fun j : Fin m => (∑ b ∈ Finset.Ico (α j.castSucc) (α j.succ), x i ^ b * y ^ (α j.succ - 1 - b)) * (x i - y)) j
  have h1 : (Matrix.of fun i j => x i ^ α j).det = B.det := by
    refine Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun j : Fin m => y ^ (α j.succ - α j.castSucc)) ?_ ?_
    · intro i; simp [B]
    · intro i j
      have := (Commute.all (x i) y).geom_sum₂_Ico_mul (hα (Fin.castSucc_lt_succ (i := j))).le
      simp only [B, Matrix.of_apply, Fin.cases_succ]
      rw [this]; ring
  rw [h1, Matrix.det_succ_row B (Fin.last m), Finset.sum_eq_single 0]
  · have h2 : B (Fin.last m) 0 = y ^ α 0 := by simp [B, hy]
    have h3 : (B.submatrix (Fin.last m).succAbove (Fin.succAbove 0)) = Matrix.of fun i j => (x i.castSucc - y) * (Matrix.of fun (i j : Fin m) => ∑ b ∈ Finset.Ico (α j.castSucc) (α j.succ), x i.castSucc ^ b * y ^ (α j.succ - 1 - b)) i j := by
      ext i j
      simp [B]; ring
    rw [h2, h3, Matrix.det_mul_column]
    have h4 : (Matrix.of fun (i j : Fin m) => ∑ b ∈ Finset.Ico (α j.castSucc) (α j.succ), x i.castSucc ^ b * y ^ (α j.succ - 1 - b)).det
        = ∑ β ∈ Fintype.piFinset (fun j : Fin m => Finset.Ico (α j.castSucc) (α j.succ)), y ^ (∑ j : Fin m, (α j.succ - 1 - β j)) * (Matrix.of fun (i j : Fin m) => x i.castSucc ^ β j).det := by
      rw [← Matrix.det_transpose]
      have := (Matrix.detRowAlternating (R := R) (n := Fin m)).toMultilinearMap.map_sum_finset
        (fun j b => fun i : Fin m => x i.castSucc ^ b * y ^ (α j.succ - 1 - b)) (fun j : Fin m => Finset.Ico (α j.castSucc) (α j.succ))
      have e : (Matrix.of fun (i j : Fin m) => ∑ b ∈ Finset.Ico (α j.castSucc) (α j.succ), x i.castSucc ^ b * y ^ (α j.succ - 1 - b)).transpose
        = (fun j => ∑ b ∈ Finset.Ico (α j.castSucc) (α j.succ), fun i : Fin m => x i.castSucc ^ b * y ^ (α j.succ - 1 - b)) := by
        ext j i; simp
      rw [e]
      refine this.trans (Finset.sum_congr rfl fun β _ => ?_)
      rw [← Finset.prod_pow_eq_pow_sum, ← Matrix.det_transpose, ← Matrix.det_mul_column]
      change Matrix.det _ = _
      congr 1
      ext j i
      simp [Matrix.transpose, mul_comm]
    rw [h4]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp [pow_add]
    ring
  · intro j _ hj
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
    simp [B, hy]
  · simp


/-- extend a row-length function by zero -/
def ex {n : ℕ} (l : Fin n → ℕ) (i : ℕ) : ℕ := if h : i < n then l ⟨i, h⟩ else 0

/-- semistandard fillings of the diagram `l` with values `< m`, extended by zero -/
def SS {n : ℕ} (m : ℕ) (l : Fin n → ℕ) : Finset (Fin n × Fin n → ℕ) :=
  (Fintype.piFinset (fun u : Fin n × Fin n => if u.2.val < l u.1 then Finset.range m else {0})).filter
    (fun f => (∀ i c c' : Fin n, c < c' → c'.val < l i → f (i, c) ≤ f (i, c')) ∧
      (∀ i i' c : Fin n, i < i' → c.val < l i' → f (i, c) < f (i', c)))

/-- horizontal strips -/
def HS {n : ℕ} (l : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun i : Fin n => Finset.Icc (ex l (i.val+1)) (l i))

def extF {n : ℕ} (m : ℕ) (l μ : Fin n → ℕ) (g : Fin n × Fin n → ℕ) (u : Fin n × Fin n) : ℕ :=
  if u.2.val < μ u.1 then g u else if u.2.val < l u.1 then m else 0

lemma mem_SS {n m : ℕ} {l : Fin n → ℕ} {f : Fin n × Fin n → ℕ} : f ∈ SS m l ↔
    (∀ i c : Fin n, c.val < l i → f (i, c) < m) ∧ (∀ i c : Fin n, ¬ c.val < l i → f (i, c) = 0) ∧
    (∀ i c c' : Fin n, c < c' → c'.val < l i → f (i, c) ≤ f (i, c')) ∧
      (∀ i i' c : Fin n, i < i' → c.val < l i' → f (i, c) < f (i', c)) := by
  unfold SS
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h, h1, h2⟩
    refine ⟨fun i c hc => ?_, fun i c hc => ?_, h1, h2⟩
    · have := h (i, c); simpa [hc] using this
    · have := h (i, c); simpa [hc] using this
  · rintro ⟨h, h', h1, h2⟩
    refine ⟨fun ⟨i, c⟩ => ?_, h1, h2⟩
    by_cases hc : c.val < l i
    · simpa [hc] using h i c hc
    · simpa [hc] using h' i c hc

lemma mem_HS {n : ℕ} {l μ : Fin n → ℕ} : μ ∈ HS l ↔ ∀ i, ex l (i.val+1) ≤ μ i ∧ μ i ≤ l i := by
  simp [HS, Fintype.mem_piFinset]

lemma ex_le {n : ℕ} {l : Fin n → ℕ} (hl : Antitone l) {i j : Fin n} (h : i < j) : l j ≤ ex l (i.val+1) := by
  have h1 : i.val + 1 < n := by have := j.2; have : i.val < j.val := h; omega
  rw [ex, dif_pos h1]
  exact hl (show i.val + 1 ≤ j.val from h)

lemma HS_anti {n : ℕ} {l μ : Fin n → ℕ} (hl : Antitone l) (h : μ ∈ HS l) : Antitone μ := by
  rw [mem_HS] at h
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  · exact (h j).2.trans ((ex_le hl hij).trans (h i).1)

lemma branch {n : ℕ} {M : Type*} [AddCommMonoid M] (m : ℕ) (l : Fin n → ℕ) (hl : Antitone l) (hn : ∀ i, l i ≤ n)
    (Φ : (Fin n × Fin n → ℕ) → M) :
    ∑ f ∈ SS (m+1) l, Φ f = ∑ μ ∈ HS l, ∑ g ∈ SS m μ, Φ (extF m l μ g) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun (p : (_ : Fin n → ℕ) × (Fin n × Fin n → ℕ)) _ => extF m l p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨μ, g⟩ h
    rw [Finset.mem_sigma] at h
    obtain ⟨h1, h2⟩ := h
    have hμ := HS_anti hl h1
    simp only at h1 h2 ⊢
    rw [mem_HS] at h1
    rw [mem_SS] at h2 ⊢
    obtain ⟨a1, a2, a3, a4⟩ := h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i c hc
      simp only [extF]
      split_ifs with h
      · have := a1 i c h; omega
      · omega
    · intro i c hc
      have := (h1 i).2
      simp only [extF]
      rw [if_neg (by omega), if_neg hc]
    · intro i c c' hcc hc
      have hcc' : c.val < c'.val := hcc
      simp only [extF]
      by_cases h : c'.val < μ i
      · rw [if_pos h, if_pos (by omega)]; exact a3 i c c' hcc h
      · rw [if_neg h, if_pos hc]
        split_ifs with h'
        · exact (a1 i c h').le
        · exact le_rfl
        · omega
    · intro i i' c hii hc
      have e1 := (ex_le hl hii).trans (h1 i).1
      have hci : c.val < μ i := by omega
      simp only [extF]
      rw [if_pos hci]
      by_cases h : c.val < μ i'
      · rw [if_pos h]; exact a4 i i' c hii h
      · rw [if_neg h, if_pos hc]; exact a1 i c hci
  · rintro ⟨μ, g⟩ h ⟨μ', g'⟩ h' he
    rw [Finset.mem_sigma] at h h'
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h1', h2'⟩ := h'
    simp only at h1 h2 h1' h2' he
    rw [mem_HS] at h1 h1'
    rw [mem_SS] at h2 h2'
    have key : ∀ i c : Fin n, c.val < μ i ↔ c.val < μ' i := by
      intro i c
      have e := congrFun he (i, c)
      simp only [extF] at e
      have b1 := h1 i
      have b2 := h1' i
      constructor
      · intro hc
        by_contra hc'
        rw [if_pos hc, if_neg hc', if_pos (by omega)] at e
        have := h2.1 i c hc; omega
      · intro hc
        by_contra hc'
        rw [if_neg hc', if_pos hc, if_pos (by omega)] at e
        have := h2'.1 i c hc; omega
    have hμ : μ = μ' := by
      funext i
      have b1 := h1 i
      have b2 := h1' i
      have b3 := hn i
      rcases lt_trichotomy (μ i) (μ' i) with h | h | h
      · have := (key i ⟨μ i, by omega⟩).2 h; simp at this
      · exact h
      · have := (key i ⟨μ' i, by omega⟩).1 h; simp at this
    subst hμ
    have : g = g' := by
      funext ⟨i, c⟩
      by_cases hc : c.val < μ i
      · have e := congrFun he (i, c)
        simpa only [extF, if_pos hc] using e
      · rw [h2.2.1 i c hc, h2'.2.1 i c hc]
    rw [this]
  · intro f hf
    rw [mem_SS] at hf
    obtain ⟨a1, a2, a3, a4⟩ := hf
    have hex : ∀ i : Fin n, ∃ k ≤ l i, ∀ c : Fin n, c.val < l i → (c.val < k ↔ f (i, c) < m) := by
      intro i
      have : ∀ k ≤ l i, ∃ k' ≤ k, ∀ c : Fin n, c.val < k → (c.val < k' ↔ f (i, c) < m) := by
        intro k
        induction k with
        | zero => intro _; exact ⟨0, le_rfl, fun c hc => by omega⟩
        | succ k ih =>
          intro hk
          obtain ⟨k', hk', h⟩ := ih (by omega)
          have hkn : k < n := by have := hn i; omega
          by_cases hf : f (i, ⟨k, hkn⟩) < m
          · refine ⟨k+1, le_rfl, fun c hc => ⟨fun _ => ?_, fun _ => hc⟩⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h' | h'
            · exact (a3 i c ⟨k, hkn⟩ h' (by simp; omega)).trans_lt hf
            · have : c = ⟨k, hkn⟩ := Fin.ext h'
              rw [this]; exact hf
          · refine ⟨k', by omega, fun c hc => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h' | h'
            · exact h c h'
            · have : c = ⟨k, hkn⟩ := Fin.ext h'
              rw [this]; simp only [hf, iff_false]; omega
      exact this (l i) le_rfl
    choose μ hμ1 hμ2 using hex
    have hHS : μ ∈ HS l := by
      rw [mem_HS]
      intro i
      refine ⟨?_, hμ1 i⟩
      by_contra hlt
      push Not at hlt
      have hi : i.val + 1 < n := by
        by_contra h
        rw [ex, dif_neg h] at hlt; omega
      rw [ex, dif_pos hi] at hlt
      have b1 := hl (show i ≤ ⟨i.val+1, hi⟩ from Nat.le_succ _)
      have b2 := hn i
      have hc : μ i < n := by omega
      have c1 := (hμ2 i ⟨μ i, hc⟩ (by simp; omega)).not.1 (by simp)
      have c2 := a4 i ⟨i.val+1, hi⟩ ⟨μ i, hc⟩ (Nat.lt_succ_self _) hlt
      have c3 := a1 ⟨i.val+1, hi⟩ ⟨μ i, hc⟩ hlt
      omega
    refine ⟨⟨μ, fun u => if u.2.val < μ u.1 then f u else 0⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      refine ⟨hHS, ?_⟩
      have hanti := HS_anti hl hHS
      simp only
      rw [mem_SS]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i c hc
        have := hμ1 i
        simp only [if_pos hc]
        exact (hμ2 i c (by omega)).1 hc
      · intro i c hc; simp only [if_neg hc]
      · intro i c c' h hc
        have := hμ1 i
        have h' : c.val < c'.val := h
        simp only [if_pos hc]
        rw [if_pos (by omega)]
        exact a3 i c c' h (by omega)
      · intro i i' c h hc
        have := hμ1 i'
        have h' := hanti h.le
        simp only [if_pos hc]
        rw [if_pos (by omega)]
        exact a4 i i' c h (by omega)
    · funext ⟨i, c⟩
      simp only [extF]
      have := hμ1 i
      by_cases hc : c.val < l i
      · by_cases hc' : c.val < μ i
        · simp [hc']
        · rw [if_neg hc', if_pos hc]
          have := (hμ2 i c hc).not.1 hc'
          have := a1 i c hc
          omega
      · rw [if_neg (by omega), if_neg hc, a2 i c hc]


noncomputable def Wd {n : ℕ} {R : Type*} [CommRing R] (m : ℕ) (l : Fin n → ℕ) (x : ℕ → R) : R :=
  ∑ f ∈ SS m l, ∏ u : Fin n × Fin n, if u.2.val < l u.1 then x (f u) else 1

def al {n : ℕ} (m : ℕ) (l : Fin n → ℕ) (j : Fin m) : ℕ := ex l (m - 1 - j.val) + j.val

lemma ex_anti {n : ℕ} {l : Fin n → ℕ} (hl : Antitone l) : Antitone (ex l) := by
  intro i j hij
  unfold ex
  split_ifs with h1 h2
  · exact hl hij
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

lemma ex_val {n : ℕ} (l : Fin n → ℕ) (i : Fin n) : ex l i.val = l i := by simp [ex]

lemma ex_ge {n : ℕ} (l : Fin n → ℕ) (i : ℕ) (h : n ≤ i) : ex l i = 0 := by simp [ex, h]

lemma HS_ex {n : ℕ} {l μ : Fin n → ℕ} (h : μ ∈ HS l) (i : ℕ) : ex l (i+1) ≤ ex μ i ∧ ex μ i ≤ ex l i := by
  rw [mem_HS] at h
  by_cases hi : i < n
  · have := h ⟨i, hi⟩
    simpa [ex, hi] using this
  · simp [ex_ge l i (by omega), ex_ge μ i (by omega), ex_ge l (i+1) (by omega)]

lemma al_strict {n : ℕ} (m : ℕ) {l : Fin n → ℕ} (hl : Antitone l) : StrictMono (al m l) := by
  intro i j hij
  have h : i.val < j.val := hij
  have := ex_anti hl (show m - 1 - j.val ≤ m - 1 - i.val by omega)
  simp only [al]; omega

lemma prod_strip {R : Type*} [CommRing R] (n a b : ℕ) (hb : b ≤ n) (y : R) :
    (∏ c : Fin n, if a ≤ c.val ∧ c.val < b then y else 1) = y ^ (b - a) := by
  rw [Finset.prod_range (fun c => if a ≤ c ∧ c < b then y else 1) |>.symm, ← Finset.prod_filter, Finset.prod_const]
  congr 1
  have : (Finset.range n).filter (fun c => a ≤ c ∧ c < b) = Finset.Ico a b := by
    ext c; simp; omega
  rw [this]; simp

lemma Wd_succ {n : ℕ} {R : Type*} [CommRing R] (m : ℕ) (l : Fin n → ℕ) (hl : Antitone l) (hn : ∀ i, l i ≤ n) (x : ℕ → R) :
    Wd (m+1) l x = ∑ μ ∈ HS l, x m ^ (∑ i, (l i - μ i)) * Wd m μ x := by
  rw [Wd, branch m l hl hn]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [Wd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  have : ∀ i, x m ^ (l i - μ i) = ∏ c : Fin n, if μ i ≤ c.val ∧ c.val < l i then x m else 1 :=
    fun i => (prod_strip n _ _ (hn i) _).symm
  simp only [this]
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  have := (mem_HS.1 hμ i).2
  simp only [extF]
  by_cases h1 : c.val < μ i
  · rw [if_pos (by omega), if_pos h1, if_neg (by omega), if_pos h1, one_mul]
  · by_cases h2 : c.val < l i
    · rw [if_pos h2, if_neg h1, if_pos h2, if_pos (by omega), if_neg h1, mul_one]
    · rw [if_neg h2, if_neg (by omega), if_neg h1, mul_one]

lemma Wd_long {n : ℕ} {R : Type*} [CommRing R] (m : ℕ) (l : Fin n → ℕ) (hl : Antitone l) (hm : ex l m ≠ 0) (x : ℕ → R) :
    Wd m l x = 0 := by
  have hmn : m < n := by
    by_contra h; exact hm (ex_ge l m (by omega))
  have : SS m l = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro f hf
    rw [mem_SS] at hf
    obtain ⟨a1, a2, a3, a4⟩ := hf
    have h0 : 0 < n := by omega
    have : ∀ i (hi : i ≤ m), i ≤ f (⟨i, by omega⟩, ⟨0, h0⟩) := by
      intro i
      induction i with
      | zero => intro _; exact Nat.zero_le _
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := a4 ⟨i, by omega⟩ ⟨i+1, by omega⟩ ⟨0, h0⟩ (Nat.lt_succ_self _) (by
          have := ex_anti hl hi
          have e := ex_val l ⟨i+1, by omega⟩
          simp only at e ⊢
          omega)
        omega
    have h1 := this m le_rfl
    have h2 := a1 ⟨m, hmn⟩ ⟨0, h0⟩ (by
      have e := ex_val l ⟨m, hmn⟩
      simp only at e ⊢
      omega)
    omega
  rw [Wd, this, Finset.sum_empty]

lemma sum_ex {n : ℕ} (l μ : Fin n → ℕ) (k : ℕ) (hk : ex l k = 0) (hl : Antitone l) :
    ∑ i ∈ Finset.range k, (ex l i - ex μ i) = ∑ i : Fin n, (l i - μ i) := by
  have e : ∑ i : Fin n, (l i - μ i) = ∑ i ∈ Finset.range n, (ex l i - ex μ i) := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [ex_val, ex_val]
  rw [e]
  have h1 : ∑ i ∈ Finset.range k, (ex l i - ex μ i) = ∑ i ∈ Finset.range (n+k), (ex l i - ex μ i) := by
    refine Finset.sum_subset (by simp) fun i _ hi => ?_
    have := ex_anti hl (show k ≤ i by simpa using hi)
    omega
  have h2 : ∑ i ∈ Finset.range n, (ex l i - ex μ i) = ∑ i ∈ Finset.range (n+k), (ex l i - ex μ i) := by
    refine Finset.sum_subset (by simp) fun i _ hi => ?_
    rw [ex_ge l i (by simpa using hi)]; omega
  rw [h1, h2]

lemma Wd_alt {n : ℕ} (hn0 : 0 < n) {R : Type*} [CommRing R] (x : ℕ → R) (m : ℕ) : ∀ (l : Fin n → ℕ), Antitone l → (∀ i, l i ≤ n) → ex l m = 0 →
    Wd m l x * (Matrix.of fun i j : Fin m => x i.val ^ j.val).det = (Matrix.of fun i j : Fin m => x i.val ^ al m l j).det := by
  induction m with
  | zero =>
    intro l hl hn h0
    have hz : ∀ i, l i = 0 := fun i => by
      have := ex_anti hl (Nat.zero_le i.val); rw [ex_val] at this; omega
    have : SS 0 l = {fun _ => 0} := by
      ext f
      rw [mem_SS, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h, _⟩
        funext ⟨i, c⟩; exact h i c (by rw [hz]; omega)
      · rintro rfl
        simp [hz]
    simp [Wd, this, hz]
  | succ m ih =>
    intro l hl hn h0
    have r1 := alt_rec m (fun i : Fin (m+1) => x i.val) (fun j => j.val) (fun _ _ h => h)
    have r2 := alt_rec m (fun i : Fin (m+1) => x i.val) (al (m+1) l) (al_strict _ hl)
    have s1 : (Fintype.piFinset (fun j : Fin m => Finset.Ico (j.castSucc.val) (j.succ.val))) = {fun j => j.val} := by
      ext β
      simp only [Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_singleton, Fin.val_castSucc, Fin.val_succ]
      constructor
      · intro h; funext j; have := h j; omega
      · rintro rfl j; dsimp only; omega
    rw [s1, Finset.sum_singleton] at r1
    rw [r1, r2, Wd_succ m l hl hn]
    simp only [Fin.val_last, Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
    have s2 : (∑ j : Fin m, (j.val + 1 - 1 - j.val)) = 0 := Finset.sum_eq_zero fun j _ => by omega
    rw [s2, pow_zero, one_mul, mul_left_comm, Finset.sum_mul]
    congr 1
    have s3 : ∀ μ ∈ HS l, (x m ^ (∑ i, (l i - μ i)) * Wd m μ x) * ((Matrix.of fun i j : Fin m => x i.val ^ j.val).det * (-1)^m)
        = if ex μ m = 0 then x m ^ (∑ i, (l i - μ i)) * (Matrix.of fun i j : Fin m => x i.val ^ al m μ j).det * (-1)^m else 0 := by
      intro μ hμ
      have hμa := HS_anti hl hμ
      split_ifs with h
      · rw [← ih μ hμa (fun i => ((mem_HS.1 hμ i).2).trans (hn i)) h]; ring
      · rw [Wd_long m μ hμa h]; ring
    rw [Finset.sum_congr rfl s3, ← Finset.sum_filter]
    refine Finset.sum_bij (fun μ _ => al m μ) ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [Finset.mem_filter] at hμ
      rw [Fintype.mem_piFinset]
      intro j
      have := HS_ex hμ.1 (m - 1 - j.val)
      have hj := j.2
      simp only [al, Finset.mem_Ico, Fin.val_castSucc, Fin.val_succ]
      rw [show m + 1 - 1 - j.val = m - 1 - j.val + 1 by omega, show m + 1 - 1 - (j.val + 1) = m - 1 - j.val by omega]
      omega
    · intro μ hμ μ' hμ' he
      rw [Finset.mem_filter] at hμ hμ'
      funext i
      by_cases hi : i.val < m
      · have := congrFun he ⟨m - 1 - i.val, by omega⟩
        simp only [al] at this
        rw [show m - 1 - (m - 1 - i.val) = i.val by omega, ex_val, ex_val] at this
        omega
      · have e1 := ex_anti (HS_anti hl hμ.1) (show m ≤ i.val by omega)
        have e2 := ex_anti (HS_anti hl hμ'.1) (show m ≤ i.val by omega)
        rw [ex_val] at e1 e2
        omega
    · intro β hβ
      rw [Fintype.mem_piFinset] at hβ
      have hβ' : ∀ j : Fin m, ex l (m - 1 - j.val + 1) + j.val ≤ β j ∧ β j ≤ ex l (m - 1 - j.val) + j.val := by
        intro j
        have := hβ j
        have hj := j.2
        simp only [al, Finset.mem_Ico, Fin.val_castSucc, Fin.val_succ] at this
        rw [show m + 1 - 1 - j.val = m - 1 - j.val + 1 by omega, show m + 1 - 1 - (j.val + 1) = m - 1 - j.val by omega] at this
        omega
      let μ : Fin n → ℕ := fun i => if h : i.val < m then β ⟨m - 1 - i.val, by omega⟩ - (m - 1 - i.val) else 0
      have hμ : μ ∈ HS l := by
        rw [mem_HS]
        intro i
        by_cases hi : i.val < m
        · have := hβ' ⟨m - 1 - i.val, by omega⟩
          simp only [show m - 1 - (m - 1 - i.val) = i.val by omega, ex_val] at this
          simp only [μ, dif_pos hi]
          omega
        · have := ex_anti hl (show m + 1 ≤ i.val + 1 by omega)
          simp only [μ, dif_neg hi]
          omega
      refine ⟨μ, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨hμ, ?_⟩
        by_cases h : m < n
        · simp [ex, h, μ]
        · exact ex_ge _ _ (by omega)
      · funext j
        have hj := j.2
        have := hβ' j
        by_cases h : m - 1 - j.val < n
        · have e : ex μ (m - 1 - j.val) = β j - j.val := by
            rw [ex, dif_pos h]
            simp only [μ]
            rw [dif_pos (by omega)]
            have : (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin m) = j := Fin.ext (by simp; omega)
            rw [this]; congr 1; omega
          simp only [al, e]; omega
        · rw [ex_ge l _ (by omega), ex_ge l _ (by omega)] at this
          simp only [al, ex_ge μ _ (show n ≤ m - 1 - j.val by omega)]
          omega
    · intro μ hμ
      rw [Finset.mem_filter] at hμ
      congr 3
      have e1 := sum_ex l μ (m+1) h0 hl
      rw [← e1, Finset.sum_range_succ, hμ.2, ← Finset.sum_range_reflect, Finset.sum_range]
      simp only [al, Fin.val_zero, Fin.val_succ]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := j.2
      rw [show m + 1 - 1 - (j.val + 1) = m - 1 - j.val by omega]
      omega


def AS {m : ℕ} (F : MvPolynomial (Fin m) ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin m), MvPolynomial.rename σ F = MvPolynomial.C (((Equiv.Perm.sign σ : ℤ)) : ℝ) * F

noncomputable def fs {m : ℕ} (d : Fin m → ℕ) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm d

@[simp] lemma fs_apply {m : ℕ} (d : Fin m → ℕ) (i : Fin m) : fs d i = d i := rfl

lemma fs_map {m : ℕ} (d : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) : (fs d).mapDomain σ = fs (d ∘ σ.symm) := by
  ext i; rw [Finsupp.mapDomain_equiv_apply]; rfl

noncomputable def ALT {m : ℕ} (α : Fin m → ℕ) : MvPolynomial (Fin m) ℝ :=
  (Matrix.of fun i j => (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) ^ α j).det

lemma AS_coeff {m : ℕ} {F : MvPolynomial (Fin m) ℝ} (hF : AS F) (d : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    F.coeff (fs d) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * F.coeff (fs (d ∘ σ.symm)) := by
  rw [← fs_map, ← MvPolynomial.coeff_C_mul, ← hF σ, MvPolynomial.coeff_rename_mapDomain _ σ.injective]

lemma AS_rep {m : ℕ} {F : MvPolynomial (Fin m) ℝ} (hF : AS F) (d : Fin m → ℕ) (i j : Fin m) (hij : i ≠ j) (hd : d i = d j) :
    F.coeff (fs d) = 0 := by
  have h := AS_coeff hF d (Equiv.swap i j)
  have e : d ∘ (Equiv.swap i j).symm = d := by
    funext k
    simp only [Equiv.symm_swap, Function.comp]
    by_cases h1 : k = i
    · subst h1; simp [hd]
    · by_cases h2 : k = j
      · subst h2; simp [hd]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [e, Equiv.Perm.sign_swap hij] at h
  push_cast at h
  linarith

lemma AS_zero {m : ℕ} {F : MvPolynomial (Fin m) ℝ} (hF : AS F) (h : ∀ d : Fin m → ℕ, StrictMono d → F.coeff (fs d) = 0) : F = 0 := by
  ext d
  obtain ⟨d, rfl⟩ : ∃ d', fs d' = d := ⟨d, by ext i; rfl⟩
  rw [MvPolynomial.coeff_zero]
  by_cases hd : Function.Injective d
  · have hs : StrictMono (d ∘ Tuple.sort d) :=
      (Tuple.monotone_sort d).strictMono_of_injective (hd.comp (Tuple.sort d).injective)
    rw [AS_coeff hF d (Tuple.sort d).symm]
    simp only [Equiv.symm_symm]
    rw [h _ hs, mul_zero]
  · simp only [Function.Injective, not_forall] at hd
    obtain ⟨i, j, h1, h2⟩ := hd
    exact AS_rep hF d i j h2 h1

lemma AS_ALT {m : ℕ} (α : Fin m → ℕ) : AS (ALT α) := by
  intro σ
  have h := Matrix.det_permute σ (Matrix.of fun i j => (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) ^ α j)
  rw [ALT, AlgHom.map_det]
  have e : (MvPolynomial.rename σ).mapMatrix (Matrix.of fun i j => (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) ^ α j)
    = (Matrix.of fun i j => (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) ^ α j).submatrix σ id := by
    ext i j : 2; simp
  rw [e, h]; simp

lemma ALT_expand {m : ℕ} (α : Fin m → ℕ) : ALT α = ∑ σ : Equiv.Perm (Fin m),
    MvPolynomial.monomial (fs (α ∘ σ.symm)) (((Equiv.Perm.sign σ : ℤ)) : ℝ) := by
  rw [ALT, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  congr 1
  rw [← Equiv.prod_comp σ (fun i => (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) ^ (fs (α ∘ σ.symm)) i)]
  simp

lemma ALT_coeff {m : ℕ} (α d : Fin m → ℕ) (hα : StrictMono α) (hd : StrictMono d) :
    (ALT α).coeff (fs d) = if α = d then 1 else 0 := by
  rw [ALT_expand, MvPolynomial.coeff_sum]
  have key : ∀ σ : Equiv.Perm (Fin m), fs (α ∘ σ.symm) = fs d → σ = 1 ∧ α = d := by
    intro σ h
    have h' : α ∘ σ.symm = d := Finsupp.equivFunOnFinite.symm.injective h
    have e : α = d := by
      refine (StrictMono.range_inj hα hd).1 ?_
      rw [← h', σ.symm.surjective.range_comp]
    refine ⟨?_, e⟩
    ext i
    have := congrFun h' (σ i)
    simp only [Function.comp, Equiv.symm_apply_apply] at this
    rw [← e] at this
    have := hα.injective this
    rw [← this]; rfl
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single 1]
    · rw [MvPolynomial.coeff_monomial, if_pos (by congr 1)]; simp
    · intro σ _ hσ
      rw [MvPolynomial.coeff_monomial, if_neg fun h => hσ (key σ h).1]
    · simp
  · refine Finset.sum_eq_zero fun σ _ => ?_
    rw [MvPolynomial.coeff_monomial, if_neg fun h' => h (key σ h').2]


def sh {n : ℕ} (shape : Shape n) (i : Fin n) : ℕ := (shape i).val

def io {n m : ℕ} {shape : Shape n} (f : Cell shape → Fin m) (u : Fin n × Fin n) : ℕ :=
  if h : u.2.val < (shape u.1).val then (f ⟨u, h⟩).val else 0

lemma io_cell {n m : ℕ} {shape : Shape n} (f : Cell shape → Fin m) (u : Cell shape) : io f u.val = (f u).val := by
  have : u.val.2.val < (shape u.val.1).val := u.2
  simp [io, this]

open Classical in
lemma bridge {n m : ℕ} (shape : Shape n) (hs : Antitone (sh shape)) {M : Type*} [AddCommMonoid M] (Φ : (Fin n × Fin n → ℕ) → M) :
    ∑ f ∈ (Finset.univ : Finset (Cell shape → Fin m)).filter (fun f => Semistandard f), Φ (io f) = ∑ g ∈ SS m (sh shape), Φ g := by
  refine Finset.sum_bij (fun f _ => io f) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro f hf
    have hf : Semistandard f := by simpa using hf
    obtain ⟨h1, h2⟩ := hf
    rw [mem_SS]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i c hc
      have := io_cell f ⟨(i, c), hc⟩
      try simp only at this
      rw [this]; exact (f _).2
    · intro i c hc
      exact dif_neg hc
    · intro i c c' hcc hc
      have hc0 : c.val < (shape i).val := lt_trans hcc hc
      have e1 := io_cell f ⟨(i, c), hc0⟩
      have e2 := io_cell f ⟨(i, c'), hc⟩
      simp only at e1 e2
      rw [e1, e2]
      exact h1 _ _ rfl hcc
    · intro i i' c hii hc
      by_cases hc0 : c.val < (shape i).val
      · have e1 := io_cell f ⟨(i, c), hc0⟩
        have e2 := io_cell f ⟨(i', c), hc⟩
        simp only at e1 e2
        rw [e1, e2]
        exact h2 _ _ rfl hii
      · exact absurd (lt_of_lt_of_le hc (hs hii.le)) hc0
  · intro f _ f' _ he
    funext u
    have := congrFun he u.val
    try simp only at this
    rw [io_cell, io_cell] at this
    exact Fin.ext this
  · intro g hg
    rw [mem_SS] at hg
    obtain ⟨a1, a2, a3, a4⟩ := hg
    refine ⟨fun u => ⟨g u.val, a1 u.val.1 u.val.2 u.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, c⟩, hu⟩ ⟨⟨i', c'⟩, hv⟩ h1 h2
        have h1 : i = i' := Fin.ext h1
        subst h1
        exact a3 i c c' h2 hv
      · rintro ⟨⟨i, c⟩, hu⟩ ⟨⟨i', c'⟩, hv⟩ h1 h2
        have h1 : c = c' := Fin.ext h1
        subst h1
        exact a4 i i' c h2 hv
    · funext ⟨i, c⟩
      by_cases h : c.val < (shape i).val
      · simp [io, h]
      · simp only [io, h, dif_neg, not_false_eq_true]
        exact (a2 i c h).symm

def VP {n : ℕ} (k : ℕ) (l : Fin n → ℕ) (f : Fin n × Fin n → ℕ) : Prop :=
  (∀ v < k, (Finset.univ.filter (fun u : Fin n × Fin n => u.2.val < l u.1 ∧ f u = v)).card = 1) ∧
  ∃ i0 i1 : Fin n, i0.val = 0 ∧ i1.val = 1 ∧ 0 < l i0 ∧ 0 < l i1 ∧ f (i0, i0) = 0 ∧ f (i1, i0) = 1

open Classical in
noncomputable def Vc {n : ℕ} (k : ℕ) (l : Fin n → ℕ) : ℕ := ∑ f ∈ SS k l, if VP k l f then 1 else 0

lemma vt_eq {n : ℕ} (shape : Shape n) (hs : Antitone (sh shape)) : verticalTableaux shape = Vc n (sh shape) := by
  classical
  rw [Vc, ← bridge shape hs (m := n), verticalTableaux, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
    ← Set.ncard_coe_finset]
  congr 1
  ext f
  simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
  have h1 : Function.Bijective f ↔ (∀ v < n, (Finset.univ.filter (fun u : Fin n × Fin n => u.2.val < sh shape u.1 ∧ io f u = v)).card = 1) := by
    rw [Function.bijective_iff_existsUnique]
    constructor
    · intro h v hv
      obtain ⟨u, hu, huu⟩ := h ⟨v, hv⟩
      rw [Finset.card_eq_one]
      refine ⟨u.val, ?_⟩
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        have := io_cell f ⟨w, h1⟩
        try simp only at this
        rw [this] at h2
        have := huu ⟨w, h1⟩ (Fin.ext h2)
        rw [← this]
      · rintro rfl
        exact ⟨u.2, by rw [io_cell, hu]⟩
    · intro h v
      obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (h v.val v.2)
      have hw1 : w ∈ (Finset.univ.filter (fun u : Fin n × Fin n => u.2.val < sh shape u.1 ∧ io f u = v)) := by
        rw [hw]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1
      refine ⟨⟨w, hw1.1⟩, ?_, ?_⟩
      · have := io_cell f ⟨w, hw1.1⟩
        simp only at this ⊢
        exact Fin.ext (this.symm.trans hw1.2)
      · intro y hy
        have : y.val ∈ (Finset.univ.filter (fun u : Fin n × Fin n => u.2.val < sh shape u.1 ∧ io f u = v)) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨y.2, by rw [io_cell, hy]⟩
        rw [hw, Finset.mem_singleton] at this
        exact Subtype.ext this
  rw [VP, ← h1]
  constructor
  · rintro ⟨a, b, ⟨⟨i, c⟩, hu⟩, ⟨⟨i', c'⟩, hv⟩, r1, r2, r3, r4, r5, r6⟩
    simp only [row, col] at r1 r2 r3 r4
    have hc : c = i := Fin.ext (by omega)
    have hc' : c' = i := Fin.ext (by omega)
    subst hc
    subst hc'
    refine ⟨b, a, c', i', r1, r2, ?_, ?_, ?_, ?_⟩
    · have : c'.val < (shape c').val := hu
      simp only [sh]; omega
    · have : c'.val < (shape i').val := hv
      simp only [sh]; omega
    · rw [← r5]; exact io_cell f ⟨(c', c'), hu⟩
    · rw [← r6]; exact io_cell f ⟨(i', c'), hv⟩
  · rintro ⟨b, a, i, i', r1, r2, r3, r4, r5, r6⟩
    simp only [sh] at r3 r4
    have hu : i.val < (shape i).val := by omega
    have hv : i.val < (shape i').val := by omega
    exact ⟨a, b, ⟨(i, i), hu⟩, ⟨(i', i), hv⟩, r1, r2, r1, r1, (io_cell f ⟨(i, i), hu⟩).symm.trans r5, (io_cell f ⟨(i', i), hv⟩).symm.trans r6⟩

lemma card_strip {n : ℕ} (l μ : Fin n → ℕ) (hn : ∀ i, l i ≤ n) :
    (Finset.univ.filter (fun u : Fin n × Fin n => μ u.1 ≤ u.2.val ∧ u.2.val < l u.1)).card = ∑ i, (l i - μ i) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_filter]
  have : (Finset.univ.filter (fun c : Fin n => μ i ≤ c.val ∧ c.val < l i)).map Fin.valEmbedding = Finset.Ico (μ i) (l i) := by
    ext c
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨a, h, rfl⟩; exact h
    · intro h; exact ⟨⟨c, by have := hn i; omega⟩, h, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Nat.card_Ico]

lemma VP_ext {n : ℕ} (m : ℕ) (hm : 2 ≤ m) (l μ : Fin n → ℕ) (hl : Antitone l) (hn : ∀ i, l i ≤ n) (hμ : μ ∈ HS l)
    (g : Fin n × Fin n → ℕ) (hg : g ∈ SS m μ) :
    VP (m+1) l (extF m l μ g) ↔ (∑ i, (l i - μ i) = 1 ∧ VP m μ g) := by
  have h1 := mem_HS.1 hμ
  have h2 := (mem_SS.1 hg).1
  have c1 : (Finset.univ.filter (fun u : Fin n × Fin n => u.2.val < l u.1 ∧ extF m l μ g u = m)) =
      Finset.univ.filter (fun u : Fin n × Fin n => μ u.1 ≤ u.2.val ∧ u.2.val < l u.1) := by
    ext ⟨i, c⟩
    rw [Finset.mem_filter, Finset.mem_filter]
    have ev : extF m l μ g (i,c) = if c.val < μ i then g (i,c) else if c.val < l i then m else 0 := rfl
    simp only [Finset.mem_univ, true_and, ev]
    have := h1 i
    by_cases h : c.val < μ i
    · have := h2 i c h
      simp only [h, if_true]; omega
    · by_cases h' : c.val < l i
      · simp [h, h']; omega
      · simp [h, h']
  have c2 : ∀ v < m, (Finset.univ.filter (fun u : Fin n × Fin n => u.2.val < l u.1 ∧ extF m l μ g u = v)) =
      Finset.univ.filter (fun u : Fin n × Fin n => u.2.val < μ u.1 ∧ g u = v) := by
    intro v hv
    ext ⟨i, c⟩
    rw [Finset.mem_filter, Finset.mem_filter]
    have ev : extF m l μ g (i,c) = if c.val < μ i then g (i,c) else if c.val < l i then m else 0 := rfl
    simp only [Finset.mem_univ, true_and, ev]
    have := h1 i
    by_cases h : c.val < μ i
    · simp only [h, if_true, true_and]; constructor
      · exact fun h => h.2
      · intro h'; exact ⟨by omega, h'⟩
    · by_cases h' : c.val < l i
      · simp [h, h']; omega
      · simp [h, h']
  unfold VP
  constructor
  · rintro ⟨a, i0, i1, b1, b2, b3, b4, b5, b6⟩
    refine ⟨?_, ?_, i0, i1, b1, b2, ?_⟩
    · rw [← card_strip l μ hn, ← c1]; exact a m (by omega)
    · intro v hv; rw [← c2 v hv]; exact a v (by omega)
    · have e1 : i0.val < μ i0 := by
        by_contra h
        simp only [extF, h, if_false] at b5
        rw [if_pos (by omega)] at b5; omega
      have e2 : i0.val < μ i1 := by
        by_contra h
        simp only [extF, h, if_false] at b6
        rw [if_pos (by omega)] at b6; omega
      simp only [extF, e1, e2, if_true] at b5 b6
      exact ⟨by omega, by omega, b5, b6⟩
  · rintro ⟨a, a', i0, i1, b1, b2, b3, b4, b5, b6⟩
    refine ⟨?_, i0, i1, b1, b2, ?_⟩
    · intro v hv
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h | rfl
      · rw [c2 v h]; exact a' v h
      · rw [c1, card_strip l μ hn]; exact a
    · have e1 : i0.val < μ i0 := by omega
      have e2 : i0.val < μ i1 := by omega
      have := h1 i0
      have := h1 i1
      simp only [extF, e1, e2, if_true]
      exact ⟨by omega, by omega, b5, b6⟩

lemma Vc_succ {n : ℕ} (m : ℕ) (hm : 2 ≤ m) (l : Fin n → ℕ) (hl : Antitone l) (hn : ∀ i, l i ≤ n) :
    Vc (m+1) l = ∑ μ ∈ (HS l).filter (fun μ => ∑ i, (l i - μ i) = 1), Vc m μ := by
  classical
  rw [Vc, branch m l hl hn, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  split_ifs with h
  · refine Finset.sum_congr rfl fun g hg => ?_
    simp only [VP_ext m hm l μ hl hn hμ g hg, h, true_and]
  · refine Finset.sum_eq_zero fun g hg => ?_
    simp only [VP_ext m hm l μ hl hn hμ g hg, h, false_and, if_false]


def l11 {n : ℕ} (i : Fin n) : ℕ := if i.val < 2 then 1 else 0

lemma l11_anti {n : ℕ} : Antitone (l11 (n := n)) := by
  intro i j hij
  have : i.val ≤ j.val := hij
  unfold l11
  split_ifs <;> omega

lemma l11_sum {n : ℕ} (hn : 2 ≤ n) : ∑ i : Fin n, l11 i = 2 := by
  unfold l11
  rw [Finset.sum_range (fun i => if i < 2 then 1 else 0) |>.symm, ← Finset.card_filter]
  have : (Finset.range n).filter (fun i => i < 2) = Finset.range 2 := by
    ext i; simp; omega
  rw [this]; simp

lemma al_n {n : ℕ} (l : Fin n → ℕ) (j : Fin n) : al n l j = l (Fin.rev j) + j.val := by
  have hj := j.2
  have : n - 1 - j.val = (Fin.rev j).val := by rw [Fin.val_rev]; omega
  rw [al, this, ex_val]

lemma al_inj {n : ℕ} {l l' : Fin n → ℕ} (h : al n l = al n l') : l = l' := by
  funext i
  have := congrFun h (Fin.rev i)
  rw [al_n, al_n, Fin.rev_rev] at this
  omega

lemma Vc_two_ne {n : ℕ} (hn : 2 ≤ n) (l : Fin n → ℕ) (hs : ∑ i, l i = 2) (h : l ≠ l11) : Vc 2 l = 0 := by
  classical
  refine Finset.sum_eq_zero fun f _ => if_neg ?_
  rintro ⟨_, i0, i1, b1, b2, b3, b4, _⟩
  apply h
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), l11 i ≤ l i := by
    intro i _
    unfold l11
    split_ifs with hi
    · rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
      · rw [show i = i0 from Fin.ext (by omega)]; exact b3
      · rw [show i = i1 from Fin.ext (by omega)]; exact b4
    · exact Nat.zero_le _
  have := (Finset.sum_eq_sum_iff_of_le hle).1 (by rw [l11_sum hn, hs])
  funext i; exact (this i (Finset.mem_univ _)).symm

lemma Vc_two {n : ℕ} (hn : 2 ≤ n) : Vc 2 (l11 (n := n)) = 1 := by
  classical
  let f0 : Fin n × Fin n → ℕ := fun u => if u.2.val < l11 u.1 then u.1.val else 0
  have hl : ∀ i c : Fin n, c.val < l11 i ↔ (i.val < 2 ∧ c.val = 0) := by
    intro i c; unfold l11; split_ifs <;> omega
  have hf0 : ∀ i c : Fin n, f0 (i, c) = if (i.val < 2 ∧ c.val = 0) then i.val else 0 := by
    intro i c; simp only [f0, hl]
  unfold Vc
  rw [Finset.sum_eq_single f0]
  · rw [if_pos]
    refine ⟨?_, ⟨0, by omega⟩, ⟨1, by omega⟩, rfl, rfl, by simp [l11], by simp [l11], by simp [hf0], by simp [hf0]⟩
    intro v hv
    rw [Finset.card_eq_one]
    refine ⟨(⟨v, by omega⟩, ⟨0, by omega⟩), ?_⟩
    ext ⟨i, c⟩
    rw [Finset.mem_filter, hf0]
    simp only [Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, hl]
    constructor
    · rintro ⟨h1, h2⟩
      rw [if_pos h1] at h2
      exact ⟨h2, h1.2⟩
    · rintro ⟨h1, h2⟩
      have : i.val < 2 ∧ c.val = 0 := ⟨by omega, h2⟩
      rw [if_pos this]
      exact ⟨this, h1⟩
  · intro f hf hne
    rw [if_neg]
    rintro ⟨_, i0, i1, b1, b2, b3, b4, b5, b6⟩
    apply hne
    funext ⟨i, c⟩
    rw [hf0]
    split_ifs with h
    · have hc : c = i0 := Fin.ext (by omega)
      subst hc
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with h' | h'
      · rw [show i = c from Fin.ext (by omega)]; omega
      · rw [show i = i1 from Fin.ext (by omega)]; omega
    · exact (mem_SS.1 hf).2.1 i c (by rw [hl]; exact h)
  · intro h
    exfalso; apply h
    rw [mem_SS]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i c hc; rw [hf0, if_pos ((hl i c).1 hc)]; exact ((hl i c).1 hc).1
    · intro i c hc; rw [hf0, if_neg (fun h => hc ((hl i c).2 h))]
    · intro i c c' hcc hc
      have := (hl i c').1 hc
      have h' : c.val < c'.val := hcc
      omega
    · intro i i' c hii hc
      have h1 := (hl i' c).1 hc
      have h' : i.val < i'.val := hii
      rw [hf0, hf0, if_pos h1, if_pos ⟨by omega, h1.2⟩]; exact h'

lemma AS_mul_p1 {m : ℕ} (F : MvPolynomial (Fin m) ℝ) (hF : AS F) (k : ℕ) : AS (F * (∑ i, MvPolynomial.X i) ^ k) := by
  intro σ
  have : (MvPolynomial.rename σ) (∑ i, MvPolynomial.X i : MvPolynomial (Fin m) ℝ) = ∑ i, MvPolynomial.X i := by
    rw [map_sum]; simp only [MvPolynomial.rename_X]
    exact Equiv.sum_comp σ (fun i => (MvPolynomial.X i : MvPolynomial (Fin m) ℝ))
  rw [map_mul, map_pow, this, hF σ]; ring

lemma coeff_p1 {m : ℕ} (F : MvPolynomial (Fin m) ℝ) (d : Fin m → ℕ) :
    (F * ∑ i, MvPolynomial.X i).coeff (fs d) = ∑ j, if d j ≠ 0 then F.coeff (fs d - Finsupp.single j 1) else 0 := by
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.coeff_mul_X']
  simp only [Finsupp.mem_support_iff, fs_apply]

lemma fs_update {n : ℕ} (l : Fin n → ℕ) (i : Fin n) (hi : 0 < l i) :
    fs (al n l) - Finsupp.single (Fin.rev i) 1 = fs (al n (Function.update l i (l i - 1))) := by
  ext j
  rw [Finsupp.tsub_apply, fs_apply, fs_apply, al_n, al_n]
  by_cases h : j = Fin.rev i
  · subst h; rw [Fin.rev_rev, Function.update_self, Finsupp.single_eq_same]; omega
  · have : Fin.rev j ≠ i := fun h' => h (by rw [← h', Fin.rev_rev])
    rw [Function.update_of_ne this, Finsupp.single_eq_of_ne h]; omega

lemma Vc_coeff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : ∀ l : Fin n → ℕ, Antitone l → ∑ i, l i = k + 2 → k + 2 ≤ n →
    (Vc (k+2) l : ℝ) = (ALT (al n (l11 (n := n))) * (∑ i : Fin n, MvPolynomial.X i) ^ k).coeff (fs (al n l)) := by
  induction k with
  | zero =>
    intro l hl hs _
    rw [pow_zero, mul_one, ALT_coeff _ _ (al_strict n l11_anti) (al_strict n hl)]
    by_cases h : l = l11
    · subst h; rw [Vc_two hn]; simp
    · rw [Vc_two_ne hn l (by simpa using hs) h, if_neg (fun h' => h (al_inj h').symm)]; simp
  | succ k ih =>
    intro l hl hs hk
    have hln : ∀ i, l i ≤ n := fun i => by
      have := Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    set F := ALT (al n (l11 (n := n))) * (∑ i, MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k with hF
    have hAS : AS F := AS_mul_p1 _ (AS_ALT _) k
    rw [pow_succ, ← mul_assoc, ← hF, coeff_p1, show k + 1 + 2 = (k+2) + 1 by ring, Vc_succ (k+2) (by omega) l hl hln,
      ← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply]
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin n)), (if al n l (Fin.rev i) ≠ 0 then F.coeff (fs (al n l) - Finsupp.single (Fin.rev i) 1) else 0) ≠ 0 →
        ex l (i.val+1) < l i := by
      intro i _ h
      by_contra hc
      apply h
      have h1 := ex_anti hl (Nat.le_succ i.val)
      rw [ex_val] at h1
      have h2 : ex l (i.val+1) = l i := le_antisymm h1 (not_lt.1 hc)
      by_cases hi : i.val + 1 < n
      · split_ifs with h0
        · have h3 : l ⟨i.val+1, hi⟩ = l i := by rw [← h2, ex, dif_pos hi]
          obtain ⟨d, hd⟩ : ∃ d, fs d = fs (al n l) - Finsupp.single (Fin.rev i) 1 := ⟨_, by ext i; rfl⟩
          have hne : Fin.rev i ≠ Fin.rev ⟨i.val+1, hi⟩ := by
            intro h; have := congrArg Fin.val (Fin.rev_injective h); simp at this
          rw [← hd]
          refine AS_rep hAS d (Fin.rev i) (Fin.rev ⟨i.val+1, hi⟩) hne ?_
          rw [← fs_apply d, ← fs_apply d, hd, Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hne.symm, fs_apply, fs_apply, al_n, al_n, Fin.rev_rev, Fin.rev_rev, h3, Fin.val_rev, Fin.val_rev]
          simp only
          omega
        · rfl
      · rw [if_neg]
        rw [not_not, al_n, Fin.rev_rev, Fin.val_rev, ← h2, ex_ge _ _ (by omega)]
        omega
    rw [← Finset.sum_filter_of_ne hz]
    push_cast
    symm
    have hupd : ∀ i : Fin n, ex l (i.val+1) < l i → Function.update l i (l i - 1) ∈ HS l ∧ ∑ j, (l j - Function.update l i (l i - 1) j) = 1 := by
      intro i hi
      constructor
      · rw [mem_HS]
        intro j
        by_cases h : j = i
        · subst h; rw [Function.update_self]; omega
        · rw [Function.update_of_ne h]
          have h1 := ex_anti hl (Nat.le_succ j.val)
          rw [ex_val] at h1
          exact ⟨h1, le_rfl⟩
      · rw [Finset.sum_eq_single i]
        · rw [Function.update_self]; omega
        · intro j _ h; rw [Function.update_of_ne h]; omega
        · simp
    refine Finset.sum_bij (fun i _ => Function.update l i (l i - 1)) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact hupd i hi.2
    · intro i hi j hj h
      rw [Finset.mem_filter] at hi hj
      by_contra hne
      have := congrFun h i
      rw [Function.update_self, Function.update_of_ne hne] at this
      omega
    · intro μ hμ
      rw [Finset.mem_filter] at hμ
      obtain ⟨h1, h2⟩ := hμ
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun i => l i - μ i) (by rw [h2]; omega)
      have h3 := Finset.add_sum_erase Finset.univ (fun i => l i - μ i) (Finset.mem_univ i)
      try simp only at h3
      try simp only at hi
      rw [h2] at h3
      have h4 : ∀ j, j ≠ i → l j - μ j = 0 := by
        intro j hj
        have := Finset.single_le_sum (f := fun i => l i - μ i) (s := Finset.univ.erase i) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
        try simp only at this
        omega
      rw [mem_HS] at h1
      have h5 := h1 i
      refine ⟨i, ?_, ?_⟩
      · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by omega⟩
      · funext j
        by_cases h : j = i
        · subst h; rw [Function.update_self]; omega
        · rw [Function.update_of_ne h]; have := h4 j h; have := h1 j; omega
    · intro i hi
      rw [Finset.mem_filter] at hi
      have hpos : 0 < l i := by omega
      obtain ⟨u1, u2⟩ := hupd i hi.2
      rw [if_pos (by rw [al_n, Fin.rev_rev]; omega), fs_update l i hpos]
      symm
      refine ih _ (HS_anti hl u1) ?_ (by omega)
      have := Finset.sum_tsub_distrib (s := Finset.univ) (f := l) (g := Function.update l i (l i - 1)) (fun j _ => (mem_HS.1 u1 j).2)
      have h6 : ∑ j, Function.update l i (l i - 1) j ≤ ∑ j, l j := Finset.sum_le_sum fun j _ => (mem_HS.1 u1 j).2
      omega

lemma Wd_l11 {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] (x : ℕ → R) :
    Wd n (l11 (n := n)) x = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1), x p.1.val * x p.2.val := by
  have hl : ∀ i c : Fin n, c.val < l11 i ↔ (i.val < 2 ∧ c.val = 0) := by
    intro i c; unfold l11; split_ifs <;> omega
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have hprod : ∀ f : Fin n × Fin n → ℕ, (∏ u : Fin n × Fin n, if u.2.val < l11 u.1 then x (f u) else 1) = x (f (z1, z0)) * x (f (z0, z0)) := by
    intro f
    rw [← Finset.prod_filter]
    have : Finset.univ.filter (fun u : Fin n × Fin n => u.2.val < l11 u.1) = {(z1, z0), (z0, z0)} := by
      ext ⟨i, c⟩
      rw [Finset.mem_filter]
      simp only [hl, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, z0, z1]
      omega
    rw [this, Finset.prod_pair (by simp [z0, z1])]
  rw [Wd]
  simp only [hprod]
  symm
  refine Finset.sum_bij (fun p _ => fun u : Fin n × Fin n => if u.2.val = 0 then (if u.1.val = 0 then p.2.val else if u.1.val = 1 then p.1.val else 0) else 0) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    have h : b.val < a.val := by simpa using h
    have ha := a.2
    rw [mem_SS]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i c _; dsimp only; split_ifs <;> omega
    · intro i c hc; rw [hl] at hc; dsimp only; split_ifs <;> omega
    · intro i c c' hcc hc
      have h' : c.val < c'.val := hcc
      have := (hl i c').1 hc; omega
    · intro i i' c hii hc
      have h' : i.val < i'.val := hii
      have := (hl i' c).1 hc
      dsimp only; split_ifs <;> omega
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    have h1 := congrFun h (z1, z0)
    have h2 := congrFun h (z0, z0)
    simp [z0, z1] at h1 h2
    rw [Fin.ext h1, Fin.ext h2]
  · intro f hf
    have hf' := mem_SS.1 hf
    obtain ⟨a1, a2, a3, a4⟩ := hf'
    have q1 : z0.val < l11 z1 := (hl _ _).2 (by simp [z0, z1])
    have q0 : z0.val < l11 z0 := (hl _ _).2 (by simp [z0])
    refine ⟨(⟨f (z1, z0), a1 _ _ q1⟩, ⟨f (z0, z0), a1 _ _ q0⟩), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, a4 z0 z1 z0 (by simp [z0, z1, Fin.lt_def]) q1⟩
    · funext ⟨i, c⟩
      dsimp only
      split_ifs with h1 h2 h3
      · rw [show i = z0 from Fin.ext h2, show c = z0 from Fin.ext h1]
      · rw [show i = z1 from Fin.ext h3, show c = z0 from Fin.ext h1]
      · exact (a2 i c (by rw [hl]; omega)).symm
      · exact (a2 i c (by rw [hl]; omega)).symm
  · rintro ⟨a, b⟩ _
    simp [z0, z1]

lemma prod_two {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (u v : ι) (huv : u ≠ v) (A B : ι → R) :
    (∏ w, if w = u then A w else if w = v then B w else 1) = A u * B v := by
  have : ∀ w, (if w = u then A w else if w = v then B w else 1) = (if w = u then A w else 1) * (if w = v then B w else 1) := by
    intro w
    by_cases h : w = u
    · subst h; simp [huv]
    · simp [h]
  simp only [this, Finset.prod_mul_distrib]
  simp

lemma sum_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] {m k : ℕ} (y : Fin m → R) (u v : ι) (huv : u ≠ v)
    (hk : Fintype.card ι = k + 2) :
    (∑ f : ι → Fin m, if f v < f u then ∏ w, y (f w) else 0) =
      (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1), y p.1 * y p.2) * (∑ i, y i) ^ k := by
  have h1 : ∀ f : ι → Fin m, (if f v < f u then ∏ w, y (f w) else 0) =
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1), if f u = p.1 ∧ f v = p.2 then ∏ w, y (f w) else 0 := by
    intro f
    rw [Finset.sum_filter, Finset.sum_eq_single (f u, f v)]
    · simp
    · rintro ⟨a, b⟩ _ h
      rw [if_neg (c := f u = a ∧ f v = b), ite_self]
      rintro ⟨rfl, rfl⟩; exact h rfl
    · simp
  simp only [h1]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h2 := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset (Fin m)))
    (fun w c => (if w = u then (if c = p.1 then 1 else 0) else if w = v then (if c = p.2 then 1 else 0) else 1) * y c)
  rw [Fintype.piFinset_univ] at h2
  have h3 : ∀ f : ι → Fin m, (if f u = p.1 ∧ f v = p.2 then ∏ w, y (f w) else 0) =
      ∏ w, (if w = u then (if f w = p.1 then 1 else 0) else if w = v then (if f w = p.2 then 1 else 0) else 1) * y (f w) := by
    intro f
    rw [Finset.prod_mul_distrib, prod_two u v huv (fun w => if f w = p.1 then 1 else 0) (fun w => if f w = p.2 then 1 else 0)]
    by_cases h : f u = p.1 <;> by_cases h' : f v = p.2 <;> simp [h, h']
  simp only [h3]
  rw [← h2, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase (Finset.univ.erase u) _ (Finset.mem_erase.2 ⟨huv.symm, Finset.mem_univ v⟩), ← mul_assoc]
  congr 1
  · simp [huv.symm]
  · have : ∀ w ∈ (Finset.univ.erase u).erase v, (∑ c, (if w = u then (if c = p.1 then 1 else 0) else if w = v then (if c = p.2 then 1 else 0) else 1) * y c) = ∑ i, y i := by
      intro w hw
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw
      simp [if_neg hw.2, if_neg hw.1]
    rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hk]
    rfl


def Vert {n : ℕ} {shape : Shape n} (u v : Cell shape) : Prop := row u = row v + 1 ∧ col u = col v

open Classical in
noncomputable def b0 {n : ℕ} {shape : Shape n} (u v : Cell shape) : ℤ :=
  (if Attacks u v then 1 else 0) - (if Vert u v then (arm u : ℤ) else 0)

open Classical in
noncomputable def b1 {n : ℕ} {shape : Shape n} (j : Fin n) (u v : Cell shape) : ℤ :=
  if Vert u v then (if legLabel u = j.val + 1 then 1 else 0) else 0

lemma sum_cell {n : ℕ} (shape : Shape n) {M : Type*} [AddCommMonoid M] (G : Fin n → ℕ → M) :
    ∑ u : Cell shape, G u.val.1 u.val.2.val = ∑ i : Fin n, ∑ c ∈ Finset.range (sh shape i), G i c := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun u _ => ⟨u.val.1, u.val.2.val⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u _
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_range]
    exact u.2
  · intro u _ v _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact Subtype.ext (Prod.ext h.1 (Fin.ext h.2))
  · rintro ⟨i, c⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_range] at h
    have h2 : c < (shape i).val := h
    have h3 := (shape i).2
    exact ⟨⟨(i, ⟨c, by omega⟩), h2⟩, Finset.mem_univ _, rfl⟩

lemma cell_ext {n : ℕ} {shape : Shape n} {u v : Cell shape} (h1 : row u = row v) (h2 : col u = col v) : u = v :=
  Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

lemma cell_mk {n : ℕ} {shape : Shape n} (hs : Antitone (sh shape)) (u : Cell shape) (r c : ℕ) (hr : r ≤ row u) (hc : c ≤ col u) :
    ∃ v : Cell shape, row v = r ∧ col v = c := by
  have h1 : (⟨r, lt_of_le_of_lt hr u.val.1.2⟩ : Fin n) ≤ u.val.1 := hr
  have h2 : u.val.2.val < sh shape u.val.1 := u.2
  have h3 := hs h1
  have hc' : c ≤ u.val.2.val := hc
  refine ⟨⟨(⟨r, lt_of_le_of_lt hr u.val.1.2⟩, ⟨c, lt_of_le_of_lt hc u.val.2.2⟩), ?_⟩, rfl, rfl⟩
  exact lt_of_le_of_lt hc' (lt_of_lt_of_le h2 h3)

open Classical in
lemma vert_sum {n : ℕ} {shape : Shape n} (hs : Antitone (sh shape)) (u : Cell shape) (g : ℤ) :
    ∑ v : Cell shape, (if Vert u v then g else 0) = if 1 ≤ row u then g else 0 := by
  split_ifs with h
  · obtain ⟨v, hv1, hv2⟩ := cell_mk hs u (row u - 1) (col u) (by omega) le_rfl
    rw [Finset.sum_eq_single v]
    · rw [if_pos ⟨by omega, hv2.symm⟩]
    · intro w _ hw
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hw (cell_ext (by omega) (by omega))
    · simp
  · refine Finset.sum_eq_zero fun v _ => if_neg ?_
    rintro ⟨h1, _⟩; omega

open Classical in
lemma vert_desc {n m : ℕ} {shape : Shape n} (f : Cell shape → Fin m) (u : Cell shape) (g : ℤ) :
    ∑ v : Cell shape, (if f v < f u then (if Vert u v then g else 0) else 0) = if VertDesc f u then g else 0 := by
  split_ifs with h
  · obtain ⟨v, hv1, hv2, hv3⟩ := h
    rw [Finset.sum_eq_single v]
    · rw [if_pos hv3, if_pos ⟨hv1, hv2⟩]
    · intro w _ hw
      rw [if_neg (c := Vert u w), ite_self]
      rintro ⟨h1, h2⟩
      exact hw (cell_ext (by omega) (by omega))
    · simp
  · refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs with h1 h2
    · exact absurd ⟨v, h2.1, h2.2, h1⟩ h
    · rfl
    · rfl

lemma count_row {n : ℕ} {shape : Shape n} (u : Cell shape) (hs : Antitone (sh shape)) (r : ℕ) (hr : r ≤ row u) :
    (Finset.univ.filter (fun v : Cell shape => row v = r ∧ col v < col u)).card = col u := by
  refine (Finset.card_bij (t := Finset.range (col u)) (fun v _ => col v) ?_ ?_ ?_).trans (Finset.card_range _)
  · intro v hv; rw [Finset.mem_filter] at hv; exact Finset.mem_range.2 hv.2.2
  · intro v hv w hw h
    rw [Finset.mem_filter] at hv hw
    exact cell_ext (by omega) h
  · intro c hc
    rw [Finset.mem_range] at hc
    obtain ⟨v, h1, h2⟩ := cell_mk hs u r c hr hc.le
    exact ⟨v, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h1, by omega⟩, h2⟩

open Classical in
lemma sum_b0 {n : ℕ} (shape : Shape n) (hs : Antitone (sh shape)) :
    ∑ u : Cell shape, ∑ v : Cell shape, b0 u v = (rowPairs shape : ℤ) := by
  have h1 : ∀ u v : Cell shape, b0 u v = (if row u = row v ∧ col u < col v then 1 else 0) + (if row u = row v + 1 ∧ col v < col u then 1 else 0)
      - (if Vert u v then (arm u : ℤ) else 0) := by
    intro u v
    unfold b0 Attacks
    congr 1
    by_cases h : row u = row v ∧ col u < col v
    · have h' : ¬ (row u = row v + 1 ∧ col v < col u) := by omega
      rw [if_pos h, if_neg h', if_pos (Or.inl h), add_zero]
    · rw [if_neg h, zero_add]; simp only [h, false_or]
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, vert_sum hs]
  have h2 : ∑ u : Cell shape, ∑ v : Cell shape, (if row u = row v ∧ col u < col v then (1:ℤ) else 0) = ∑ v : Cell shape, (col v : ℤ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_boole, count_row v hs (row v) le_rfl]
  have h3 : ∑ u : Cell shape, ∑ v : Cell shape, (if row u = row v + 1 ∧ col v < col u then (1:ℤ) else 0) = ∑ u : Cell shape, if 1 ≤ row u then (col u : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with h
    · rw [Finset.sum_boole]
      refine congrArg Nat.cast (Eq.trans ?_ (count_row u hs (row u - 1) (by omega)))
      congr 1
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · refine Finset.sum_eq_zero fun v _ => if_neg (by omega)
  have h4 : ∑ u : Cell shape, (if 1 ≤ row u then (col u : ℤ) else 0) = ∑ u : Cell shape, if 1 ≤ row u then (arm u : ℤ) else 0 := by
    have e1 := sum_cell shape (fun i c => if 1 ≤ i.val then (c : ℤ) else 0)
    have e2 := sum_cell shape (fun i c => if 1 ≤ i.val then ((sh shape i - 1 - c : ℕ) : ℤ) else 0)
    have e3 : ∀ u : Cell shape, arm u = sh shape u.val.1 - 1 - u.val.2.val := by
      intro u
      have : rowSize shape (row u) = sh shape u.val.1 := by
        unfold rowSize row sh; simp
      rw [arm, this]; unfold col; omega
    simp only [e3]
    refine e1.trans (Eq.trans ?_ e2.symm)
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · exact (Finset.sum_range_reflect (fun c => (c : ℤ)) (sh shape i)).symm
    · rfl
  rw [h2, h3, h4, add_sub_cancel_right]
  have e1 := sum_cell shape (fun i c => (c : ℤ))
  refine e1.trans ?_
  rw [rowPairs]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Nat.cast_sum, Finset.sum_range_id, Nat.choose_two_right]; rfl

lemma height {n : ℕ} {l : Fin n → ℕ} (hl : Antitone l) (c : ℕ) : ∃ h ≤ n, ∀ i, c < ex l i ↔ i < h := by
  classical
  have hex : ∃ h, ex l h ≤ c := ⟨n, by rw [ex_ge l n le_rfl]; omega⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (by rw [ex_ge l n le_rfl]; omega), fun i => ?_⟩
  constructor
  · intro h
    by_contra h'
    have := ex_anti hl (not_lt.1 h')
    have := Nat.find_spec hex
    omega
  · intro h
    have := Nat.find_min hex h
    omega

lemma leg_eq {n : ℕ} {shape : Shape n} (u : Cell shape) (h : ℕ) (hn : h ≤ n)
    (hh : ∀ i, col u < ex (sh shape) i ↔ i < h) : legLabel u = 1 + (h - (row u + 1)) := by
  rw [legLabel]
  congr 1
  rw [← Nat.card_Ico]
  refine Finset.card_bij (fun v _ => row v) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv
    have h1 : v.val.2.val < sh shape v.val.1 := v.2
    rw [← ex_val (sh shape)] at h1
    have h2 := (hh (row v)).1 (by rw [hv.2.2]; exact h1)
    rw [Finset.mem_Ico]; omega
  · intro v hv w hw h
    rw [Finset.mem_filter] at hv hw
    exact cell_ext h (by omega)
  · intro r hr
    rw [Finset.mem_Ico] at hr
    have h1 := (hh r).2 hr.2
    have h2 : (⟨r, by omega⟩ : Fin n).val = r := rfl
    rw [← h2, ex_val] at h1
    refine ⟨⟨(⟨r, by omega⟩, u.val.2), h1⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by show row u < r; omega, rfl⟩

lemma row_lt {n : ℕ} {shape : Shape n} (u : Cell shape) (h : ℕ)
    (hh : ∀ i, col u < ex (sh shape) i ↔ i < h) : row u < h := by
  rw [← hh]
  have h1 : u.val.2.val < sh shape u.val.1 := u.2
  rw [← ex_val (sh shape)] at h1
  exact h1

lemma leg_range {n : ℕ} {shape : Shape n} (hs : Antitone (sh shape)) (u : Cell shape) : 1 ≤ legLabel u ∧ legLabel u ≤ n := by
  obtain ⟨h, h1, h2⟩ := height hs (col u)
  have := leg_eq u h h1 h2
  have := row_lt u h h2
  omega

open Classical in
lemma sum_b1 {n : ℕ} (shape : Shape n) (hs : Antitone (sh shape)) (j : Fin n) :
    ∑ u : Cell shape, ∑ v : Cell shape, b1 j u v = (rowSize shape (j.val+1) : ℤ) := by
  unfold b1
  simp only [vert_sum hs]
  have : ∀ u : Cell shape, (if 1 ≤ row u then (if legLabel u = j.val + 1 then (1:ℤ) else 0) else 0) = if (1 ≤ row u ∧ legLabel u = j.val + 1) then 1 else 0 := by
    intro u; split_ifs <;> simp_all
  simp only [this]
  rw [Finset.sum_boole]
  congr 1
  have hr : rowSize shape (j.val+1) = ex (sh shape) (j.val+1) := rfl
  rw [hr, ← Finset.card_range (ex (sh shape) (j.val+1))]
  refine Finset.card_bij (fun u _ => col u) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨h, h1, h2⟩ := height hs (col u)
    have := leg_eq u h h1 h2
    have := row_lt u h h2
    rw [Finset.mem_range, h2]; omega
  · intro u hu v hv he
    rw [Finset.mem_filter] at hu hv
    obtain ⟨h, h1, h2⟩ := height hs (col u)
    have e1 := leg_eq u h h1 h2
    have e2 := row_lt u h h2
    have he : col u = col v := he
    rw [he] at h2
    have e3 := leg_eq v h h1 h2
    have e4 := row_lt v h h2
    exact cell_ext (by omega) he
  · intro c hc
    rw [Finset.mem_range] at hc
    obtain ⟨h, h1, h2⟩ := height hs c
    have h3 := (h2 _).1 hc
    have h4 := (h2 (h - 1 - j.val)).2 (by omega)
    have h5 : (⟨h - 1 - j.val, by omega⟩ : Fin n).val = h - 1 - j.val := rfl
    rw [← h5, ex_val] at h4
    have h6 : c < n := lt_of_lt_of_le h4 (Nat.lt_succ_iff.1 (shape _).2)
    refine ⟨⟨(⟨h - 1 - j.val, by omega⟩, ⟨c, h6⟩), h4⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    have e1 := leg_eq (⟨(⟨h - 1 - j.val, by omega⟩, ⟨c, h6⟩), h4⟩ : Cell shape) h h1 h2
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · show 1 ≤ h - 1 - j.val; omega
    · rw [e1]; show 1 + (h - (h - 1 - j.val + 1)) = _; omega


noncomputable def MM {n : ℕ} (q : ℝ) (t : ℕ → ℝ) (e : Exponent n) : ℝ := q ^ e.1 * ∏ j : Fin n, (t (j.val+1)) ^ (e.2 j)

lemma MM_zero {n : ℕ} (q : ℝ) (t : ℕ → ℝ) : MM q t (0 : Exponent n) = 1 := by simp [MM]

lemma MM_add {n : ℕ} (q : ℝ) (t : ℕ → ℝ) (hq : 0 < q) (ht : ∀ j, 0 < t j) (e e' : Exponent n) :
    MM q t (e + e') = MM q t e * MM q t e' := by
  simp only [MM, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  rw [zpow_add₀ hq.ne']
  simp only [zpow_add₀ (ht _).ne', Finset.prod_mul_distrib]
  ring

lemma MM_sum {n : ℕ} {ι : Type*} (q : ℝ) (t : ℕ → ℝ) (hq : 0 < q) (ht : ∀ j, 0 < t j) (s : Finset ι) (e : ι → Exponent n) :
    MM q t (∑ i ∈ s, e i) = ∏ i ∈ s, MM q t (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MM_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, MM_add q t hq ht, ih]

noncomputable def exf {n m : ℕ} {μ : Shape n} (f : Cell μ → Fin m) : Exponent n :=
  ∑ u : Cell μ, ∑ v : Cell μ, if f v < f u then ((b0 u v, fun j => b1 j u v) : Exponent n) else 0

lemma exf_fst {n m : ℕ} {μ : Shape n} (f : Cell μ → Fin m) :
    (exf f).1 = ∑ u : Cell μ, ∑ v : Cell μ, if f v < f u then b0 u v else 0 := by
  rw [exf, Prod.fst_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Prod.fst_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> rfl

lemma exf_snd {n m : ℕ} {μ : Shape n} (f : Cell μ → Fin m) (j : Fin n) :
    (exf f).2 j = ∑ u : Cell μ, ∑ v : Cell μ, if f v < f u then b1 j u v else 0 := by
  rw [exf, Prod.snd_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Prod.snd_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> rfl

noncomputable def wtR {n : ℕ} {μ : Shape n} (q : ℝ) (t : ℕ → ℝ) (u v : Cell μ) : ℝ := MM q t ((b0 u v, fun j => b1 j u v) : Exponent n)

lemma MM_exf {n m : ℕ} {μ : Shape n} (q : ℝ) (t : ℕ → ℝ) (hq : 0 < q) (ht : ∀ j, 0 < t j) (f : Cell μ → Fin m) :
    MM q t (exf f) = ∏ u, ∏ v, if f v < f u then wtR q t u v else 1 := by
  rw [exf, MM_sum q t hq ht]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [MM_sum q t hq ht]
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs
  · rfl
  · exact MM_zero q t

lemma mod_eq {n : ℕ} (μ : Shape n) (hs : Antitone (sh μ)) (m : ℕ) (q : ℝ) (t : ℕ → ℝ) (hq : 0 < q) (ht : ∀ j, 0 < t j) :
    modified μ m q t = ∑ f : Cell μ → Fin m, MvPolynomial.C (MM q t (exf f)) * ∏ u, MvPolynomial.X (f u) := by
  classical
  unfold modified
  refine Finset.sum_congr rfl fun f _ => ?_
  dsimp only
  congr 2
  rw [MM, exf_fst]
  congr 1
  · congr 1
    unfold b0
    have h1 : ∀ u v : Cell μ, (if f v < f u then ((if Attacks u v then (1:ℤ) else 0) - (if Vert u v then (arm u : ℤ) else 0)) else 0)
        = (if Attacks u v ∧ f v < f u then 1 else 0) - (if f v < f u then (if Vert u v then (arm u : ℤ) else 0) else 0) := by
      intro u v; by_cases h : f v < f u <;> simp [h]
    simp only [h1, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.card_filter]
      push_cast
      exact Finset.sum_product (s := (Finset.univ : Finset (Cell μ))) (t := Finset.univ) (f := fun x => if Attacks x.1 x.2 ∧ f x.2 < f x.1 then (1:ℤ) else 0)
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [vert_desc]
  · have h2 : ∀ j : Fin n, t (j.val+1) ^ (exf f).2 j = ∏ u : Cell μ, if VertDesc f u then (if legLabel u = j.val + 1 then t (legLabel u) else 1) else 1 := by
      intro j
      have hz : ∀ (s : Finset (Cell μ)) (g : Cell μ → ℤ), t (j.val+1) ^ (∑ u ∈ s, g u) = ∏ u ∈ s, t (j.val+1) ^ g u := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ (ht _).ne', ih]
      rw [exf_snd, hz]
      refine Finset.prod_congr rfl fun u _ => ?_
      unfold b1
      rw [vert_desc]
      split_ifs with h h'
      · rw [h', zpow_one]
      · rw [zpow_zero]
      · rw [zpow_zero]
    simp only [h2]
    rw [Finset.prod_comm, Finset.prod_filter]
    refine Finset.prod_congr rfl fun u _ => ?_
    split_ifs with h
    · obtain ⟨g1, g2⟩ := leg_range hs u
      rw [Finset.prod_eq_single (⟨legLabel u - 1, by omega⟩ : Fin n)]
      · rw [if_pos (by simp only; omega)]
      · intro j _ hj
        rw [if_neg]
        intro h'
        apply hj
        exact Fin.ext (by simp only; omega)
      · simp
    · simp

def kap {n : ℕ} {μ : Shape n} (u : Cell μ) : ℕ := (n - 1 - row u) * n + col u

lemma kap_lt {n : ℕ} {μ : Shape n} (u v : Cell μ) : kap u < kap v ↔ (row v < row u ∨ (row u = row v ∧ col u < col v)) := by
  have h1 : row u < n := u.val.1.2
  have h2 : row v < n := v.val.1.2
  have h3 : col u < n := u.val.2.2
  have h4 : col v < n := v.val.2.2
  unfold kap
  rcases lt_trichotomy (row u) (row v) with h | h | h
  · have : (n - 1 - row v + 1) * n ≤ (n - 1 - row u) * n := Nat.mul_le_mul_right n (by omega)
    rw [add_mul] at this
    constructor <;> intro _ <;> omega
  · rw [h]; omega
  · have : (n - 1 - row u + 1) * n ≤ (n - 1 - row v) * n := Nat.mul_le_mul_right n (by omega)
    rw [add_mul] at this
    constructor <;> intro _ <;> omega

lemma kap_inj {n : ℕ} {μ : Shape n} : Function.Injective (kap (μ := μ)) := by
  intro u v h
  have h1 := kap_lt u v
  have h2 := kap_lt v u
  rw [h] at h1 h2
  simp only [lt_irrefl, false_iff, not_or, not_and] at h1 h2
  have hr : row u = row v := by omega
  exact cell_ext hr (by have a1 := h1.2 hr; have a2 := h2.2 hr.symm; omega)

lemma wtR_one {n : ℕ} {μ : Shape n} (q : ℝ) (t : ℕ → ℝ) (u v : Cell μ) (h1 : ¬ Attacks u v) (h2 : ¬ Vert u v) : wtR q t u v = 1 := by
  simp [wtR, MM, b0, b1, h1, h2]

lemma wtR_q {n : ℕ} {μ : Shape n} (q : ℝ) (t : ℕ → ℝ) (u v : Cell μ) (h1 : Attacks u v) : wtR q t u v = q := by
  have h2 : ¬ Vert u v := by
    unfold Attacks at h1; unfold Vert; omega
  simp [wtR, MM, b0, b1, h1, h2]

lemma mod_symm {n : ℕ} (μ : Shape n) (hs : Antitone (sh μ)) (k : ℕ) (q : ℝ) (t : ℕ → ℝ) (hq : 0 < q) (ht : ∀ j, 0 < t j)
    (σ : Equiv.Perm (Fin (k+1))) : MvPolynomial.rename σ (modified μ (k+1) q t) = modified μ (k+1) q t := by
  classical
  have h : modified μ (k+1) q t = WF (fun u v : Cell μ => (MvPolynomial.C (wtR q t u v) : MvPolynomial (Fin (k+1)) ℝ)) MvPolynomial.X := by
    rw [mod_eq μ hs _ q t hq ht, WF]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MM_exf q t hq ht, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [h]
  conv_rhs => rw [← WF_perm (kap (μ := μ)) kap_inj (fun u v : Cell μ => (MvPolynomial.C (wtR q t u v) : MvPolynomial (Fin (k+1)) ℝ)) (MvPolynomial.C q) (by
      intro u v huv
      rw [kap_lt] at huv
      rw [wtR_one, MvPolynomial.C_1]
      · unfold Attacks; omega
      · unfold Vert; omega) (by
      intro u v w huv hvw hne
      rw [kap_lt] at huv hvw
      have : Attacks u w ∨ Vert u w := by
        by_contra hc
        rw [not_or] at hc
        apply hne
        rw [wtR_one q t u w hc.1 hc.2, MvPolynomial.C_1]
      unfold Attacks Vert at this
      constructor
      · rw [wtR_q]; unfold Attacks; omega
      · rw [wtR_q]; unfold Attacks; omega) σ]
  rw [WF, WF, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_mul, map_prod, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun u _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    split_ifs
    · rw [MvPolynomial.rename_C]
    · simp
  · refine Finset.prod_congr rfl fun u _ => ?_
    rw [MvPolynomial.rename_X]; rfl

def rho {m : ℕ} (j : Fin m) : ℕ := j.val

lemma rho_strict {m : ℕ} : StrictMono (rho (m := m)) := fun _ _ h => h

noncomputable def ct {ι : Type*} [Fintype ι] {m : ℕ} (f : ι → Fin m) : Fin m →₀ ℕ := ∑ u, Finsupp.single (f u) 1

lemma coef_gen {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (ω : (ι → Fin m) → ℝ) (d : Fin m → ℕ) :
    ((∑ f, MvPolynomial.C (ω f) * ∏ u, MvPolynomial.X (f u)) * ALT rho).coeff (fs d) =
      ∑ σ : Equiv.Perm (Fin m), ∑ f, if ct f + fs (rho ∘ σ.symm) = fs d then ((Equiv.Perm.sign σ : ℤ) : ℝ) * ω f else 0 := by
  rw [ALT_expand, Finset.mul_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h : (MvPolynomial.C (ω f) * ∏ u, MvPolynomial.X (f u) : MvPolynomial (Fin m) ℝ) = MvPolynomial.monomial (ct f) (ω f) := by
    have : (∏ u, MvPolynomial.X (f u) : MvPolynomial (Fin m) ℝ) = MvPolynomial.monomial (ct f) 1 := by
      rw [ct, MvPolynomial.monomial_sum_one]; rfl
    rw [this, MvPolynomial.C_mul_monomial, mul_one]
  rw [h, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial]
  split_ifs
  · ring
  · rfl

noncomputable def LEh {n : ℕ} (φ : Exponent n → ℝ) : (Exponent n →₀ ℤ) →+ ℝ :=
  Finsupp.liftAddHom (fun e => (AddMonoidHom.mulRight (φ e)).comp (Int.castAddHom ℝ))

lemma LEh_apply {n : ℕ} (φ : Exponent n → ℝ) (c : Exponent n →₀ ℤ) : LEh φ c = ∑ e ∈ c.support, (c e : ℝ) * φ e := by
  rw [LEh, Finsupp.liftAddHom_apply]; rfl

lemma LEh_single {n : ℕ} (φ : Exponent n → ℝ) (e : Exponent n) (z : ℤ) : LEh φ (Finsupp.single e z) = (z : ℝ) * φ e := by
  rw [LEh, Finsupp.liftAddHom_apply_single]; rfl

noncomputable def cc {n : ℕ} (μ : Shape n) (shape : Shape n) : Exponent n →₀ ℤ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ f : Cell μ → Fin n,
    if ct f + fs (rho ∘ σ.symm) = fs (al n (sh shape)) then Finsupp.single (exf f) (Equiv.Perm.sign σ : ℤ) else 0

lemma LEh_cc {n : ℕ} (μ shape : Shape n) (φ : Exponent n → ℝ) :
    LEh φ (cc μ shape) = ((∑ f : Cell μ → Fin n, MvPolynomial.C (φ (exf f)) * ∏ u, MvPolynomial.X (f u)) * ALT rho).coeff (fs (al n (sh shape))) := by
  classical
  rw [coef_gen, cc, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs
  · rw [LEh_single]
  · rw [map_zero]

noncomputable def xx (m : ℕ) (i : ℕ) : MvPolynomial (Fin m) ℝ := if h : i < m then MvPolynomial.X ⟨i, h⟩ else 0

lemma xx_val {m : ℕ} (i : Fin m) : xx m i.val = MvPolynomial.X i := by simp [xx]

lemma schur_Wd {n : ℕ} (shape : Shape n) (hs : Antitone (sh shape)) (m : ℕ) : schur shape m = Wd m (sh shape) (xx m) := by
  classical
  unfold schur Wd
  rw [← bridge shape hs, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs
  · rw [← Finset.prod_filter]
    have e := Finset.prod_subtype (F := (inferInstance : Fintype (Cell shape))) (Finset.univ.filter (fun u : Fin n × Fin n => u.2.val < sh shape u.1)) (p := fun p : Fin n × Fin n => p.2.val < (shape p.1).val)
      (fun x => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩) (fun u => xx m (io f u))
    refine Eq.trans ?_ e.symm
    refine Finset.prod_congr rfl fun u _ => ?_
    have := io_cell f u
    rw [← xx_val, ← this]
  · rfl

lemma Wd_ALT {n : ℕ} (hn : 0 < n) (m : ℕ) (hm : n ≤ m) (l : Fin n → ℕ) (hl : Antitone l) (hln : ∀ i, l i ≤ n) :
    Wd m l (xx m) * ALT rho = ALT (al m l) := by
  have := Wd_alt hn (xx m) m l hl hln (ex_ge l m hm)
  simp only [xx_val] at this
  exact this

lemma moment {n k : ℕ} (hk : n = k + 2) (μ : Shape n) (hcard : Fintype.card (Cell μ) = n) (β : Cell μ → Cell μ → ℤ) (hβ : ∀ u, β u u = 0)
    (l : Fin n → ℕ) (hl : Antitone l) (hsum : ∑ i, l i = n) :
    ((∑ f : Cell μ → Fin n, MvPolynomial.C (((∑ u, ∑ v, if f v < f u then β u v else 0 : ℤ)) : ℝ) * ∏ u, MvPolynomial.X (f u)) * ALT rho).coeff (fs (al n l))
      = ((∑ u, ∑ v, β u v : ℤ) : ℝ) * (Vc n l : ℝ) := by
  classical
  have h1 : (∑ f : Cell μ → Fin n, MvPolynomial.C (((∑ u, ∑ v, if f v < f u then β u v else 0 : ℤ)) : ℝ) * ∏ u, MvPolynomial.X (f u))
      = MvPolynomial.C ((∑ u, ∑ v, β u v : ℤ) : ℝ) * (Wd n (l11 (n := n)) (xx n) * (∑ i, MvPolynomial.X i) ^ k) := by
    have e : Wd n (l11 (n := n)) (xx n) = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1), MvPolynomial.X p.1 * MvPolynomial.X p.2 := by
      rw [Wd_l11 (by omega)]; simp only [xx_val]
    have h2 : ∀ f : Cell μ → Fin n, (MvPolynomial.C (((∑ u, ∑ v, if f v < f u then β u v else 0 : ℤ)) : ℝ) * ∏ u, MvPolynomial.X (f u) : MvPolynomial (Fin n) ℝ)
        = ∑ u, ∑ v, MvPolynomial.C ((β u v : ℤ) : ℝ) * (if f v < f u then ∏ w, MvPolynomial.X (f w) else 0) := by
      intro f
      push_cast
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    simp only [h2]
    rw [Finset.sum_comm]
    push_cast
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum]
    by_cases huv : u = v
    · subst huv; simp [hβ]
    · rw [e, ← sum_inv (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)) u v huv (by rw [hcard, hk])]
  have h3 := Wd_ALT (by omega) n le_rfl (l11 (n := n)) l11_anti (fun i => by unfold l11; split_ifs <;> omega)
  have h4 : MvPolynomial.C ((∑ u, ∑ v, β u v : ℤ) : ℝ) * (Wd n (l11 (n := n)) (xx n) * (∑ i, MvPolynomial.X i) ^ k) * ALT rho =
      MvPolynomial.C ((∑ u, ∑ v, β u v : ℤ) : ℝ) * (ALT (al n (l11 (n := n))) * (∑ i, MvPolynomial.X i) ^ k) := by
    rw [← h3]; ring
  rw [h1, h4, MvPolynomial.coeff_C_mul]
  have h5 := Vc_coeff (n := n) (by omega) k l hl (by omega) (by omega)
  have h6 : Vc n l = Vc (k+2) l := congrArg (fun z => Vc z l) hk
  rw [← h5, h6]


lemma AS_z {m : ℕ} : AS (0 : MvPolynomial (Fin m) ℝ) := by intro σ; simp

lemma AS_add {m : ℕ} {F G : MvPolynomial (Fin m) ℝ} (hF : AS F) (hG : AS G) : AS (F + G) := by
  intro σ; rw [map_add, hF σ, hG σ]; ring

lemma AS_C {m : ℕ} {F : MvPolynomial (Fin m) ℝ} (a : ℝ) (hF : AS F) : AS (MvPolynomial.C a * F) := by
  intro σ; rw [map_mul, hF σ, MvPolynomial.rename_C]; ring

lemma AS_sum {m : ℕ} {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial (Fin m) ℝ) (hF : ∀ i ∈ s, AS (F i)) : AS (∑ i ∈ s, F i) := by
  intro σ; rw [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => hF i hi σ

lemma sh_anti {n : ℕ} {s : Shape n} (h : Prove2MeNovelliThibonMonomialProduct.Partition s) : Antitone (sh s) := fun _ _ hij => h.1 hij

lemma sh_le {n : ℕ} (s : Shape n) (i : Fin n) : sh s i ≤ n := Nat.lt_succ_iff.1 (s i).2

lemma al_inj' {n m : ℕ} (hm : n ≤ m) {l l' : Fin n → ℕ} (h : al m l = al m l') : l = l' := by
  funext i
  have hi := i.2
  have := congrFun h ⟨m - 1 - i.val, by omega⟩
  simp only [al] at this
  rw [show m - 1 - (m - 1 - i.val) = i.val by omega, ex_val, ex_val] at this
  omega

lemma strict_gap {m : ℕ} {d : Fin m → ℕ} (hd : StrictMono d) : ∀ (k : ℕ) (i j : Fin m), i.val + k = j.val → d i + k ≤ d j := by
  intro k
  induction k with
  | zero => intro i j h; rw [show i = j from Fin.ext (by omega)]; omega
  | succ k ih =>
    intro i j h
    have hj := j.2
    have h1 := ih i ⟨i.val + k, by omega⟩ rfl
    have h2 : d ⟨i.val + k, by omega⟩ < d j := hd (show i.val + k < j.val by omega)
    omega

lemma exists_shape {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) (d : Fin m → ℕ) (hd : StrictMono d) (hs : ∑ j, d j = n + ∑ j : Fin m, rho j) :
    ∃ s : Shape n, Prove2MeNovelliThibonMonomialProduct.Partition s ∧ al m (sh s) = d := by
  have hge : ∀ j : Fin m, j.val ≤ d j := by
    intro j
    have hj := j.2
    have := strict_gap hd j.val ⟨0, by omega⟩ j (by simp)
    omega
  let E : ℕ → ℕ := fun i => if h : i < m then d ⟨m - 1 - i, by omega⟩ - (m - 1 - i) else 0
  have hE : ∑ i ∈ Finset.range m, E i = n := by
    rw [← Finset.sum_range_reflect, Finset.sum_range]
    have h1 : ∀ j : Fin m, E (m - 1 - j.val) = d j - rho j := by
      intro j
      have hj := j.2
      simp only [E]
      rw [dif_pos (by omega)]
      have : (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin m) = j := Fin.ext (by simp only; omega)
      rw [this]
      unfold rho; omega
    simp only [h1]
    have h2 : ∑ j : Fin m, (d j - rho j) + ∑ j : Fin m, rho j = ∑ j, d j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hge j)
    omega
  have hEa : Antitone E := by
    intro a b hab
    simp only [E]
    split_ifs with h1 h2
    · have := strict_gap hd (b - a) ⟨m - 1 - b, by omega⟩ ⟨m - 1 - a, by omega⟩ (by simp only; omega)
      omega
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  have hE0 : ∀ i, n ≤ i → E i = 0 := by
    intro i hi
    by_contra h0
    have hnm : n < m := by
      by_contra h
      apply h0
      simp only [E]; rw [dif_neg (by omega)]
    have h1 : ∑ i ∈ Finset.range (n+1), 1 ≤ ∑ i ∈ Finset.range (n+1), E i := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_range] at hj
      have := hEa (show j ≤ i by omega)
      omega
    have h2 : ∑ i ∈ Finset.range (n+1), E i ≤ ∑ i ∈ Finset.range m, E i :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
    rw [hE] at h2
    simp at h1
    omega
  have hEn : ∑ i ∈ Finset.range n, E i = n := by
    refine (Finset.sum_subset (Finset.range_subset_range.2 hm) fun i _ hi => hE0 i (by simpa using hi)).trans hE
  have hEl : ∀ i, E i ≤ n := by
    intro i
    by_cases h : i < n
    · have := Finset.single_le_sum (f := E) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 h)
      omega
    · rw [hE0 i (by omega)]; omega
  refine ⟨fun i => ⟨E i.val, Nat.lt_succ_iff.2 (hEl _)⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij; exact hEa (show i.val ≤ j.val from hij)
  · exact (Finset.sum_range E).symm.trans hEn
  · funext j
    have hj := j.2
    have h1 : ex (sh (fun i : Fin n => (⟨E i.val, Nat.lt_succ_iff.2 (hEl _)⟩ : Fin (n+1)))) (m - 1 - j.val) = E (m - 1 - j.val) := by
      by_cases h : m - 1 - j.val < n
      · rw [ex, dif_pos h]; rfl
      · rw [ex_ge _ _ (by omega), hE0 _ (by omega)]
    rw [al, h1]
    simp only [E]
    rw [dif_pos (by omega)]
    have : (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin m) = j := Fin.ext (by simp only; omega)
    rw [this]
    have := hge j
    omega

lemma card_cell {n : ℕ} (μ : Shape n) (hμ : Prove2MeNovelliThibonMonomialProduct.Partition μ) : Fintype.card (Cell μ) = n := by
  have h := sum_cell μ (fun _ _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Finset.card_range] at h
  rw [h]; exact hμ.2

lemma ct_sum {ι : Type*} [Fintype ι] {m : ℕ} (f : ι → Fin m) : ∑ j, ct f j = Fintype.card ι := by
  unfold ct
  simp only [Finsupp.finset_sum_apply]
  rw [Finset.sum_comm]
  have : ∀ u : ι, ∑ j, (Finsupp.single (f u) 1 : Fin m →₀ ℕ) j = 1 := by
    intro u
    rw [Finset.sum_eq_single (f u)]
    · simp
    · intro j _ hj; exact Finsupp.single_eq_of_ne hj
    · simp
  simp [this]

open Classical in
lemma expand_m {n k : ℕ} (hn : 0 < n) (hm : n ≤ k+1) (μ : Shape n) (hμ : Prove2MeNovelliThibonMonomialProduct.Partition μ) (q : ℝ) (t : ℕ → ℝ) (hq : 0 < q) (ht : ∀ j, 0 < t j) :
    modified μ (k+1) q t * ALT rho = ∑ s : Shape n, if Prove2MeNovelliThibonMonomialProduct.Partition s then
      MvPolynomial.C ((modified μ (k+1) q t * ALT rho).coeff (fs (al (k+1) (sh s)))) * ALT (al (k+1) (sh s)) else 0 := by
  have hs := sh_anti hμ
  set G := modified μ (k+1) q t * ALT rho with hG
  have hAS : AS G := by
    intro σ
    rw [hG, map_mul, mod_symm μ hs k q t hq ht σ, AS_ALT rho σ]; ring
  rw [← sub_eq_zero]
  refine AS_zero ?_ ?_
  · rw [sub_eq_add_neg, show ∀ x : MvPolynomial (Fin (k+1)) ℝ, -x = MvPolynomial.C (-1) * x by intro x; simp]
    refine AS_add hAS (AS_C _ (AS_sum _ _ fun s _ => ?_))
    split_ifs
    · exact AS_C _ (AS_ALT _)
    · exact AS_z
  · intro d hd
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, sub_eq_zero]
    have h1 : ∀ s : Shape n, (if Prove2MeNovelliThibonMonomialProduct.Partition s then MvPolynomial.C (G.coeff (fs (al (k+1) (sh s)))) * ALT (al (k+1) (sh s)) else 0 : MvPolynomial (Fin (k+1)) ℝ).coeff (fs d)
        = if Prove2MeNovelliThibonMonomialProduct.Partition s ∧ al (k+1) (sh s) = d then G.coeff (fs d) else 0 := by
      intro s
      by_cases h : Prove2MeNovelliThibonMonomialProduct.Partition s
      · rw [if_pos h, MvPolynomial.coeff_C_mul, ALT_coeff _ _ (al_strict _ (sh_anti h)) hd]
        by_cases h' : al (k+1) (sh s) = d
        · rw [if_pos h', if_pos ⟨h, h'⟩, h', mul_one]
        · rw [if_neg h', if_neg (fun x => h' x.2), mul_zero]
      · rw [if_neg h, if_neg (fun x => h x.1), MvPolynomial.coeff_zero]
    simp only [h1]
    by_cases hex : ∃ s : Shape n, Prove2MeNovelliThibonMonomialProduct.Partition s ∧ al (k+1) (sh s) = d
    · obtain ⟨s, h2, h3⟩ := hex
      rw [Finset.sum_eq_single s]
      · rw [if_pos ⟨h2, h3⟩]
      · intro s' _ hne
        rw [if_neg]
        rintro ⟨_, h4⟩
        apply hne
        have := al_inj' hm (h4.trans h3.symm)
        funext i; exact Fin.ext (congrFun this i)
      · simp
    · rw [Finset.sum_eq_zero fun s _ => if_neg fun h => hex ⟨s, h⟩]
      by_contra hne
      apply hex
      refine exists_shape hn hm d hd ?_
      rw [hG, mod_eq μ hs _ q t hq ht, coef_gen] at hne
      obtain ⟨σ, _, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨f, _, h5⟩ := Finset.exists_ne_zero_of_sum_ne_zero h4
      have h6 : ct f + fs (rho ∘ σ.symm) = fs d := by
        by_contra h; rw [if_neg h] at h5; exact h5 rfl
      have h7 : ∀ j, d j = ct f j + rho (σ.symm j) := by
        intro j
        have := DFunLike.congr_fun h6 j
        rw [Finsupp.add_apply, fs_apply, fs_apply] at this
        exact this.symm
      simp only [h7, Finset.sum_add_distrib]
      rw [ct_sum, card_cell μ hμ, Equiv.sum_comp σ.symm (fun j => rho j)]

lemma ALT_rho_ne {m : ℕ} : (ALT (rho (m := m))) ≠ 0 := by
  intro h
  have := ALT_coeff (rho (m := m)) rho rho_strict rho_strict
  rw [h] at this
  simp at this

open Classical in
lemma expand_s {n k : ℕ} (hn : 0 < n) (hm : n ≤ k+1) (μ : Shape n) (hμ : Prove2MeNovelliThibonMonomialProduct.Partition μ) (q : ℝ) (t : ℕ → ℝ) (hq : 0 < q) (ht : ∀ j, 0 < t j) :
    modified μ (k+1) q t = ∑ s : Shape n, if Prove2MeNovelliThibonMonomialProduct.Partition s then
      MvPolynomial.C ((modified μ (k+1) q t * ALT rho).coeff (fs (al (k+1) (sh s)))) * schur s (k+1) else 0 := by
  refine mul_right_cancel₀ (ALT_rho_ne (m := k+1)) ?_
  refine (expand_m hn hm μ hμ q t hq ht).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · rw [schur_Wd s (sh_anti h), mul_assoc, Wd_ALT hn (k+1) hm _ (sh_anti h) (sh_le s)]
  · rw [zero_mul]

lemma Wd_restrict {n : ℕ} {R : Type*} [CommRing R] (m : ℕ) (hm : n ≤ m) (z : ℕ → R) (hz : ∀ i, n ≤ i → z i = 0) (l : Fin n → ℕ) (hl : Antitone l) (hln : ∀ i, l i ≤ n) :
    Wd m l z = Wd n l z := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [Wd_succ m l hl hln, hz m hm, Finset.sum_eq_single l, ih]
    · simp
    · intro μ hμ hne
      have h1 := mem_HS.1 hμ
      have : ∑ i, (l i - μ i) ≠ 0 := by
        intro h0
        apply hne
        rw [Finset.sum_eq_zero_iff] at h0
        funext i
        have := h0 i (Finset.mem_univ i)
        have := h1 i
        omega
      rw [zero_pow this, zero_mul]
    · intro h
      exfalso; apply h
      rw [mem_HS]
      intro i
      have := ex_anti hl (Nat.le_succ i.val)
      rw [ex_val] at this
      exact ⟨this, le_rfl⟩

noncomputable def res (m n : ℕ) : MvPolynomial (Fin m) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i : Fin m => xx n i.val)

lemma res_schur {n m : ℕ} (hm : n ≤ m) (s : Shape n) (hs : Prove2MeNovelliThibonMonomialProduct.Partition s) : res m n (schur s m) = schur s n := by
  rw [schur_Wd s (sh_anti hs), schur_Wd s (sh_anti hs), ← Wd_restrict m hm (xx n) (fun i hi => by simp [xx, hi]) _ (sh_anti hs) (sh_le s)]
  unfold Wd
  rw [map_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  split_ifs with h
  · have h1 := (mem_SS.1 hf).1 u.1 u.2 h
    have h2 : xx m (f u) = MvPolynomial.X ⟨f u, h1⟩ := by simp only [xx]; rw [dif_pos h1]
    rw [h2, res, MvPolynomial.aeval_X]
  · rw [map_one]

lemma res_mod {n m : ℕ} (hm : n ≤ m) (μ : Shape n) (hs : Antitone (sh μ)) (q : ℝ) (t : ℕ → ℝ) (hq : 0 < q) (ht : ∀ j, 0 < t j) :
    res m n (modified μ m q t) = modified μ n q t := by
  classical
  rw [mod_eq μ hs m q t hq ht, mod_eq μ hs n q t hq ht, map_sum]
  symm
  refine Fintype.sum_of_injective (fun g : Cell μ → Fin n => fun u => Fin.castLE hm (g u)) ?_ _ _ ?_ ?_
  · intro g g' h
    funext u
    exact Fin.castLE_injective hm (congrFun h u)
  · intro f hf
    have : ∃ u, n ≤ (f u).val := by
      by_contra hc
      push Not at hc
      apply hf
      exact ⟨fun u => ⟨(f u).val, hc u⟩, by funext u; rfl⟩
    obtain ⟨u, hu⟩ := this
    rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ u), mul_zero]
    rw [res, MvPolynomial.aeval_X, xx, dif_neg (by omega)]
  · intro g
    rw [map_mul, map_prod]
    congr 1
    · have : exf (fun u => Fin.castLE hm (g u)) = exf g := by
        unfold exf
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rfl
      rw [this, res, MvPolynomial.aeval_C]; rfl
    · refine Finset.prod_congr rfl fun u _ => ?_
      rw [res, MvPolynomial.aeval_X, Fin.val_castLE, xx_val]

lemma cc_exp {n : ℕ} (hn : 1 ≤ n) (μ : Shape n) (hμ : Prove2MeNovelliThibonMonomialProduct.Partition μ) : IsSchurExpansion μ (cc μ) := by
  classical
  unfold IsSchurExpansion
  intro m hm q hq t ht
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e1 := expand_s hn hm μ hμ q t hq ht
  have e2 := congrArg (res (k+1) n) e1
  rw [res_mod hm μ (sh_anti hμ) q t hq ht, map_sum] at e2
  have e3 : ∀ s : Shape n, Prove2MeNovelliThibonMonomialProduct.Partition s → (modified μ (k+1) q t * ALT rho).coeff (fs (al (k+1) (sh s))) = laurentEval (cc μ s) q t := by
    intro s hs
    have h1 : laurentEval (cc μ s) q t = (modified μ n q t * ALT rho).coeff (fs (al n (sh s))) := by
      rw [mod_eq μ (sh_anti hμ) n q t hq ht, ← LEh_cc μ s (MM q t), LEh_apply, laurentEval]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [MM, mul_assoc]
    rw [h1, e2, Finset.sum_mul, MvPolynomial.coeff_sum, Finset.sum_eq_single s]
    · rw [if_pos hs, map_mul, res_schur hm s hs, res, MvPolynomial.aeval_C, mul_assoc, schur_Wd s (sh_anti hs),
        Wd_ALT hn n le_rfl _ (sh_anti hs) (sh_le s), MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
        ALT_coeff _ _ (al_strict _ (sh_anti hs)) (al_strict _ (sh_anti hs)), if_pos rfl, mul_one]
    · intro s' _ hne
      split_ifs with hs'
      · rw [map_mul, res_schur hm s' hs', res, MvPolynomial.aeval_C, mul_assoc, schur_Wd s' (sh_anti hs'),
          Wd_ALT hn n le_rfl _ (sh_anti hs') (sh_le s'), MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
          ALT_coeff _ _ (al_strict _ (sh_anti hs')) (al_strict _ (sh_anti hs)), if_neg, mul_zero]
        intro h
        apply hne
        have := al_inj' le_rfl h
        funext i; exact Fin.ext (congrFun this i)
      · rw [map_zero, zero_mul, MvPolynomial.coeff_zero]
    · simp
  refine e1.trans (Finset.sum_congr rfl fun s _ => ?_)
  by_cases hs : Prove2MeNovelliThibonMonomialProduct.Partition s
  · rw [if_pos hs, if_pos hs, e3 s hs]
  · rw [if_neg hs, if_neg hs]

lemma cc_moment {n : ℕ} (hn : 1 ≤ n) (μ : Shape n) (hμ : Prove2MeNovelliThibonMonomialProduct.Partition μ) (s : Shape n) (hs : Prove2MeNovelliThibonMonomialProduct.Partition s)
    (β : Cell μ → Cell μ → ℤ) (hβ : ∀ u, β u u = 0) (φ : Exponent n → ℤ)
    (hφ : ∀ f : Cell μ → Fin n, φ (exf f) = ∑ u, ∑ v, if f v < f u then β u v else 0) :
    ∑ e ∈ (cc μ s).support, cc μ s e * φ e = (∑ u, ∑ v, β u v) * (verticalTableaux s : ℤ) := by
  have h1 := LEh_cc μ s (fun e => (φ e : ℝ))
  rw [LEh_apply] at h1
  have h2 : ((∑ e ∈ (cc μ s).support, cc μ s e * φ e : ℤ) : ℝ) = (((∑ u, ∑ v, β u v) * (verticalTableaux s : ℤ) : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_natCast, vt_eq s (sh_anti hs)]
    refine Eq.trans ?_ (h1.trans ?_)
    · push_cast; rfl
    · simp only [hφ]
      by_cases h : 2 ≤ n
      · obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        exact moment hk μ (card_cell μ hμ) β hβ (sh s) (sh_anti hs) hs.2
      · have hc : Fintype.card (Cell μ) ≤ 1 := by rw [card_cell μ hμ]; omega
        have hsub := Fintype.card_le_one_iff.1 hc
        have z1 : ∑ u, ∑ v, β u v = 0 := Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
          rw [hsub v u]; exact hβ u
        have z2 : ∀ f : Cell μ → Fin n, (∑ u, ∑ v, if f v < f u then β u v else 0) = 0 := fun f =>
          Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
            rw [hsub v u, hβ u, ite_self]
        simp only [z1, z2]
        simp
  exact_mod_cast h2

end Prove2MeNovelliThibonMonomialProduct.Proof_monomial_product

open Prove2MeNovelliThibonMonomialProduct.Proof_monomial_product

theorem Prove2MeNovelliThibonMonomialProduct.monomial_product (n : ℕ) (hn : 1 ≤ n) (μ : Shape n) (hμ : Partition μ) :
    ∃ c : Shape n → (Exponent n →₀ ℤ), IsSchurExpansion μ c ∧
      ∀ shape : Shape n, Partition shape →
        (∑ e ∈ (c shape).support, c shape e*e.1)=(rowPairs μ : ℤ)*(verticalTableaux shape : ℤ) ∧
        ∀ j : Fin n, (∑ e ∈ (c shape).support, c shape e*e.2 j)=
          (rowSize μ (j.val+1) : ℤ)*(verticalTableaux shape : ℤ) := by
  have hv : ∀ u : Cell μ, ¬ Vert u u := by intro u h; unfold Vert at h; omega
  have ha : ∀ u : Cell μ, ¬ Attacks u u := by intro u h; unfold Attacks at h; omega
  refine ⟨cc μ, cc_exp hn μ hμ, fun s hs => ⟨?_, fun j => ?_⟩⟩
  · rw [← sum_b0 μ (sh_anti hμ)]
    exact cc_moment hn μ hμ s hs b0 (fun u => by simp [b0, hv, ha]) (fun e => e.1) exf_fst
  · rw [← sum_b1 μ (sh_anti hμ) j]
    exact cc_moment hn μ hμ s hs (b1 j) (fun u => by simp [b1, hv]) (fun e => e.2 j) (fun f => exf_snd f j)
