-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosHajnalOrdinalPentagon.Proof_radius_three_and_odd_cycles.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosHajnalOrdinalPentagon

open Prove2MeErdosHajnalOrdinalPentagon

namespace Prove2MeErdosHajnalOrdinalPentagon.Proof_radius_three_and_odd_cycles

noncomputable def KK : Ordinal.{0} := Ordinal.omega 1
noncomputable def LL : Ordinal.{0} := KK ^ Ordinal.omega0

lemma KK_pos : 0 < KK := Ordinal.omega_pos 1
lemma KK_ne : KK ≠ 0 := KK_pos.ne'
lemma omega_lt_KK : Ordinal.omega0 < KK := Ordinal.omega0_lt_omega_one
lemma one_lt_KK : 1 < KK := Ordinal.one_lt_omega0.trans omega_lt_KK
lemma LL_pos : 0 < LL := Ordinal.opow_pos _ KK_pos
lemma LL_ne : LL ≠ 0 := LL_pos.ne'
lemma target_eq : targetOrdinal = LL * KK := by
  unfold targetOrdinal LL KK
  rw [Ordinal.opow_add, Ordinal.opow_one]
lemma KKpow_pos (d : ℕ) : 0 < KK ^ d := pow_pos KK_pos d

lemma countable_Iio_of_lt (j : Ordinal.{0}) (h : j < KK) : (Set.Iio j).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal]
  have : j.card < Cardinal.aleph 1 := by
    rw [← Cardinal.lt_ord, Cardinal.ord_aleph]; exact h
  have h2 : j.card ≤ Cardinal.aleph0 := by
    rw [← Cardinal.succ_aleph0] at this
    exact Order.lt_succ_iff.1 this
  rw [Cardinal.lift_le_aleph0]; exact h2

lemma exists_bound {ι : Type*} [Countable ι] (f : ι → Ordinal.{0}) (hf : ∀ i, f i < KK) :
    ∃ c < KK, ∀ i, f i < c := by
  refine ⟨(⨆ i, f i) + 1, ?_, ?_⟩
  · exact Ordinal.isPrincipal_add_omega 1 (Ordinal.iSup_lt_omega_one hf) one_lt_KK
  · intro i
    have : Small.{0} ι := Countable.toSmall ι
    exact Order.lt_add_one_iff.2 (Ordinal.le_iSup f i)

lemma exists_bound_set {A : Type*} (C : Set A) (hC : C.Countable) (f : A → Ordinal.{0}) :
    ∃ c < KK, ∀ a ∈ C, f a < KK → f a < c := by
  classical
  have := hC.to_subtype
  obtain ⟨c, hc, h⟩ := exists_bound (fun a : C => if f a < KK then f a else 0) (by
    intro a; split_ifs with h
    · exact h
    · exact KK_pos)
  refine ⟨c, hc, fun a ha hfa => ?_⟩
  have := h ⟨a, ha⟩
  simpa [hfa] using this

lemma rec_lemma {A : Type*} (Q : Set A → Ordinal.{0} → A → Prop)
    (h : ∀ C : Set A, C.Countable → ∀ j < KK, ∃ a, Q C j a) :
    ∃ F : Ordinal.{0} → A, ∀ j < KK, Q (F '' Set.Iio j) j (F j) := by
  classical
  obtain ⟨a0, -⟩ := h ∅ Set.countable_empty 0 KK_pos
  have hwf : WellFounded (fun a b : Ordinal.{0} => a < b) := wellFounded_lt
  let G : ∀ j : Ordinal.{0}, (∀ i, i < j → A) → A := fun j prev =>
    if hh : ∃ a, Q {x | ∃ i, ∃ hi : i < j, prev i hi = x} j a then hh.choose else a0
  refine ⟨hwf.fix G, fun j hj => ?_⟩
  have e : {x | ∃ i, ∃ _ : i < j, hwf.fix G i = x} = hwf.fix G '' Set.Iio j := by
    ext x; simp
  have hh : ∃ a, Q {x | ∃ i, ∃ _ : i < j, hwf.fix G i = x} j a := by
    rw [e]
    exact h _ ((countable_Iio_of_lt j hj).image _) j hj
  rw [← e]
  have : hwf.fix G j = hh.choose := by
    conv_lhs => rw [hwf.fix_eq]
    simp only [G]
    rw [dif_pos hh]
  rw [this]
  exact hh.choose_spec

def Emb {W : Type*} [LinearOrder W] (b : Ordinal.{0}) (X : Set W) : Prop :=
  ∃ f : Ordinal.{0} → W, StrictMonoOn f (Set.Iio b) ∧ ∀ i < b, f i ∈ X

lemma Emb.mono {W : Type*} [LinearOrder W] {b c : Ordinal.{0}} {X Y : Set W}
    (h : Emb b X) (hc : c ≤ b) (hXY : X ⊆ Y) : Emb c Y := by
  obtain ⟨f, hf, hX⟩ := h
  exact ⟨f, hf.mono (Set.Iio_subset_Iio hc), fun i hi => hXY (hX i (hi.trans_le hc))⟩

lemma lt_of_div_lt' {a b c : Ordinal.{0}} (h : a / c < b / c) : a < b := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp at h
  · have h1 : a < c * (a / c + 1) := by
      rw [Ordinal.lt_mul_iff_div_lt hc]; exact Order.lt_add_one_iff.2 le_rfl
    exact h1.trans_le ((mul_le_mul_right (Order.add_one_le_of_lt h) c).trans (Ordinal.mul_div_le b c))

lemma div_mono' {a b : Ordinal.{0}} (h : a ≤ b) (c : Ordinal.{0}) : a / c ≤ b / c := by
  by_contra hh
  exact absurd h (not_le.2 (lt_of_div_lt' (not_le.1 hh)))

lemma glue {W : Type*} [LinearOrder W] {b g : Ordinal.{0}} (hb : b ≠ 0) {X : Set W}
    (f : Ordinal.{0} → Ordinal.{0} → W) (h1 : ∀ i < g, StrictMonoOn (f i) (Set.Iio b))
    (h2 : ∀ i < g, ∀ x < b, f i x ∈ X)
    (h3 : ∀ i j, i < j → j < g → ∀ x < b, ∀ y < b, f i x < f j y) : Emb (b * g) X := by
  refine ⟨fun x => f (x / b) (x % b), ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' := (Ordinal.lt_mul_iff_div_lt hb).1 hx
    have hy' := (Ordinal.lt_mul_iff_div_lt hb).1 hy
    rcases lt_or_eq_of_le (div_mono' hxy.le b) with h | h
    · exact h3 _ _ h hy' _ (Ordinal.mod_lt _ hb) _ (Ordinal.mod_lt _ hb)
    · dsimp only
      rw [h]
      refine h1 _ hy' (Ordinal.mod_lt _ hb) (Ordinal.mod_lt _ hb) ?_
      rw [← Ordinal.div_add_mod x b, ← Ordinal.div_add_mod y b, h] at hxy
      exact (add_lt_add_iff_left _).1 hxy
  · intro x hx
    exact h2 _ ((Ordinal.lt_mul_iff_div_lt hb).1 hx) _ (Ordinal.mod_lt _ hb)

lemma color_pow (d : ℕ) : ∀ c : Ordinal.{0} → ℕ, ∃ n, Emb (KK ^ d) {x | x < KK ^ d ∧ c x = n} := by
  induction d with
  | zero =>
    intro c
    refine ⟨c 0, fun x => x, fun x _ y _ h => h, fun i hi => ?_⟩
    have : i = 0 := by simpa using hi
    subst this
    simp
  | succ d ih =>
    intro c
    choose n hn using fun i : Ordinal.{0} => ih (fun x => c (KK ^ d * i + x))
    have hun : ∃ m, ∀ b < KK, ∃ i < KK, b ≤ i ∧ n i = m := by
      by_contra hcon
      push Not at hcon
      choose b hb hb' using hcon
      obtain ⟨u, hu, hu'⟩ := exists_bound b hb
      exact hb' (n u) u hu (hu' _).le rfl
    obtain ⟨m, hm⟩ := hun
    refine ⟨m, ?_⟩
    obtain ⟨e, he⟩ := rec_lemma (A := Ordinal.{0})
      (fun C _ a => a < KK ∧ n a = m ∧ ∀ x ∈ C, x < KK → x < a) (by
        intro C hC j _
        obtain ⟨u, hu, hu'⟩ := exists_bound_set C hC id
        obtain ⟨i, hi, hui, hni⟩ := hm u hu
        exact ⟨i, hi, hni, fun x hx hxk => (hu' x hx hxk).trans_le hui⟩)
    choose f hf hf' using hn
    have hp : KK ^ d ≠ 0 := (KKpow_pos d).ne'
    rw [pow_succ]
    refine glue hp (fun i x => KK ^ d * e i + f (e i) x) ?_ ?_ ?_
    · intro i hi x hx y hy hxy
      exact (add_lt_add_iff_left _).2 (hf _ hx hy hxy)
    · intro i hi x hx
      have h1 := hf' (e i) x hx
      have h2 := he i hi
      refine ⟨?_, ?_⟩
      · rw [Ordinal.lt_mul_iff_div_lt hp, Ordinal.mul_add_div _ hp, Ordinal.div_eq_zero_of_lt h1.1,
          add_zero]
        exact h2.1
      · exact h1.2.trans h2.2.1
    · intro i j hij hj x hx y hy
      have h1 := hf' (e i) x hx
      have h1' := hf' (e j) y hy
      have h2 := (he j hj).2.2 (e i) ⟨i, hij, rfl⟩ (he i (hij.trans hj)).1
      apply lt_of_div_lt' (c := KK ^ d)
      rw [Ordinal.mul_add_div _ hp, Ordinal.div_eq_zero_of_lt h1.1,
        Ordinal.mul_add_div _ hp, Ordinal.div_eq_zero_of_lt h1'.1]
      simpa using h2

lemma emb_union {W : Type*} [LinearOrder W] {ι : Type*} [Countable ι] {d : ℕ} {X : Set W}
    (h : Emb (KK ^ d) X) (Y : ι → Set W) (hY : ∀ x ∈ X, ∃ n, x ∈ Y n) :
    ∃ n, Emb (KK ^ d) (X ∩ Y n) := by
  classical
  obtain ⟨f, hf, hfX⟩ := h
  have hi0 : Nonempty ι := ⟨(hY _ (hfX 0 (KKpow_pos d))).choose⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat ι
  have : ∀ x, ∃ n, x < KK ^ d → f x ∈ Y (g n) := by
    intro x
    by_cases hx : x < KK ^ d
    · obtain ⟨i, hi⟩ := hY _ (hfX x hx)
      obtain ⟨n, rfl⟩ := hg i
      exact ⟨n, fun _ => hi⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose c hc using this
  obtain ⟨n, u, hu, hu'⟩ := color_pow d c
  refine ⟨g n, fun x => f (u x), ?_, ?_⟩
  · intro x hx y hy hxy
    exact hf (hu' x hx).1 (hu' y hy).1 (hu hx hy hxy)
  · intro x hx
    obtain ⟨h1, h2⟩ := hu' x hx
    exact ⟨hfX _ h1, h2 ▸ hc _ h1⟩

lemma lt_LL_iff (x : Ordinal.{0}) : x < LL ↔ ∃ n : ℕ, x < KK ^ n := by
  unfold LL
  rw [Ordinal.lt_opow_of_isSuccLimit KK_ne Ordinal.isSuccLimit_omega0]
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hc
    exact ⟨n, by rwa [Ordinal.opow_natCast] at h⟩
  · rintro ⟨n, h⟩
    exact ⟨n, Ordinal.natCast_lt_omega0 n, by rwa [Ordinal.opow_natCast]⟩

noncomputable def col (v : Vertex) : Ordinal.{0} := v.1 / LL

lemma col_lt (v : Vertex) : col v < KK := by
  have := v.2.trans_eq target_eq
  exact (Ordinal.lt_mul_iff_div_lt LL_ne).1 this

lemma lt_of_col_lt {v w : Vertex} (h : col v < col w) : v < w :=
  Subtype.coe_lt_coe.1 (lt_of_div_lt' h)

def Dcol (i : Ordinal.{0}) : Set Vertex := {v | col v = i}

def Full (X : Set Vertex) : Prop := ∃ f : Vertex → Vertex, StrictMono f ∧ ∀ i, f i ∈ X

lemma full_of_blocks (S : Ordinal.{0} → Set Vertex)
    (h1 : ∀ j < KK, ∀ n : ℕ, j % Ordinal.omega0 = n → Emb (KK ^ n) (S j))
    (h2 : ∀ i j, i < j → j < KK → ∀ x ∈ S i, ∀ y ∈ S j, x < y) :
    Full {x | ∃ j < KK, x ∈ S j} := by
  classical
  have hw : (Ordinal.omega0 : Ordinal.{0}) ≠ 0 := Ordinal.omega0_ne_zero
  have hex : ∀ x : Ordinal.{0}, ∃ n : ℕ, x < LL → x < KK ^ n := by
    intro x
    by_cases hx : x < LL
    · obtain ⟨n, hn⟩ := (lt_LL_iff x).1 hx
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hx⟩
  let N : Ordinal.{0} → ℕ := fun x => Nat.find (hex x)
  have hN : ∀ x < LL, x < KK ^ N x := fun x hx => Nat.find_spec (hex x) hx
  have hNm : ∀ x y, x ≤ y → y < LL → N x ≤ N y := by
    intro x y hxy hy
    exact Nat.find_min' (hex x) (fun _ => hxy.trans_lt (hN y hy))
  let J : Vertex → Ordinal.{0} := fun v => Ordinal.omega0 * col v + (N (v.1 % LL) : ℕ)
  have hJ : ∀ v, J v < KK := by
    intro v
    refine Ordinal.isPrincipal_add_omega 1 (Ordinal.isPrincipal_mul_omega 1 omega_lt_KK (col_lt v)) ?_
    exact (Ordinal.natCast_lt_omega0 _).trans omega_lt_KK
  have hJm : ∀ v, J v % Ordinal.omega0 = (N (v.1 % LL) : ℕ) := by
    intro v
    simp only [J]
    rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (Ordinal.natCast_lt_omega0 _)]
  have hJd : ∀ v, J v / Ordinal.omega0 = col v := by
    intro v
    simp only [J]
    rw [Ordinal.mul_add_div _ hw, Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 _), add_zero]
  have hF : ∀ v : Vertex, ∃ f : Ordinal.{0} → Vertex, True := fun v => ⟨fun _ => v, trivial⟩
  have hE : ∀ j : Ordinal.{0}, ∃ f : Ordinal.{0} → Vertex, j < KK → ∀ n : ℕ, j % Ordinal.omega0 = n →
      StrictMonoOn f (Set.Iio (KK ^ n)) ∧ ∀ i < KK ^ n, f i ∈ S j := by
    intro j
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt j hw)
    by_cases hj : j < KK
    · obtain ⟨f, hf⟩ := h1 j hj n hn
      refine ⟨f, fun _ m hm => ?_⟩
      have : n = m := by rw [hn] at hm; exact_mod_cast hm
      subst this
      exact hf
    · obtain ⟨f, hf⟩ := h1 0 KK_pos 0 (by simp)
      exact ⟨f, fun h => absurd h hj⟩
  choose f hf using hE
  have hr : ∀ v : Vertex, v.1 % LL < KK ^ N (v.1 % LL) := fun v => hN _ (Ordinal.mod_lt _ LL_ne)
  have hmem : ∀ v, f (J v) (v.1 % LL) ∈ S (J v) := fun v => (hf _ (hJ v) _ (hJm v)).2 _ (hr v)
  refine ⟨fun v => f (J v) (v.1 % LL), ?_, fun v => ⟨J v, hJ v, hmem v⟩⟩
  intro v w hvw
  have hvw' : v.1 < w.1 := hvw
  have key : J v < J w ∨ (J v = J w ∧ v.1 % LL < w.1 % LL) := by
    rcases lt_or_eq_of_le (div_mono' hvw'.le LL) with h | h
    · left
      apply lt_of_div_lt' (c := Ordinal.omega0)
      rw [hJd, hJd]; exact h
    · have hm : v.1 % LL < w.1 % LL := by
        rw [← Ordinal.div_add_mod v.1 LL, ← Ordinal.div_add_mod w.1 LL, h] at hvw'
        exact (add_lt_add_iff_left _).1 hvw'
      have hn := hNm _ _ hm.le (Ordinal.mod_lt _ LL_ne)
      have hc : col v = col w := h
      rcases lt_or_eq_of_le hn with h' | h'
      · left
        simp only [J]
        rw [hc]
        exact (add_lt_add_iff_left _).2 (by exact_mod_cast h')
      · right
        refine ⟨?_, hm⟩
        simp only [J]
        rw [hc, h']
  rcases key with h | ⟨h, hm⟩
  · exact h2 _ _ h (hJ w) _ (hmem v) _ (hmem w)
  · have h3 := (hf _ (hJ w) _ (hJm w)).1
    have h4 := hr v
    have h5 : N (v.1 % LL) = N (w.1 % LL) := by
      have := hJm v
      rw [h, hJm w] at this
      exact_mod_cast this.symm
    dsimp only
    rw [h]
    exact h3 (by rw [← h5]; exact h4) (hr w) hm

def Idl (d : ℕ) (X : Set Vertex) : Prop :=
  ∃ c < KK, ∀ i < KK, c ≤ i → ¬ Emb (KK ^ d) (X ∩ Dcol i)

lemma KKpow_le {d e : ℕ} (h : d ≤ e) : KK ^ d ≤ KK ^ e :=
  pow_le_pow_right₀ one_lt_KK.le h

lemma Idl.mono {d e : ℕ} {X Y : Set Vertex} (h : Idl d X) (hde : d ≤ e) (hY : Y ⊆ X) : Idl e Y := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, fun i hi hci hE => h i hi hci (hE.mono (KKpow_le hde)
    (Set.inter_subset_inter_left _ hY))⟩

lemma Idl.union {ι : Type*} [Countable ι] {d : ℕ} {X : Set Vertex} (Y : ι → Set Vertex)
    (hY : ∀ x ∈ X, ∃ n, x ∈ Y n) (h : ∀ n, Idl d (Y n)) : Idl d X := by
  choose c hc h using h
  obtain ⟨u, hu, hu'⟩ := exists_bound c hc
  refine ⟨u, hu, fun i hi hui hE => ?_⟩
  obtain ⟨n, hn⟩ := emb_union hE Y (fun x hx => hY x hx.1)
  exact h n i hi ((hu' n).le.trans hui) (hn.mono le_rfl (fun x hx => ⟨hx.2, hx.1.2⟩))

lemma full_of_not_Idl (X : Set Vertex) (h : ∀ d, ¬ Idl d X) : Full X := by
  have h' : ∀ d : ℕ, ∀ c < KK, ∃ i < KK, c ≤ i ∧ Emb (KK ^ d) (X ∩ Dcol i) := by
    intro d c hc
    by_contra hcon
    push Not at hcon
    exact h d ⟨c, hc, hcon⟩
  obtain ⟨F, hF⟩ := rec_lemma (A := Ordinal.{0})
    (fun C j a => a < KK ∧ (∀ n : ℕ, j % Ordinal.omega0 = n → Emb (KK ^ n) (X ∩ Dcol a)) ∧
      ∀ x ∈ C, x < KK → x < a) (by
      intro C hC j _
      obtain ⟨u, hu, hu'⟩ := exists_bound_set C hC id
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt j Ordinal.omega0_ne_zero)
      obtain ⟨i, hi, hui, hE⟩ := h' n u hu
      refine ⟨i, hi, ?_, fun x hx hxk => (hu' x hx hxk).trans_le hui⟩
      intro m hm
      have : n = m := by rw [hn] at hm; exact_mod_cast hm
      exact this ▸ hE)
  obtain ⟨f, hf, hf'⟩ := full_of_blocks (fun j => X ∩ Dcol (F j)) (fun j hj => (hF j hj).2.1) (by
    intro i j hij hj x hx y hy
    apply lt_of_col_lt
    rw [show col x = F i from hx.2, show col y = F j from hy.2]
    exact (hF j hj).2.2 _ ⟨i, hij, rfl⟩ (hF i (hij.trans hj)).1)
  exact ⟨f, hf, fun i => by obtain ⟨j, _, h⟩ := hf' i; exact h.1⟩

def Bll (G : SimpleGraph Vertex) (r : ℕ∞) (v : Vertex) : Set Vertex := {w | G.edist v w ≤ r}
def Ind (G : SimpleGraph Vertex) (S : Set Vertex) : Prop := ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

lemma Bll_step (G : SimpleGraph Vertex) {r s : ℕ∞} (hrs : r + 1 ≤ s) {v x y : Vertex}
    (hx : x ∈ Bll G r v) (h : G.Adj x y) : y ∈ Bll G s v := by
  have h1 : G.edist x y = 1 := SimpleGraph.edist_eq_one_iff_adj.2 h
  have h2 : G.edist v y ≤ G.edist v x + G.edist x y := SimpleGraph.edist_triangle
  rw [h1] at h2
  exact h2.trans ((add_le_add_left (show G.edist v x ≤ r from hx) 1).trans hrs)

lemma Bll_self (G : SimpleGraph Vertex) (r : ℕ∞) (v : Vertex) : v ∈ Bll G r v := by
  simp [Bll]

lemma block_div (e : ℕ) (b x : Ordinal.{0}) (hx : x < KK ^ e) : (KK ^ e * b + x) / LL = b / LL := by
  have hp : KK ^ e ≠ 0 := (KKpow_pos e).ne'
  have h1 : KK ^ e * LL = LL := by
    unfold LL
    rw [← Ordinal.opow_natCast, ← Ordinal.opow_add,
      Ordinal.isPrincipal_add_omega0.add_eq_right (Ordinal.natCast_lt_omega0 e)]
  have h2 : KK ^ e * (b % LL) + x < LL := by
    obtain ⟨n, hn⟩ := (lt_LL_iff _).1 (Ordinal.mod_lt b LL_ne)
    refine (lt_LL_iff _).2 ⟨e + n, ?_⟩
    rw [pow_add, Ordinal.lt_mul_iff_div_lt hp, Ordinal.mul_add_div _ hp, Ordinal.div_eq_zero_of_lt hx,
      add_zero]
    exact hn
  have h3 : KK ^ e * b + x = LL * (b / LL) + (KK ^ e * (b % LL) + x) := by
    conv_lhs => rw [← Ordinal.div_add_mod b LL]
    rw [mul_add, ← mul_assoc, h1, add_assoc]
  rw [h3, Ordinal.mul_add_div _ LL_ne, Ordinal.div_eq_zero_of_lt h2, add_zero]

lemma lt_target_iff (x : Ordinal.{0}) : x < targetOrdinal ↔ x / LL < KK := by
  rw [target_eq, Ordinal.lt_mul_iff_div_lt LL_ne]

lemma exists_enum : ∃ h : Ordinal.{0} → Vertex, ∀ v, ∃ j < KK, h j = v := by
  have hc : Cardinal.mk Vertex ≤ Cardinal.mk (Set.Iio KK) := by
    change Cardinal.mk (Set.Iio (Ordinal.omega 1 ^ (Ordinal.omega0 + 1) : Ordinal.{0})) ≤
      Cardinal.mk (Set.Iio (Ordinal.omega 1 : Ordinal.{0}))
    rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, Cardinal.lift_le]
    refine (Ordinal.card_opow_le_of_omega0_le_left (Ordinal.omega0_le_omega 1) _).trans ?_
    refine max_le le_rfl ?_
    have : (Ordinal.omega0 + 1 : Ordinal.{0}).card ≤ Cardinal.aleph0 := by simp
    refine this.trans ?_
    simp
  obtain ⟨g⟩ := (Cardinal.le_def _ _).1 hc
  have : Nonempty Vertex := ⟨⟨0, (lt_target_iff 0).2 (by simpa using KK_pos)⟩⟩
  refine ⟨Function.invFun (fun v => (g v).1), fun v => ⟨(g v).1, (g v).2, ?_⟩⟩
  exact Function.leftInverse_invFun (fun a b h => g.injective (Subtype.ext h)) v

lemma caseA (G : SimpleGraph Vertex) (e : ℕ) (c : Ordinal.{0}) (hc : c < KK)
    (hA : ∀ i < KK, c ≤ i → ∀ w, ¬ Emb (KK ^ e) ({x | G.Adj w x} ∩ Dcol i)) :
    HasFullIndependentSet G := by
  classical
  have hp : KK ^ e ≠ 0 := (KKpow_pos e).ne'
  obtain ⟨h, hh⟩ := exists_enum
  have hbd : ∀ v : Vertex, (LL * c + v.1) / LL = c + col v := fun v => Ordinal.mul_add_div _ LL_ne _
  have hbd' : ∀ v : Vertex, c + col v < KK := fun v =>
    Ordinal.isPrincipal_add_omega 1 hc (col_lt v)
  obtain ⟨F, hF⟩ := rec_lemma (A := Vertex) (fun C j a =>
    (∃ x < KK ^ e, a.1 = KK ^ e * (LL * c + (h j).1) + x) ∧ ∀ w ∈ C, ¬ G.Adj w a) (by
      intro C hC j _
      by_contra hcon
      push Not at hcon
      let X : Set Vertex := {a | ∃ x < KK ^ e, a.1 = KK ^ e * (LL * c + (h j).1) + x}
      have hlt : ∀ x < KK ^ e, KK ^ e * (LL * c + (h j).1) + x < targetOrdinal := by
        intro x hx
        rw [lt_target_iff, block_div e _ x hx, hbd]
        exact hbd' _
      have hX : Emb (KK ^ e) X := by
        refine ⟨fun x => if hx : x < KK ^ e then ⟨_, hlt x hx⟩ else h 0, ?_, ?_⟩
        · intro x hx y hy hxy
          have hx' : x < KK ^ e := hx
          have hy' : y < KK ^ e := hy
          simp only [hx', hy', dif_pos]
          exact Subtype.mk_lt_mk.2 ((add_lt_add_iff_left _).2 hxy)
        · intro x hx
          simp only [hx, dif_pos]
          exact ⟨x, hx, rfl⟩
      have := hC.to_subtype
      obtain ⟨w, hw⟩ := emb_union hX (fun w : C => {x | G.Adj w.1 x}) (by
        intro a ha
        obtain ⟨w, hw, hw'⟩ := hcon a ha
        exact ⟨⟨w, hw⟩, hw'⟩)
      refine hA (c + col (h j)) (hbd' _) le_self_add w.1 (hw.mono le_rfl ?_)
      rintro a ⟨⟨x, hx, ha⟩, h2⟩
      refine ⟨h2, ?_⟩
      change a.1 / LL = _
      rw [ha, block_div e _ x hx, hbd])
  choose J hJ hJ' using hh
  refine ⟨fun v => F (J v), ?_, ?_⟩
  · intro v w hvw
    obtain ⟨x, hx, hx'⟩ := (hF _ (hJ v)).1
    obtain ⟨y, hy, hy'⟩ := (hF _ (hJ w)).1
    apply Subtype.coe_lt_coe.1
    apply lt_of_div_lt' (c := KK ^ e)
    rw [hx', hy', Ordinal.mul_add_div _ hp, Ordinal.mul_add_div _ hp, Ordinal.div_eq_zero_of_lt hx,
      Ordinal.div_eq_zero_of_lt hy, hJ', hJ', add_zero, add_zero]
    exact (add_lt_add_iff_left _).2 hvw
  · intro v w hadj
    rcases lt_trichotomy (J v) (J w) with h1 | h1 | h1
    · exact (hF _ (hJ w)).2 _ ⟨_, h1, rfl⟩ hadj
    · dsimp only at hadj; rw [h1] at hadj; exact G.loopless.irrefl _ hadj
    · exact (hF _ (hJ v)).2 _ ⟨_, h1, rfl⟩ hadj.symm

lemma exists_color (G : SimpleGraph Vertex) (v : Vertex)
    (h : FinitelyColorableRadiusThreeBall G v) : ∃ n : ℕ, ∃ c : Vertex → ℕ,
      (∀ x ∈ Bll G 3 v, c x < n) ∧ ∀ x ∈ Bll G 3 v, ∀ y ∈ Bll G 3 v, G.Adj x y → c x ≠ c y := by
  classical
  obtain ⟨n, ⟨C⟩⟩ := h
  refine ⟨n, fun x => if hx : x ∈ Bll G 3 v then (C ⟨x, hx⟩ : Fin n).1 else 0, ?_, ?_⟩
  · intro x hx
    simp only [hx, dif_pos]
    exact (C ⟨x, hx⟩ : Fin n).2
  · intro x hx y hy hadj
    simp only [hx, hy, dif_pos]
    intro he
    have hv : (G.induce {w : Vertex | G.edist v w ≤ 3}).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
    exact C.valid hv (Fin.ext he)

lemma caseB (G : SimpleGraph Vertex) (hcol : ∀ v, FinitelyColorableRadiusThreeBall G v) (d : ℕ)
    (hd : ∀ v, Idl d (Bll G 2 v))
    (hB : ∀ e : ℕ, ∀ c < KK, ∃ i < KK, c ≤ i ∧ ∃ w, Emb (KK ^ e) ({x | G.Adj w x} ∩ Dcol i)) :
    HasFullIndependentSet G := by
  classical
  choose cut hcut hcut' using hd
  have hN3 : ∀ w x, G.Adj w x → x ∈ Bll G 3 w := fun w x h =>
    Bll_step G (r := 2) (by norm_num) (Bll_self G 2 w) h
  obtain ⟨F, hF⟩ := rec_lemma (A := Ordinal.{0} × Vertex × Set Vertex) (fun C j a =>
    a.1 < KK ∧ a.2.2 ⊆ Dcol a.1 ∧ a.2.2 ⊆ {x | G.Adj a.2.1 x} ∧ Ind G a.2.2 ∧
    (∀ n : ℕ, j % Ordinal.omega0 = n → Emb (KK ^ n) a.2.2) ∧
    ∀ x ∈ C, (x.1 < KK → x.1 < a.1) ∧ ∀ y ∈ a.2.2, y ∉ Bll G 2 x.2.1) (by
      intro C hC j _
      obtain ⟨u1, hu1, hu1'⟩ := exists_bound_set C hC (fun x => x.1)
      obtain ⟨u2, hu2, hu2'⟩ := exists_bound_set C hC (fun x => cut x.2.1)
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt j Ordinal.omega0_ne_zero)
      obtain ⟨i, hi, hui, w, hE⟩ := hB (n + d) (max u1 u2) (max_lt hu1 hu2)
      obtain ⟨N, c, hc1, hc2⟩ := exists_color G w (hcol w)
      have := hC.to_subtype
      obtain ⟨k, hk⟩ := emb_union hE (fun k : C ⊕ ℕ => Sum.elim (fun x : C => Bll G 2 x.1.2.1)
        (fun k => {y | c y = k ∧ ∀ x ∈ C, y ∉ Bll G 2 x.2.1}) k) (by
          intro y hy
          by_cases hh : ∃ x ∈ C, y ∈ Bll G 2 x.2.1
          · obtain ⟨x, hx, hx'⟩ := hh
            exact ⟨Sum.inl ⟨x, hx⟩, hx'⟩
          · push Not at hh
            exact ⟨Sum.inr (c y), rfl, hh⟩)
      rcases k with x | k
      · exfalso
        refine hcut' x.1.2.1 i hi ?_ (hk.mono (KKpow_le (Nat.le_add_left d n)) (fun y hy => ⟨hy.2, hy.1.2⟩))
        exact ((hu2' x.1 x.2 (hcut _)).le.trans (le_max_right _ _)).trans hui
      · refine ⟨(i, w, ({x | G.Adj w x} ∩ Dcol i) ∩ {y | c y = k ∧ ∀ x ∈ C, y ∉ Bll G 2 x.2.1}), hi, fun y hy => hy.1.2, fun y hy => hy.1.1, ?_, ?_, ?_⟩
        rotate_left 1
        · intro m hm
          have : n = m := by rw [hn] at hm; exact_mod_cast hm
          subst this
          exact hk.mono (KKpow_le (Nat.le_add_right n d)) subset_rfl
        · intro x hx
          exact ⟨fun hxk => (hu1' x hx hxk).trans_le ((le_max_left _ _).trans hui),
            fun y hy => hy.2.2 x hx⟩
        · intro x hx y hy hadj
          exact hc2 x (hN3 _ _ hx.1.1) y (hN3 _ _ hy.1.1) hadj (hx.2.1.trans hy.2.1.symm))
  obtain ⟨f, hf, hf'⟩ := full_of_blocks (fun j => (F j).2.2) (fun j hj => (hF j hj).2.2.2.2.1) (by
    intro i j hij hj x hx y hy
    have hi := hij.trans hj
    apply lt_of_col_lt
    rw [show col x = (F i).1 from (hF i hi).2.1 hx, show col y = (F j).1 from (hF j hj).2.1 hy]
    exact ((hF j hj).2.2.2.2.2 _ ⟨i, hij, rfl⟩).1 (hF i hi).1)
  have key : ∀ i j, i < j → j < KK → ∀ x ∈ (F i).2.2, ∀ y ∈ (F j).2.2, ¬ G.Adj x y := by
    intro i j hij hj x hx y hy hadj
    have hi := hij.trans hj
    refine ((hF j hj).2.2.2.2.2 _ ⟨i, hij, rfl⟩).2 y hy ?_
    have h1 : G.Adj (F i).2.1 x := (hF i hi).2.2.1 hx
    exact Bll_step G (r := 1) (by norm_num)
      (Bll_step G (r := 0) (by norm_num) (Bll_self G 0 _) h1) hadj
  refine ⟨f, hf, fun v w hadj => ?_⟩
  obtain ⟨i, hi, hx⟩ := hf' v
  obtain ⟨j, hj, hy⟩ := hf' w
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact key i j h1 hj _ hx _ hy hadj
  · subst h1; exact (hF i hi).2.2.2.1 _ hx _ hy hadj
  · exact key j i h1 hi _ hy _ hx hadj.symm

lemma ball_part (G : SimpleGraph Vertex) (hcol : ∀ v, FinitelyColorableRadiusThreeBall G v) :
    HasFullIndependentSet G := by
  classical
  by_contra hno
  have hNF : ∀ S, Ind G S → ∃ d, Idl d S := by
    intro S hS
    by_contra hcon
    push Not at hcon
    obtain ⟨f, hf, hf'⟩ := full_of_not_Idl S hcon
    exact hno ⟨f, hf, fun i j => hS _ (hf' i) _ (hf' j)⟩
  have h3 : ∀ v, ∃ m, Idl m (Bll G 3 v) := by
    intro v
    obtain ⟨n, c, hc1, hc2⟩ := exists_color G v (hcol v)
    choose m hm using fun k : ℕ => hNF {x | x ∈ Bll G 3 v ∧ c x = k} (by
      intro x hx y hy hadj
      exact hc2 x hx.1 y hy.1 hadj (hx.2.trans hy.2.symm))
    refine ⟨(Finset.range n).sup m, ?_⟩
    refine Idl.union (ι := Fin n) (fun k => {x | x ∈ Bll G 3 v ∧ c x = k.1})
      (fun x hx => ⟨⟨c x, hc1 x hx⟩, hx, rfl⟩) (fun k => ?_)
    exact (hm k.1).mono (Finset.le_sup (f := m) (Finset.mem_range.2 k.2)) subset_rfl
  choose m hm using h3
  have h2 : ∃ d, ∀ v, Idl d (Bll G 2 v) := by
    by_contra hcon
    push Not at hcon
    choose vd hvd using hcon
    let φ : ℕ → ℕ := fun n => Nat.rec 0 (fun _ p => max p (m (vd p)) + 1) n
    have hφs : ∀ n, φ (n + 1) = max (φ n) (m (vd (φ n))) + 1 := fun n => rfl
    have hφm : StrictMono φ := strictMono_nat_of_lt_succ (fun n => by
      rw [hφs]; exact Nat.lt_succ_of_le (le_max_left _ _))
    have hφ : ∀ s j, s < j → m (vd (φ s)) ≤ φ j := by
      intro s j hsj
      refine le_trans ?_ (hφm.monotone (Nat.succ_le_of_lt hsj))
      rw [Nat.succ_eq_add_one, hφs]
      exact (le_max_right _ _).trans (Nat.le_succ _)
    have hS : ∀ j, ∃ S : Set Vertex, Ind G S ∧ S ⊆ Bll G 2 (vd (φ j)) ∧
        (∀ s < j, ∀ x ∈ S, x ∉ Bll G 3 (vd (φ s))) ∧ ¬ Idl (φ j) S := by
      intro j
      by_contra hcon
      push Not at hcon
      obtain ⟨n, c, hc1, hc2⟩ := exists_color G (vd (φ j)) (hcol _)
      have h23 : ∀ x, x ∈ Bll G 2 (vd (φ j)) → x ∈ Bll G 3 (vd (φ j)) := fun x hx =>
        le_trans (show G.edist _ x ≤ 2 from hx) (by norm_num)
      refine hvd (φ j) (Idl.union (ι := Fin j ⊕ ℕ) (fun k => Sum.elim
        (fun s : Fin j => Bll G 3 (vd (φ s.1)))
        (fun k => {x | x ∈ Bll G 2 (vd (φ j)) ∧ c x = k ∧ ∀ s < j, x ∉ Bll G 3 (vd (φ s))}) k) ?_ ?_)
      · intro x hx
        by_cases hh : ∃ s < j, x ∈ Bll G 3 (vd (φ s))
        · obtain ⟨s, hs, hs'⟩ := hh
          exact ⟨Sum.inl ⟨s, hs⟩, hs'⟩
        · push Not at hh
          exact ⟨Sum.inr (c x), hx, rfl, hh⟩
      · rintro (s | k)
        · exact (hm _).mono (hφ s.1 j s.2) subset_rfl
        · refine hcon _ ?_ (fun x hx => hx.1) (fun s hs x hx => hx.2.2 s hs)
          intro x hx y hy hadj
          exact hc2 x (h23 _ hx.1) y (h23 _ hy.1) hadj (hx.2.1.trans hy.2.1.symm)
    choose S hS1 hS2 hS3 hS4 using hS
    have key : ∀ i j, i < j → ∀ x ∈ S i, ∀ y ∈ S j, ¬ G.Adj x y := by
      intro i j hij x hx y hy hadj
      exact hS3 j i hij y hy (Bll_step G (r := 2) (by norm_num) (hS2 i hx) hadj)
    obtain ⟨d, hd⟩ := hNF (⋃ j, S j) (by
      intro x hx y hy hadj
      obtain ⟨i, hx⟩ := Set.mem_iUnion.1 hx
      obtain ⟨j, hy⟩ := Set.mem_iUnion.1 hy
      rcases lt_trichotomy i j with h1 | h1 | h1
      · exact key i j h1 _ hx _ hy hadj
      · subst h1; exact hS1 i _ hx _ hy hadj
      · exact key j i h1 _ hy _ hx hadj.symm)
    exact hS4 d (hd.mono hφm.le_apply (Set.subset_iUnion S d))
  obtain ⟨d, hd⟩ := h2
  by_cases hB : ∀ e : ℕ, ∀ c < KK, ∃ i < KK, c ≤ i ∧
      ∃ w, Emb (KK ^ e) ({x | G.Adj w x} ∩ Dcol i)
  · exact hno (caseB G hcol d hd hB)
  · push Not at hB
    obtain ⟨e, c, hc, hA⟩ := hB
    exact hno (caseA G e c hc hA)

lemma path_of_seq {V : Type*} (G : SimpleGraph V) (g : ℕ → V) (n : ℕ)
    (hadj : ∀ i < n, G.Adj (g i) (g (i + 1)))
    (hinj : ∀ i j, i < j → j ≤ n → g i ≠ g j) : ∀ k ≤ n, ∃ p : G.Walk (g 0) (g k),
      p.IsPath ∧ p.length = k ∧ (∀ x ∈ p.support, ∃ i ≤ k, x = g i) ∧
      (∀ e ∈ p.edges, ∃ i < k, e = s(g i, g (i + 1))) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨SimpleGraph.Walk.nil, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨p, h1, h2, h3, h4⟩ := ih (by omega)
    refine ⟨p.concat (hadj k (by omega)), ?_, ?_, ?_, ?_⟩
    · refine h1.concat ?_ _
      intro hmem
      obtain ⟨i, hi, he⟩ := h3 _ hmem
      exact hinj i (k + 1) (by omega) hk he.symm
    · simp [h2]
    · intro x hx
      rw [SimpleGraph.Walk.support_concat] at hx
      simp only [List.concat_eq_append, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · obtain ⟨i, hi, he⟩ := h3 _ hx
        exact ⟨i, by omega, he⟩
      · exact ⟨k + 1, le_rfl, hx⟩
    · intro e he
      rw [SimpleGraph.Walk.edges_concat] at he
      simp only [List.concat_eq_append, List.mem_append, List.mem_singleton] at he
      rcases he with he | he
      · obtain ⟨i, hi, he⟩ := h4 _ he
        exact ⟨i, by omega, he⟩
      · exact ⟨k, by omega, he⟩

lemma cycle_of_seq {V : Type*} (G : SimpleGraph V) (g : ℕ → V) (n : ℕ) (hn : 2 ≤ n)
    (hadj : ∀ i < n, G.Adj (g i) (g (i + 1)))
    (hinj : ∀ i j, i < j → j ≤ n → g i ≠ g j) (hc : G.Adj (g n) (g 0)) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = n + 1 := by
  obtain ⟨p, h1, h2, h3, h4⟩ := path_of_seq G g n hadj hinj n le_rfl
  refine ⟨g n, SimpleGraph.Walk.cons hc p, ?_, by simp [h2]⟩
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨h1, fun hmem => ?_⟩
  obtain ⟨i, hi, he⟩ := h4 _ hmem
  rw [Sym2.eq_iff] at he
  rcases he with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · exact hinj i n hi le_rfl h5.symm
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact hinj 1 n (by omega) le_rfl h5.symm
    · exact hinj 0 i h0 (by omega) h6

lemma exists_parent {V : Type*} (G : SimpleGraph V) (v x : V) (hr : G.Reachable v x)
    (h0 : 0 < G.dist v x) : ∃ y, G.Adj x y ∧ G.dist v y + 1 = G.dist v x ∧ G.Reachable v y := by
  obtain ⟨p, hp⟩ := hr.symm.exists_walk_length_eq_dist
  rw [SimpleGraph.dist_comm] at hp
  cases p with
  | nil => simp at h0
  | @cons _ y _ h q =>
    have hry : G.Reachable v y := ⟨q.reverse⟩
    refine ⟨y, h, ?_, hry⟩
    have h1 : G.dist v y ≤ q.length := by
      have := SimpleGraph.dist_le q.reverse
      simpa using this
    obtain ⟨q', hq'⟩ := hry.exists_walk_length_eq_dist
    have h2 := SimpleGraph.dist_le (q'.concat h.symm)
    rw [SimpleGraph.Walk.length_concat, hq'] at h2
    rw [SimpleGraph.Walk.length_cons] at hp
    omega

lemma exists_rank {V : Type*} (R : V → V → Prop) (l : ℕ)
    (h : ¬ ∃ f : ℕ → V, ∀ i < l, R (f i) (f (i + 1))) :
    ∃ c : V → ℕ, (∀ x, c x ≤ l) ∧ ∀ x y, R x y → c x < c y := by
  classical
  let Ch : V → ℕ → Prop := fun x n => ∃ f : ℕ → V, f n = x ∧ ∀ i < n, R (f i) (f (i + 1))
  refine ⟨fun x => Nat.findGreatest (Ch x) l, fun x => Nat.findGreatest_le l, ?_⟩
  intro x y hxy
  have h0 : Ch x 0 := ⟨fun _ => x, rfl, by simp⟩
  have h1 : Ch x (Nat.findGreatest (Ch x) l) := Nat.findGreatest_spec (Nat.zero_le l) h0
  have hlt : Nat.findGreatest (Ch x) l < l := by
    refine lt_of_le_of_ne (Nat.findGreatest_le l) (fun he => ?_)
    rw [he] at h1
    obtain ⟨f, _, hf⟩ := h1
    exact h ⟨f, hf⟩
  refine Nat.lt_of_succ_le (Nat.le_findGreatest hlt ?_)
  change Ch y (Nat.findGreatest (Ch x) l + 1)
  generalize Nat.findGreatest (Ch x) l = k at h1 ⊢
  obtain ⟨f, hf, hf'⟩ := h1
  refine ⟨fun i => if i ≤ k then f i else y, by simp, ?_⟩
  intro i hi
  have hik : i ≤ k := by omega
  rcases Nat.lt_or_ge i k with h2 | h2
  · have h3 : i + 1 ≤ k := h2
    simp only [hik, h3, if_true]
    exact hf' i h2
  · have : i = k := by omega
    subst this
    simpa [hf] using hxy

def RR {V : Type*} [LinearOrder V] (G : SimpleGraph V) (v : V) (P : V → V) (a : ℕ) (x y : V) : Prop :=
  G.Adj x y ∧ G.Reachable v x ∧ G.Reachable v y ∧ G.dist v x = G.dist v y ∧ a + 1 ≤ G.dist v x ∧
    P^[a + 1] x = P^[a + 1] y ∧ P^[a] x < P^[a] y

lemma iter_parent {V : Type*} (G : SimpleGraph V) (v : V) (P : V → V)
    (hP : ∀ x, G.Reachable v x → 0 < G.dist v x →
      G.Adj x (P x) ∧ G.dist v (P x) + 1 = G.dist v x ∧ G.Reachable v (P x))
    (x : V) (hx : G.Reachable v x) : ∀ a ≤ G.dist v x,
      G.Reachable v (P^[a] x) ∧ G.dist v (P^[a] x) + a = G.dist v x := by
  intro a
  induction a with
  | zero => intro _; exact ⟨hx, rfl⟩
  | succ a ih =>
    intro ha
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4, h5⟩ := hP _ h1 (by omega)
    rw [Function.iterate_succ_apply']
    exact ⟨h5, by omega⟩

lemma cycle_of_chain {V : Type*} [LinearOrder V] (G : SimpleGraph V) (v : V) (P : V → V)
    (hP : ∀ x, G.Reachable v x → 0 < G.dist v x →
      G.Adj x (P x) ∧ G.dist v (P x) + 1 = G.dist v x ∧ G.Reachable v (P x))
    (a l : ℕ) (hl : 1 ≤ l) (f : ℕ → V) (hf : ∀ i < l, RR G v P a (f i) (f (i + 1))) :
    ∃ w : V, ∃ p : G.Walk w w, p.IsCycle ∧ p.length = l + 2 * (a + 1) := by
  have hb : ∀ i ≤ l, G.Reachable v (f i) ∧ G.dist v (f i) = G.dist v (f 0) ∧
      P^[a + 1] (f i) = P^[a + 1] (f 0) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨(hf 0 (by omega)).2.1, rfl, rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      obtain ⟨_, _, h4, h5, _, h6, _⟩ := hf i (by omega)
      exact ⟨h4, h5.symm.trans h2, h6.symm.trans h3⟩
  have hr : a + 1 ≤ G.dist v (f 0) := (hf 0 (by omega)).2.2.2.2.1
  have hlt : ∀ j ≤ l, ∀ i < j, P^[a] (f i) < P^[a] (f j) := by
    intro j
    induction j with
    | zero => intro _ i hi; omega
    | succ j ih =>
      intro hj i hi
      have h1 := (hf j (by omega)).2.2.2.2.2.2
      rcases Nat.lt_or_ge i j with h2 | h2
      · exact (ih (by omega) i h2).trans h1
      · have : i = j := by omega
        subst this; exact h1
  have hD : ∀ i ≤ l, ∀ t ≤ a + 1, G.dist v (P^[t] (f i)) + t = G.dist v (f 0) := by
    intro i hi t ht
    have := (iter_parent G v P hP (f i) (hb i hi).1 t (by rw [(hb i hi).2.1]; omega)).2
    rw [this, (hb i hi).2.1]
  have hstep : ∀ i ≤ l, ∀ t ≤ a, G.Adj (P^[t] (f i)) (P^[t + 1] (f i)) := by
    intro i hi t ht
    have h1 := (iter_parent G v P hP (f i) (hb i hi).1 t (by rw [(hb i hi).2.1]; omega)).1
    have h2 := hD i hi t (by omega)
    rw [Function.iterate_succ_apply']
    exact (hP _ h1 (by omega)).1
  obtain ⟨m, hm⟩ : ∃ m, m = l + 2 * (a + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → V, g = fun i => if i ≤ l then f i else
    if i ≤ l + (a + 1) then P^[i - l] (f l) else P^[m - i] (f 0) := ⟨_, rfl⟩
  have g1 : ∀ i ≤ l, g i = f i := by
    intro i hi; rw [hg]; simp only [hi, if_true]
  have g2 : ∀ i, l ≤ i → i ≤ l + (a + 1) → g i = P^[i - l] (f l) := by
    intro i h1 h2
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · subst h; rw [g1 _ le_rfl]; simp
    · rw [hg]; simp only [show ¬ i ≤ l by omega, h2, if_true, if_false]
  have g3 : ∀ i, l + (a + 1) ≤ i → g i = P^[m - i] (f 0) := by
    intro i h1
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · rw [g2 i (by omega) (by omega), show i - l = a + 1 by omega, show m - i = a + 1 by omega]
      exact (hb l le_rfl).2.2
    · rw [hg]; simp only [show ¬ i ≤ l by omega, show ¬ i ≤ l + (a + 1) by omega, if_false]
  have hadj : ∀ i < m, G.Adj (g i) (g (i + 1)) := by
    intro i hi
    by_cases h1 : i + 1 ≤ l
    · rw [g1 i (by omega), g1 _ h1]; exact (hf i (by omega)).1
    · by_cases h2 : i + 1 ≤ l + (a + 1)
      · rw [g2 i (by omega) (by omega), g2 (i + 1) (by omega) h2,
          show i + 1 - l = (i - l) + 1 by omega]
        exact hstep l le_rfl _ (by omega)
      · rw [g3 i (by omega), g3 (i + 1) (by omega), show m - i = (m - (i + 1)) + 1 by omega]
        exact (hstep 0 (by omega) _ (by omega)).symm
  have hgm : g m = g 0 := by
    rw [g3 m (by omega), g1 0 (by omega)]; simp
  have hinj : ∀ i j, i < j → j ≤ m - 1 → g i ≠ g j := by
    intro i j hij hj he
    have hd0 := fun t (ht : t ≤ a + 1) => hD 0 (by omega) t ht
    have hdl := fun t (ht : t ≤ a + 1) => hD l le_rfl t ht
    by_cases c1 : j ≤ l
    · rw [g1 i (by omega), g1 j c1] at he
      have := hlt j c1 i hij
      rw [he] at this
      exact lt_irrefl _ this
    by_cases c2 : j ≤ l + (a + 1)
    · rw [g2 j (by omega) c2] at he
      have e1 := hdl (j - l) (by omega)
      by_cases c3 : i ≤ l
      · rw [g1 i c3] at he
        have e2 := (hb i c3).2.1
        rw [he] at e2; omega
      · rw [g2 i (by omega) (by omega)] at he
        have e2 := hdl (i - l) (by omega)
        rw [he] at e2; omega
    · rw [g3 j (by omega)] at he
      have e1 := hd0 (m - j) (by omega)
      by_cases c3 : i ≤ l
      · rw [g1 i c3] at he
        have e2 := (hb i c3).2.1
        rw [he] at e2; omega
      by_cases c4 : i ≤ l + (a + 1)
      · rw [g2 i (by omega) c4] at he
        have e2 := hdl (i - l) (by omega)
        have e3 : i - l = m - j := by rw [he] at e2; omega
        rw [e3] at he
        have e4 := congrArg (P^[a - (m - j)]) he
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          show a - (m - j) + (m - j) = a by omega] at e4
        have := hlt l le_rfl 0 (by omega)
        rw [e4] at this
        exact lt_irrefl _ this
      · rw [g3 i (by omega)] at he
        have e2 := hd0 (m - i) (by omega)
        rw [he] at e2; omega
  have hlast : G.Adj (g (m - 1)) (g 0) := by
    have := hadj (m - 1) (by omega)
    rwa [show m - 1 + 1 = m by omega, hgm] at this
  obtain ⟨w, p, hp, hp'⟩ := cycle_of_seq G g (m - 1) (by omega) (fun i hi => hadj i (by omega)) hinj hlast
  exact ⟨w, p, hp, by omega⟩

lemma ball_colorable (G : SimpleGraph Vertex) (m : ℕ) (hm : 7 ≤ m) (hno : ¬ HasCycleOfLength G m)
    (v : Vertex) : FinitelyColorableRadiusThreeBall G v := by
  classical
  have hex : ∀ x, ∃ y, G.Reachable v x → 0 < G.dist v x →
      G.Adj x y ∧ G.dist v y + 1 = G.dist v x ∧ G.Reachable v y := by
    intro x
    by_cases h : G.Reachable v x ∧ 0 < G.dist v x
    · obtain ⟨y, hy⟩ := exists_parent G v x h.1 h.2
      exact ⟨y, fun _ _ => hy⟩
    · exact ⟨x, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose P hP using hex
  have hrank : ∀ a : ℕ, ∃ c : Vertex → ℕ, a < 3 → (∀ x, c x < m + 1) ∧ ∀ x y, RR G v P a x y → c x < c y := by
    intro a
    by_cases ha : a < 3
    · obtain ⟨c, h1, h2⟩ := exists_rank (RR G v P a) (m - 2 * (a + 1)) (by
        rintro ⟨f, hf⟩
        obtain ⟨w, p, hp, hp'⟩ := cycle_of_chain G v P hP a _ (by omega) f hf
        exact hno ⟨w, p, hp, by omega⟩)
      exact ⟨c, fun _ => ⟨fun x => by have := h1 x; omega, h2⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h ha⟩
  choose c hc using hrank
  have hball : ∀ x : Vertex, G.edist v x ≤ 3 → G.Reachable v x ∧ G.dist v x < 4 := by
    intro x hx
    have h1 : G.Reachable v x := by
      rw [← SimpleGraph.edist_ne_top_iff_reachable]
      intro h; rw [h] at hx; simp at hx
    refine ⟨h1, ?_⟩
    rw [← h1.coe_dist_eq_edist] at hx
    have : G.dist v x ≤ 3 := by exact_mod_cast hx
    omega
  refine ⟨_, SimpleGraph.Coloring.colorable (α := Fin 4 × (Fin 3 → Fin (m + 1)))
    (SimpleGraph.Coloring.mk (fun x => (⟨G.dist v x.1, (hball x.1 x.2).2⟩,
      fun a => ⟨c a.1 x.1, (hc a.1 a.2).1 x.1⟩)) ?_)⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hadj heq
  have hadj' : G.Adj x y := hadj
  obtain ⟨hx1, hx2⟩ := hball x hx
  obtain ⟨hy1, hy2⟩ := hball y hy
  rw [Prod.mk.injEq] at heq
  obtain ⟨h1, h2⟩ := heq
  have hd : G.dist v x = G.dist v y := congrArg Fin.val h1
  have hcc : ∀ a < 3, c a x = c a y := fun a ha => congrArg Fin.val (congrFun h2 ⟨a, ha⟩)
  have hroot : ∀ z, G.Reachable v z → P^[G.dist v z] z = v := by
    intro z hz
    obtain ⟨h3, h4⟩ := iter_parent G v P hP z hz _ le_rfl
    exact (h3.dist_eq_zero_iff.1 (by omega)).symm
  have hE : ∃ t, P^[t] x = P^[t] y := ⟨G.dist v x, by
    rw [hroot x hx1, hd, hroot y hy1]⟩
  have hs := Nat.find_spec hE
  have hle : Nat.find hE ≤ G.dist v x := Nat.find_min' hE (by rw [hroot x hx1, hd, hroot y hy1])
  have hmin := fun t => Nat.find_min hE (m := t)
  generalize Nat.find hE = t at hs hle hmin
  rcases t with _ | a
  · exact hadj'.ne hs
  · have hne := hmin a (Nat.lt_succ_self a)
    have ha : a < 3 := by omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd (hcc a ha) ((hc a ha).2 x y ⟨hadj', hx1, hy1, hd, hle, hs, h⟩).ne
    · exact absurd (hcc a ha) ((hc a ha).2 y x
        ⟨hadj'.symm, hy1, hx1, hd.symm, hd ▸ hle, hs.symm, h⟩).ne'

end Prove2MeErdosHajnalOrdinalPentagon.Proof_radius_three_and_odd_cycles

open Prove2MeErdosHajnalOrdinalPentagon.Proof_radius_three_and_odd_cycles

theorem Prove2MeErdosHajnalOrdinalPentagon.radius_three_and_odd_cycles :
    ∀ G : SimpleGraph Vertex,
      ((∀ v : Vertex, FinitelyColorableRadiusThreeBall G v) → HasFullIndependentSet G) ∧
      (∀ m : ℕ, 7 ≤ m → Odd m → HasFullIndependentSet G ∨ HasCycleOfLength G m) := by
  intro G
  refine ⟨ball_part G, fun m hm _ => ?_⟩
  by_cases hno : HasCycleOfLength G m
  · exact Or.inr hno
  · exact Or.inl (ball_part G (ball_colorable G m hm hno))
