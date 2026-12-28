-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosReveszCubeCentres.Proof_joint_entry_and_uniform_centre_limit.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosReveszCubeCentres

open Filter MeasureTheory Prove2MeErdosReveszCubeCentres
open scoped Topology

namespace Prove2MeErdosReveszCubeCentres.Proof_joint_entry_and_uniform_centre_limit

def shft {d : ℕ} (t : ℕ) (ω : Steps d) : Steps d := fun k => ω (t + k)

lemma position_add' {d : ℕ} (ω : Steps d) (t j : ℕ) :
    position ω (t+j) = position ω t + position (shft t ω) j := by
  funext i
  simp only [position, Pi.add_apply, Finset.sum_range_add, shft]
  rfl

instance walkProb (d : ℕ) (hd : 3 ≤ d) : IsProbabilityMeasure (walkLaw d hd) := by
  unfold walkLaw; infer_instance

lemma walk_pi (d : ℕ) (hd : 3 ≤ d) : ∃ m : Measure (Fin d × Bool), IsProbabilityMeasure m ∧
    walkLaw d hd = Measure.infinitePi (fun _ : ℕ => m) ∧
    ∀ x, m {x} = ((2 * d : ℕ) : ENNReal)⁻¹ := by
  letI : Nonempty (Fin d × Bool) :=
    ⟨(⟨0, lt_of_lt_of_le (Nat.zero_lt_succ 2) hd⟩, false)⟩
  refine ⟨(PMF.uniformOfFintype (Fin d × Bool)).toMeasure, inferInstance, rfl, fun x => ?_⟩
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton x)]
  simp [mul_comm]

lemma walk_inj (d : ℕ) (hd : 3 ≤ d) (e : ℕ → ℕ) (he : Function.Injective e) :
    MeasurePreserving (fun (ω : Steps d) k => ω (e k)) (walkLaw d hd) (walkLaw d hd) := by
  obtain ⟨m, hm, hw, -⟩ := walk_pi d hd
  have hmeas : Measurable (fun (ω : Steps d) k => ω (e k)) := by fun_prop
  refine ⟨hmeas, ?_⟩
  rw [hw]
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have : (fun (ω : Steps d) k => ω (e k)) ⁻¹' (Set.pi s t) =
      Set.pi (s.map ⟨e, he⟩ : Finset ℕ) (fun j => t (Function.invFun e j)) := by
    ext ω; simp [Set.mem_pi, Function.leftInverse_invFun he _]
  rw [this, Measure.infinitePi_pi _ (fun i _ => ht _)]
  simp [Function.leftInverse_invFun he _]

def conc {d : ℕ} (t : ℕ) (p : Steps d × Steps d) : Steps d :=
  fun k => if k < t then p.1 k else p.2 (k - t)

lemma walk_conc (d : ℕ) (hd : 3 ≤ d) (t : ℕ) :
    MeasurePreserving (conc t) ((walkLaw d hd).prod (walkLaw d hd)) (walkLaw d hd) := by
  obtain ⟨m, hm, hw, -⟩ := walk_pi d hd
  have hmeas : Measurable (conc (d := d) t) := by
    unfold conc
    refine measurable_pi_lambda _ fun k => ?_
    by_cases h : k < t <;> simp only [h, if_true, if_false] <;> fun_prop
  refine ⟨hmeas, ?_⟩
  rw [hw]
  refine Measure.eq_infinitePi _ fun s u hu => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun i _ => hu i)]
  have : (conc t) ⁻¹' (Set.pi s u) =
      (Set.pi (s.filter (· < t) : Finset ℕ) u) ×ˢ
      (Set.pi ((s.filter (fun k => ¬ k < t)).image (· - t) : Finset ℕ) (fun j => u (j + t))) := by
    ext ⟨ω, ω'⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.coe_filter, Finset.coe_image,
      Set.mem_image, conc, Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · intro h
      refine ⟨fun i hi => by simpa [hi.2] using h i hi.1, ?_⟩
      rintro _ ⟨i, hi, rfl⟩
      have := h i hi.1
      rw [if_neg hi.2] at this
      rwa [Nat.sub_add_cancel (not_lt.1 hi.2)]
    · rintro ⟨h1, h2⟩ i hi
      by_cases hit : i < t
      · simpa [hit] using h1 i ⟨hi, hit⟩
      · have := h2 (i - t) ⟨i, ⟨hi, hit⟩, rfl⟩
        rw [Nat.sub_add_cancel (not_lt.1 hit)] at this
        rwa [if_neg hit]
  rw [this, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => hu _),
    Measure.infinitePi_pi _ (fun i _ => hu _), Finset.prod_image, ← Finset.prod_filter_mul_prod_filter_not s (· < t)]
  · congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Nat.sub_add_cancel (not_lt.1 (Finset.mem_filter.1 hi).2)]
  · intro i hi j hj hij
    simp at hi hj hij
    omega

def Dep {d : ℕ} (t : ℕ) (A : Set (Steps d)) : Prop :=
  ∀ ω ω' : Steps d, (∀ k < t, ω k = ω' k) → ω ∈ A → ω' ∈ A

lemma meas_shft {d : ℕ} (t : ℕ) : Measurable (shft (d := d) t) := by unfold shft; fun_prop

lemma walk_markov (d : ℕ) (hd : 3 ≤ d) (t : ℕ) (A B : Set (Steps d)) (hA : Dep t A)
    (mA : MeasurableSet A) (mB : MeasurableSet B) :
    walkLaw d hd (A ∩ shft t ⁻¹' B) = walkLaw d hd A * walkLaw d hd B := by
  have ms := meas_shft (d := d) t
  rw [← (walk_conc d hd t).measure_preimage (mA.inter (ms mB)).nullMeasurableSet, ← Measure.prod_prod]
  congr 1
  ext ⟨ω, ω'⟩
  have h2 : shft t (conc t (ω, ω')) = ω' := by funext k; simp [shft, conc]
  simp only [Set.mem_preimage, Set.mem_inter_iff, h2, Set.mem_prod]
  have : conc t (ω, ω') ∈ A ↔ ω ∈ A :=
    ⟨hA _ _ fun k hk => by simp [conc, hk], hA _ _ fun k hk => by simp [conc, hk]⟩
  rw [this]

lemma walk_shft (d : ℕ) (hd : 3 ≤ d) (t : ℕ) (B : Set (Steps d)) (mB : MeasurableSet B) :
    walkLaw d hd (shft t ⁻¹' B) = walkLaw d hd B :=
  (walk_inj d hd (fun k => t + k) (fun a b h => by simpa using h)).measure_preimage
    mB.nullMeasurableSet

lemma meas_dep {d : ℕ} {β : Type*} [MeasurableSpace β] (hd : 3 ≤ d) (t : ℕ) (F : Steps d → β)
    (hF : ∀ ω ω' : Steps d, (∀ k < t, ω k = ω' k) → F ω = F ω') : Measurable F := by
  have x0 : Fin d × Bool := (⟨0, by omega⟩, true)
  let G : (Fin t → Fin d × Bool) → β := fun v => F (fun k => if h : k < t then v ⟨k, h⟩ else x0)
  have h1 : F = G ∘ (fun ω k => ω k.val) := by
    funext ω
    exact hF _ _ fun k hk => by simp [hk]
  rw [h1]
  exact (Measurable.of_discrete).comp (by fun_prop)

lemma position_dep {d : ℕ} (ω ω' : Steps d) (t j : ℕ) (hj : j ≤ t) (h : ∀ k < t, ω k = ω' k) :
    position ω j = position ω' j := by
  funext i
  simp only [position]
  exact Finset.sum_congr rfl fun k hk => by rw [h k (by have := Finset.mem_range.1 hk; omega)]

lemma meas_position {d : ℕ} (hd : 3 ≤ d) (j : ℕ) : Measurable (fun ω : Steps d => position ω j) :=
  meas_dep hd j _ fun ω ω' h => position_dep ω ω' j j le_rfl h

lemma mem_cube' {d : ℕ} (c z : Site d) (r : ℕ) : z ∈ cube c r ↔ ∀ i, |z i - c i| ≤ r := by
  unfold cube
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩ i
    have := (a i).2
    rw [abs_le]; constructor <;> push_cast <;> omega
  · intro h
    refine ⟨fun i => ⟨(z i - c i + r).toNat, ?_⟩, ?_⟩
    · have := abs_le.1 (h i); omega
    · funext i
      have := abs_le.1 (h i)
      simp only []
      omega


lemma visited_sub {d : ℕ} (ω : Steps d) (n : ℕ) : (visited ω n).card ≤ n := by
  unfold visited
  exact Finset.card_image_le.trans (by simp)

lemma centresAt_zero {d : ℕ} (ω : Steps d) (n : ℕ) (hn : 1 ≤ n) : (centresAt ω n 0).Nonempty := by
  refine ⟨position ω 1, ?_⟩
  have h : position ω 1 ∈ visited ω n := by
    unfold visited; exact Finset.mem_image_of_mem _ (by simp [hn])
  unfold centresAt
  rw [Finset.mem_filter]
  refine ⟨h, fun y hy => ?_⟩
  rw [mem_cube'] at hy
  have : y = position ω 1 := by
    funext i; have := abs_le.1 (hy i); push_cast at this; omega
  rw [this]; exact h

lemma centresAt_le {d : ℕ} (hd : 3 ≤ d) (ω : Steps d) (n r : ℕ) (h : (centresAt ω n r).Nonempty) : r ≤ n := by
  obtain ⟨z, hz⟩ := h
  unfold centresAt at hz
  have h1 := (Finset.mem_filter.1 hz).2
  have h2 := (Finset.card_le_card h1).trans (visited_sub ω n)
  refine le_trans ?_ h2
  have i0 : Fin d := ⟨0, by omega⟩
  have : ((Finset.range r).image fun (k : ℕ) => (fun i => z i + (k:ℤ) : Site d)) ⊆ cube z r := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    have := Finset.mem_range.1 hk
    rw [mem_cube']; intro i; rw [abs_le]; constructor <;> simp <;> omega
  have h3 := Finset.card_le_card this
  rw [Finset.card_image_of_injective, Finset.card_range] at h3
  · exact h3
  · intro a b hab
    have := congrFun hab i0
    simpa using this

lemma maxCentres_ne {d : ℕ} (ω : Steps d) (n : ℕ) (hn : 1 ≤ n) :
    (maxCentres ω n).Nonempty := by
  unfold maxCentres maxRadius
  have hne : ((Finset.range (n + 1)).filter fun r => (centresAt ω n r).Nonempty).Nonempty :=
    ⟨0, by simp [centresAt_zero ω n hn]⟩
  obtain ⟨r, hr, h⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [h]
  exact (Finset.mem_filter.1 hr).2

lemma le_maxRadius {d : ℕ} (hd : 3 ≤ d) (ω : Steps d) (n r : ℕ) (h : (centresAt ω n r).Nonempty) :
    r ≤ maxRadius ω n := by
  unfold maxRadius
  exact Finset.le_sup (f := id) (by simp [h, Nat.lt_succ_of_le (centresAt_le hd ω n r h)])

lemma entry_spec {d : ℕ} (ω : Steps d) (n : ℕ) (z : Site d) (hz : z ∈ maxCentres ω n) :
    entryTime ω n z ∈ Finset.Icc 1 n ∧ position ω (entryTime ω n z) ∈ cube z (maxRadius ω n) ∧
    ∀ k ∈ Finset.Icc 1 n, position ω k ∈ cube z (maxRadius ω n) → entryTime ω n z ≤ k := by
  have hne : ((Finset.Icc 1 n).filter fun k => position ω k ∈ cube z (maxRadius ω n)).Nonempty := by
    unfold maxCentres centresAt at hz
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
    unfold visited at h1
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h1
    exact ⟨k, Finset.mem_filter.2 ⟨hk, by rw [mem_cube']; simp⟩⟩
  unfold entryTime
  simp only [hne, dif_pos]
  have := Finset.min'_mem _ hne
  obtain ⟨a, b⟩ := Finset.mem_filter.1 this
  exact ⟨a, b, fun k hk h => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hk, h⟩)⟩

lemma visited_dep {d : ℕ} (ω ω' : Steps d) (n : ℕ) (h : ∀ k < n, ω k = ω' k) :
    visited ω n = visited ω' n := by
  unfold visited
  exact Finset.image_congr fun k hk => position_dep ω ω' n k (by simpa using (Finset.mem_Icc.1 hk).2) h

lemma centresAt_dep {d : ℕ} (ω ω' : Steps d) (n r : ℕ) (h : ∀ k < n, ω k = ω' k) :
    centresAt ω n r = centresAt ω' n r := by
  unfold centresAt; rw [visited_dep ω ω' n h]

lemma maxRadius_dep {d : ℕ} (ω ω' : Steps d) (n : ℕ) (h : ∀ k < n, ω k = ω' k) :
    maxRadius ω n = maxRadius ω' n := by
  unfold maxRadius; simp_rw [fun r => centresAt_dep ω ω' n r h]

lemma maxCentres_dep {d : ℕ} (ω ω' : Steps d) (n : ℕ) (h : ∀ k < n, ω k = ω' k) :
    maxCentres ω n = maxCentres ω' n := by
  unfold maxCentres; rw [maxRadius_dep ω ω' n h, centresAt_dep ω ω' n _ h]

lemma entryTime_dep {d : ℕ} (ω ω' : Steps d) (n : ℕ) (h : ∀ k < n, ω k = ω' k) (z : Site d) :
    entryTime ω n z = entryTime ω' n z := by
  have : ((Finset.Icc 1 n).filter fun k => position ω k ∈ cube z (maxRadius ω n)) =
      ((Finset.Icc 1 n).filter fun k => position ω' k ∈ cube z (maxRadius ω' n)) := by
    refine Finset.filter_congr fun k hk => ?_
    rw [maxRadius_dep ω ω' n h, position_dep ω ω' n k (Finset.mem_Icc.1 hk).2 h]
  unfold entryTime
  simp only [this]

lemma tieAverage_dep {d : ℕ} (ω ω' : Steps d) (n : ℕ) (h : ∀ k < n, ω k = ω' k)
    (f : ℝ × Space d → ℝ) : tieAverage n f ω = tieAverage n f ω' := by
  unfold tieAverage
  simp only [maxCentres_dep ω ω' n h, entryTime_dep ω ω' n h]

lemma tieAverage_bdd {d : ℕ} (n : ℕ) (f : ℝ × Space d → ℝ) (C : ℝ) (hC : ∀ x, |f x| ≤ C) (ω : Steps d) :
    |tieAverage n f ω| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  unfold tieAverage
  simp only
  rw [abs_div, Nat.abs_cast]
  refine div_le_of_le_mul₀ (by positivity) hC0 ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z _ => hC _).trans ?_)
  simp [mul_comm]

lemma tieAverage_int (d : ℕ) (hd : 3 ≤ d) (n : ℕ) (f : ℝ × Space d → ℝ) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    Integrable (tieAverage n f) (walkLaw d hd) :=
  Integrable.of_bound (meas_dep hd n _ fun ω ω' h => tieAverage_dep ω ω' n h f).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => tieAverage_bdd n f C hC ω)


def Cov {d : ℕ} (A : Finset (Site d)) (x : Site d) : Set (Steps d) :=
  {ω | ∀ y ∈ A, ∃ j, x + position ω j = y}

lemma meas_pos_eq {d : ℕ} (hd : 3 ≤ d) (x y : Site d) (j : ℕ) :
    MeasurableSet {ω : Steps d | x + position ω j = y} :=
  meas_position hd j (MeasurableSet.of_discrete (s := {p | x + p = y}))

lemma meas_pos_mem {d : ℕ} (hd : 3 ≤ d) (P : Site d → Prop) (j : ℕ) :
    MeasurableSet {ω : Steps d | P (position ω j)} :=
  meas_position hd j (MeasurableSet.of_discrete (s := {p | P p}))

lemma meas_Cov {d : ℕ} (hd : 3 ≤ d) (A : Finset (Site d)) (x : Site d) : MeasurableSet (Cov A x) := by
  have : Cov A x = ⋂ y ∈ A, ⋃ j, {ω | x + position ω j = y} := by ext; simp [Cov]
  rw [this]
  exact Finset.measurableSet_biInter _ fun y _ => MeasurableSet.iUnion fun j => meas_pos_eq hd x y j

lemma dep_pos {d : ℕ} (P : Site d → Prop) (t : ℕ) : Dep t {ω : Steps d | P (position ω t)} := by
  intro ω ω' h hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rwa [← position_dep ω ω' t t le_rfl h]

def Hit {d : ℕ} (A : Finset (Site d)) (x : Site d) (j : ℕ) (y : Site d) : Set (Steps d) :=
  {ω | x + position ω j = y ∧ ∀ i < j, x + position ω i ∉ A}

lemma meas_Hit {d : ℕ} (hd : 3 ≤ d) (A : Finset (Site d)) (x : Site d) (j : ℕ) (y : Site d) :
    MeasurableSet (Hit A x j y) := by
  refine meas_dep (β := Prop) hd j (fun ω => ω ∈ Hit A x j y) (fun ω ω' h => ?_) (MeasurableSet.of_discrete (s := {p | p}))
  simp only [Hit, Set.mem_ofPred_eq, position_dep ω ω' j j le_rfl h]
  have : ∀ i < j, position ω i = position ω' i := fun i hi => position_dep ω ω' j i hi.le h
  simp +contextual [this]

lemma dep_Hit {d : ℕ} (A : Finset (Site d)) (x : Site d) (j : ℕ) (y : Site d) : Dep j (Hit A x j y) := by
  intro ω ω' h hω
  refine ⟨by rw [← position_dep ω ω' j j le_rfl h]; exact hω.1, fun i hi => ?_⟩
  rw [← position_dep ω ω' j i hi.le h]; exact hω.2 i hi

lemma cov_shift {d : ℕ} (A : Finset (Site d)) (x y : Site d) (t : ℕ) (ω : Steps d)
    (h : x + position ω t = y) (h2 : shft t ω ∈ Cov A y) : ω ∈ Cov A x := by
  intro z hz
  obtain ⟨j, hj⟩ := h2 z hz
  exact ⟨t + j, by rw [position_add', ← add_assoc, h, hj]⟩

lemma harnack (d : ℕ) (hd : 3 ≤ d) (A : Finset (Site d)) (x y : Site d) (t : ℕ) :
    walkLaw d hd {ω | position ω t = y - x} * walkLaw d hd (Cov A y) ≤ walkLaw d hd (Cov A x) := by
  rw [← walk_markov d hd t _ _ (dep_pos (fun p => p = y - x) t) (meas_pos_mem hd (fun p => p = y - x) t) (meas_Cov hd A y)]
  refine measure_mono fun ω hω => cov_shift A x y t ω ?_ hω.2
  have := hω.1
  simp only [Set.mem_ofPred_eq] at this
  rw [this]; abel

lemma late_cov (d : ℕ) (hd : 3 ≤ d) (A : Finset (Site d)) (hA : A.Nonempty) (x : Site d) (T : ℕ) (M : ENNReal)
    (hM : ∀ y ∈ A, walkLaw d hd (Cov A y) ≤ M) :
    walkLaw d hd {ω | ∀ y ∈ A, ∃ j ≥ T, x + position ω j = y} ≤
      ∑ y ∈ A, (∑' j, walkLaw d hd {ω | position ω (T + j) = y - x}) * M := by
  have hsub : {ω : Steps d | ∀ y ∈ A, ∃ j ≥ T, x + position ω j = y} ⊆
      ⋃ y ∈ A, ⋃ j, ({ω | position ω (T + j) = y - x} ∩ shft (T + j) ⁻¹' Cov A y) := by
    intro ω hω
    have hex : ∃ j, T ≤ j ∧ x + position ω j ∈ A := by
      obtain ⟨y, hy⟩ := hA
      obtain ⟨j, h1, h2⟩ := hω y hy
      exact ⟨j, h1, h2 ▸ hy⟩
    classical
    obtain ⟨h1, h2⟩ := Nat.find_spec hex
    have h3 := fun m => Nat.find_min (m := m) hex
    set j := Nat.find hex
    simp only [Set.mem_iUnion]
    refine ⟨_, h2, j - T, ?_, ?_⟩
    · simp [Nat.add_sub_cancel' h1]
    · intro z hz
      obtain ⟨i, hi, hiz⟩ := hω z hz
      have : j ≤ i := by
        by_contra hlt
        exact h3 i (not_le.1 hlt) ⟨hi, hiz ▸ hz⟩
      refine ⟨i - j, ?_⟩
      rw [Nat.add_sub_cancel' h1, add_assoc, ← position_add', Nat.add_sub_cancel' this, hiz]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y hy => ?_))
  refine (measure_iUnion_le _).trans ?_
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [walk_markov d hd (T+j) _ _ (dep_pos (fun p => p = y - x) (T+j)) (meas_pos_mem hd (fun p => p = y - x) (T+j)) (meas_Cov hd A y)]
  gcongr
  exact hM y hy

lemma cov_erase {d : ℕ} (A : Finset (Site d)) (x : Site d) (hA : A.Nonempty) (ω : Steps d) (h : ω ∈ Cov A x) :
    ∃ j, ∃ y ∈ A, ω ∈ Hit A x j y ∩ shft j ⁻¹' Cov (A.erase y) y := by
  have hex : ∃ j, x + position ω j ∈ A := by
    obtain ⟨y, hy⟩ := hA
    obtain ⟨j, h2⟩ := h y hy
    exact ⟨j, h2 ▸ hy⟩
  classical
  have h2 := Nat.find_spec hex
  have h3 := fun m => Nat.find_min (m := m) hex
  set j := Nat.find hex
  refine ⟨j, _, h2, ⟨rfl, fun i hi => h3 i hi⟩, ?_⟩
  intro z hz
  obtain ⟨i, hiz⟩ := h z (Finset.mem_of_mem_erase hz)
  have : j ≤ i := by
    by_contra hlt
    exact h3 i (not_le.1 hlt) (hiz ▸ Finset.mem_of_mem_erase hz)
  refine ⟨i - j, ?_⟩
  rw [add_assoc, ← position_add', Nat.add_sub_cancel' this, hiz]

lemma hit_sum_le (d : ℕ) (hd : 3 ≤ d) (A : Finset (Site d)) (x : Site d) :
    ∑' j : ℕ, ∑ y ∈ A, walkLaw d hd (Hit A x j y) * walkLaw d hd (Cov (A.erase y) y) ≤
      walkLaw d hd (Cov A x) := by
  have hm : ∀ j y, MeasurableSet (Hit A x j y ∩ shft j ⁻¹' Cov (A.erase y) y) := fun j y =>
    (meas_Hit hd A x j y).inter (meas_shft j (meas_Cov hd _ y))
  have e : ∀ j, ∑ y ∈ A, walkLaw d hd (Hit A x j y) * walkLaw d hd (Cov (A.erase y) y) =
      walkLaw d hd (⋃ y ∈ A, (Hit A x j y ∩ shft j ⁻¹' Cov (A.erase y) y)) := by
    intro j
    rw [measure_biUnion_finset _ (fun y _ => hm j y)]
    · exact Finset.sum_congr rfl fun y _ => (walk_markov d hd j _ _ (dep_Hit A x j y) (meas_Hit hd A x j y) (meas_Cov hd _ y)).symm
    · intro y _ y' _ hne
      refine Set.disjoint_left.2 fun ω h1 h2 => hne ?_
      rw [← h1.1.1, ← h2.1.1]
  simp_rw [e]
  rw [← measure_iUnion]
  · refine measure_mono fun ω hω => ?_
    simp only [Set.mem_iUnion] at hω
    obtain ⟨j, y, hy, h1, h2⟩ := hω
    intro z hz
    by_cases hzy : z = y
    · exact ⟨j, hzy ▸ h1.1⟩
    · obtain ⟨i, hi⟩ := h2 z (Finset.mem_erase.2 ⟨hzy, hz⟩)
      exact ⟨j + i, by rw [position_add', ← add_assoc, h1.1, hi]⟩
  · intro j j' hne
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    simp only [Set.mem_iUnion] at h1 h2
    obtain ⟨y, hy, h1, -⟩ := h1
    obtain ⟨y', hy', h2, -⟩ := h2
    rcases lt_or_gt_of_ne hne with h | h
    · exact h2.2 j h (h1.1 ▸ hy)
    · exact h1.2 j' h (h2.1 ▸ hy')
  · exact fun j => Finset.measurableSet_biUnion _ fun y _ => hm j y


lemma walk_char (d : ℕ) (hd : 3 ≤ d) (θ : Fin d → ℝ) (j : ℕ) :
    ∫ ω, Complex.exp (Complex.I * ((∑ i, θ i * (position ω j i : ℝ) : ℝ) : ℂ)) ∂(walkLaw d hd) =
      (((∑ i, Real.cos (θ i)) / d : ℝ) : ℂ) ^ j := by
  let G : Fin d × Bool → ℂ := fun x => Complex.exp (Complex.I * ((θ x.1 * (if x.2 = true then 1 else -1) : ℝ) : ℂ))
  have key : ∀ (ω : Steps d) (j : ℕ),
      Complex.exp (Complex.I * ((∑ i, θ i * (position ω j i : ℝ) : ℝ) : ℂ)) =
        ∏ k ∈ Finset.range j, G (ω k) := by
    intro ω j
    rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum]
    congr 3
    simp only [position]
    push_cast
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (ω k).1]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]; simp
    · simp
  simp_rw [key]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have mG : ∀ j, Measurable (fun ω : Steps d => ∏ k ∈ Finset.range j, G (ω k)) := fun j =>
    Finset.measurable_prod _ fun k _ => (Measurable.of_discrete (f := G)).comp (measurable_pi_apply k)
  have h0 : ∫ ω, G (ω 0) ∂(walkLaw d hd) = (((∑ i, Real.cos (θ i)) / d : ℝ) : ℂ) := by
    obtain ⟨m, hm, hw, hx⟩ := walk_pi d hd
    have e := (measurePreserving_eval_infinitePi (fun _ : ℕ => m) 0)
    have e2 : ∫ ω, G (ω 0) ∂(walkLaw d hd) = ∫ x, G x ∂m := by
      rw [hw]
      have := integral_map (μ := Measure.infinitePi (fun _ : ℕ => m)) e.measurable.aemeasurable
        (f := G) (Measurable.of_discrete).aestronglyMeasurable
      rw [e.map_eq] at this
      exact this.symm
    rw [e2, integral_fintype (Integrable.of_finite)]
    have hr : ∀ x, m.real {x} = ((2 * d : ℝ))⁻¹ := fun x => by
      rw [Measure.real, hx]; simp
    simp_rw [hr]
    rw [Fintype.sum_prod_type]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fintype.sum_bool, G]
    rw [Complex.cos]
    simp only [if_true, Complex.real_smul]
    push_cast
    have a1 : Complex.I * ((θ i : ℂ) * 1) = θ i * Complex.I := by ring
    have a2 : Complex.I * ((θ i : ℂ) * (-1)) = -θ i * Complex.I := by ring
    push_cast at a1 a2 ⊢
    try simp only [Bool.false_eq_true, if_false]
    rw [a1, a2]
    field_simp
  induction j with
  | zero => simp
  | succ j ih =>
    calc ∫ ω, ∏ k ∈ Finset.range (j+1), G (ω k) ∂(walkLaw d hd)
        = ∫ ω, ∏ k ∈ Finset.range (j+1), G (ω k) ∂(Measure.map (conc 1) ((walkLaw d hd).prod (walkLaw d hd))) := by
          rw [(walk_conc d hd 1).map_eq]
      _ = ∫ p, ∏ k ∈ Finset.range (j+1), G (conc 1 p k) ∂((walkLaw d hd).prod (walkLaw d hd)) :=
          integral_map (walk_conc d hd 1).measurable.aemeasurable (mG _).aestronglyMeasurable
      _ = ∫ p, G (p.1 0) * ∏ k ∈ Finset.range j, G (p.2 k) ∂((walkLaw d hd).prod (walkLaw d hd)) := by
          congr 1; funext p
          rw [Finset.prod_range_succ', mul_comm]
          simp [conc]
      _ = _ := by
          rw [integral_prod_mul (fun ω : Steps d => G (ω 0)) (fun ω : Steps d => ∏ k ∈ Finset.range j, G (ω k)), h0, ih, pow_succ']

lemma theta_sum (c : ℝ) (hc : 0 < c) : ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ (N j : ℕ), 1 ≤ N → N * N ≤ j →
    ∑ a ∈ Finset.range N, Real.exp (-(j * c) * (1 - |Real.cos (2 * Real.pi * a / N)|)) ≤ C0 := by
  have hs : Summable (fun m : ℤ => Real.exp (-(2 * c) * (m:ℝ)^2)) := by
    have h1 : Summable (fun m : ℕ => Real.exp (-(2 * c) * (m:ℝ)^2)) := by
      refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun m => ?_)
        (Real.summable_exp_nat_mul_iff.2 (show -(2*c) < 0 by linarith))
      apply Real.exp_le_exp.2
      have : (m:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast Nat.le_self_pow two_ne_zero m
      nlinarith
    refine Summable.of_nat_of_neg (by simpa using h1) (by simpa using h1)
  set S := ∑' m : ℤ, Real.exp (-(2 * c) * (m:ℝ)^2)
  have hS : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨3 * S + 1, by linarith, fun N j hN hj => ?_⟩
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have key : ∀ a ∈ Finset.range N, Real.exp (-(j * c) * (1 - |Real.cos (2 * Real.pi * a / N)|)) ≤
      ∑ k ∈ Finset.range 3, Real.exp (-(2 * c) * (((2 * a - k * N : ℤ)) : ℝ)^2) := by
    intro a ha
    have ha := Finset.mem_range.1 ha
    have hk : ∃ k ∈ Finset.range 3, |((2 * a - k * N : ℤ) : ℝ)| ≤ N / 2 := by
      have : ∃ k ∈ Finset.range 3, 2 * |(2 * a - k * N : ℤ)| ≤ N := by
        by_cases h1 : 4 * a ≤ N
        · exact ⟨0, by simp, by push_cast; rcases abs_cases (2 * (a:ℤ) - 0 * N) with h | h <;> omega⟩
        by_cases h2 : 4 * a ≤ 3 * N
        · exact ⟨1, by simp, by push_cast; rcases abs_cases (2 * (a:ℤ) - 1 * N) with h | h <;> omega⟩
        · exact ⟨2, by simp, by push_cast; rcases abs_cases (2 * (a:ℤ) - 2 * N) with h | h <;> omega⟩
      obtain ⟨k, hk, h⟩ := this
      refine ⟨k, hk, ?_⟩
      have : (2:ℝ) * |((2 * a - k * N : ℤ) : ℝ)| ≤ N := by exact_mod_cast h
      linarith
    obtain ⟨k, hk, h⟩ := hk
    refine le_trans ?_ (Finset.single_le_sum (f := fun k : ℕ => Real.exp (-(2 * c) * (((2 * a - k * N : ℤ)) : ℝ)^2)) (fun _ _ => (Real.exp_pos _).le) hk)
    apply Real.exp_le_exp.2
    set m : ℝ := ((2 * a - k * N : ℤ) : ℝ) with hm
    have e1 : 2 * Real.pi * a / N = Real.pi * m / N + k * Real.pi := by
      rw [hm]; push_cast; field_simp; ring
    have e2 : Real.sin (2 * Real.pi * a / N) ^ 2 = Real.sin (Real.pi * m / N) ^ 2 := by
      rw [e1, Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; simp
    have e3 : 2 * |m| / N ≤ |Real.sin (Real.pi * m / N)| := by
      have h1 : |Real.pi * m / N| = Real.pi * |m| / N := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, Nat.abs_cast]
      have := Real.mul_abs_le_abs_sin (x := Real.pi * m / N) (by
        rw [h1, div_le_iff₀ hN0]; nlinarith [Real.pi_pos])
      rw [h1] at this
      refine le_trans (le_of_eq ?_) this
      field_simp
    have e4 : 4 * m^2 / N^2 ≤ Real.sin (2 * Real.pi * a / N) ^ 2 := by
      rw [e2, ← sq_abs (Real.sin _)]
      have := pow_le_pow_left₀ (by positivity) e3 2
      refine le_trans (le_of_eq ?_) this
      rw [div_pow, mul_pow, sq_abs]; norm_num
    have e5 : Real.sin (2 * Real.pi * a / N) ^ 2 / 2 ≤ 1 - |Real.cos (2 * Real.pi * a / N)| := by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * a / N)
      have h3 := sq_abs (Real.cos (2 * Real.pi * a / N))
      nlinarith [sq_nonneg (1 - |Real.cos (2 * Real.pi * a / N)|)]
    have hj' : (N:ℝ)^2 ≤ j := by rw [sq]; exact_mod_cast hj
    have e6 : 2 * m^2 ≤ j * (1 - |Real.cos (2 * Real.pi * a / N)|) := by
      have h7 : 2 * m^2 / N^2 ≤ 1 - |Real.cos (2 * Real.pi * a / N)| := by
        refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right e4 (by norm_num : (0:ℝ) ≤ 2)).trans e5)
        ring
      calc 2 * m^2 = N^2 * (2 * m^2 / N^2) := by field_simp
        _ ≤ j * (1 - |Real.cos (2 * Real.pi * a / N)|) := by
            apply mul_le_mul hj' h7 (by positivity) (by positivity)
    nlinarith
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_comm]
  have : ∀ k ∈ Finset.range 3, ∑ a ∈ Finset.range N, Real.exp (-(2 * c) * (((2 * a - k * N : ℤ)) : ℝ)^2) ≤ S := by
    intro k _
    have hinj : Set.InjOn (fun a : ℕ => (2 * a - k * N : ℤ)) (Finset.range N : Set ℕ) := by
      intro a _ b _ h; simp at h; omega
    rw [← Finset.sum_image (f := fun m : ℤ => Real.exp (-(2 * c) * (m:ℝ)^2)) hinj]
    exact hs.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le
  refine (Finset.sum_le_sum this).trans ?_
  simp

lemma chi_sum (N : ℕ) (hN : 1 ≤ N) (z : ℤ) :
    (z = 0 → (1/N : ℂ) * ∑ a ∈ Finset.range N, Complex.exp (Complex.I * ((2 * Real.pi * a / N * z : ℝ) : ℂ)) = 1) ∧
    ((1/N : ℂ) * ∑ a ∈ Finset.range N, Complex.exp (Complex.I * ((2 * Real.pi * a / N * z : ℝ) : ℂ)) = 1 ∨
     (1/N : ℂ) * ∑ a ∈ Finset.range N, Complex.exp (Complex.I * ((2 * Real.pi * a / N * z : ℝ) : ℂ)) = 0) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  constructor
  · rintro rfl
    simp [hN0]
  · set w := Complex.exp (Complex.I * ((2 * Real.pi / N * z : ℝ) : ℂ)) with hw
    have e : ∀ a ∈ Finset.range N, Complex.exp (Complex.I * ((2 * Real.pi * a / N * z : ℝ) : ℂ)) = w ^ a := by
      intro a _
      rw [hw, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [Finset.sum_congr rfl e]
    have hwN : w ^ N = 1 := by
      rw [hw, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨z, by push_cast; field_simp⟩
    by_cases h1 : w = 1
    · left; simp [h1, hN0]
    · right
      have := mul_geom_sum w N
      rw [hwN, sub_self] at this
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h) h1
      · rw [h, mul_zero]

lemma heat (d : ℕ) (hd : 3 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j → ∀ y : Site d,
    walkLaw d hd {ω | position ω j = y} ≤ ENNReal.ofReal (C / (j * √j)) := by
  have hdp : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨C0, hC0, hth⟩ := theta_sum (1/d) (by positivity)
  refine ⟨8 * C0 ^ d, by positivity, fun j hj y => ?_⟩
  set N := Nat.sqrt j with hNdef
  have hN1 : 1 ≤ N := Nat.le_sqrt'.2 (by simpa using hj)
  have hNj : N * N ≤ j := Nat.sqrt_le j
  have hNj2 : j < (N + 1) * (N + 1) := Nat.lt_succ_sqrt j
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN1
  have hNc : (N:ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  let e : ℕ → ℤ → ℂ := fun a z => Complex.exp (Complex.I * ((2 * Real.pi * a / N * z : ℝ) : ℂ))
  let F : Steps d → ℂ := fun ω => ∏ i, ((1/N : ℂ) * ∑ a ∈ Finset.range N, e a (position ω j i - y i))
  have mS : MeasurableSet {ω : Steps d | position ω j = y} := meas_position hd j (MeasurableSet.singleton y)
  have mF : Measurable F := meas_dep hd j _ fun ω ω' h => by
    simp only [F, position_dep ω ω' j j le_rfl h]
  have hF01 : ∀ ω, F ω = 1 ∨ F ω = 0 := by
    intro ω
    by_cases h : ∀ i, ((1/N : ℂ) * ∑ a ∈ Finset.range N, e a (position ω j i - y i)) = 1
    · left; exact Finset.prod_eq_one fun i _ => h i
    · right
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (((chi_sum N hN1 _).2).resolve_left hi)
  have hFint : Integrable F (walkLaw d hd) := Integrable.of_bound mF.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by rcases hF01 ω with h | h <;> simp [h])
  have h1 : (walkLaw d hd).real {ω | position ω j = y} ≤ ‖∫ ω, F ω ∂(walkLaw d hd)‖ := by
    rw [← integral_indicator_one mS]
    refine le_trans ?_ (Complex.re_le_norm _)
    have : (∫ ω, F ω ∂(walkLaw d hd)).re = ∫ ω, (F ω).re ∂(walkLaw d hd) := by
      exact (integral_re hFint).symm
    rw [this]
    refine integral_mono ((integrable_const (1:ℝ)).indicator mS) hFint.re fun ω => ?_
    by_cases h : position ω j = y
    · have : F ω = 1 := Finset.prod_eq_one fun i _ => (chi_sum N hN1 _).1 (by rw [h]; simp)
      simp [Set.indicator, h, this]
    · rw [Set.indicator_of_notMem (by simpa using h)]
      rcases hF01 ω with h | h <;> simp [h]
  let θ : (Fin d → ℕ) → Fin d → ℝ := fun p i => 2 * Real.pi * (p i) / N
  let P := Fintype.piFinset (fun _ : Fin d => Finset.range N)
  have h2 : ∀ ω, F ω = (1/N:ℂ)^d * ∑ p ∈ P, Complex.exp (-(Complex.I * ((∑ i, θ p i * y i : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((∑ i, θ p i * (position ω j i : ℝ) : ℝ) : ℂ)) := by
    intro ω
    simp only [F]
    rw [Finset.prod_mul_distrib, Finset.prod_univ_sum]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    push_cast
    simp only [θ, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  have h3 : ∫ ω, F ω ∂(walkLaw d hd) = (1/N:ℂ)^d * ∑ p ∈ P, Complex.exp (-(Complex.I * ((∑ i, θ p i * y i : ℝ) : ℂ))) *
      (((∑ i, Real.cos (θ p i)) / d : ℝ) : ℂ) ^ j := by
    simp_rw [h2]
    rw [integral_const_mul, integral_finset_sum]
    · congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [integral_const_mul, walk_char]
    · intro p _
      refine Integrable.const_mul ?_ _
      refine Integrable.of_bound (meas_dep hd j _ fun ω ω' h => by
        simp only [position_dep ω ω' j j le_rfl h]).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have h4 : ∀ p ∈ P, ‖Complex.exp (-(Complex.I * ((∑ i, θ p i * y i : ℝ) : ℂ))) *
      (((∑ i, Real.cos (θ p i)) / d : ℝ) : ℂ) ^ j‖ ≤ ∏ i, Real.exp (-(j * (1/d)) * (1 - |Real.cos (2 * Real.pi * (p i) / N)|)) := by
    intro p _
    have : -(Complex.I * ((∑ i, θ p i * y i : ℝ) : ℂ)) = ((-(∑ i, θ p i * y i) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      ← Real.exp_sum, abs_div, Nat.abs_cast]
    set s := ∑ i, |Real.cos (θ p i)| with hs
    have a1 : |∑ i, Real.cos (θ p i)| / d ≤ Real.exp (s / d - 1) := by
      have := Real.add_one_le_exp (s / d - 1)
      have h5 : |∑ i, Real.cos (θ p i)| / d ≤ s / d := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
      linarith
    refine (pow_le_pow_left₀ (by positivity) a1 j).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    change _ = -(j * (1/(d:ℝ))) * (d - s)
    field_simp
    ring
  have h5 : ‖∫ ω, F ω ∂(walkLaw d hd)‖ ≤ (C0 / N)^d := by
    rw [h3, norm_mul, norm_pow, norm_div, norm_one, Complex.norm_natCast]
    have : ‖∑ p ∈ P, Complex.exp (-(Complex.I * ((∑ i, θ p i * y i : ℝ) : ℂ))) *
      (((∑ i, Real.cos (θ p i)) / d : ℝ) : ℂ) ^ j‖ ≤ C0 ^ d := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h4).trans ?_)
      have := Finset.prod_univ_sum (fun _ : Fin d => Finset.range N) (fun _ (a:ℕ) => Real.exp (-(j * (1/d)) * (1 - |Real.cos (2 * Real.pi * a / N)|)))
      rw [← this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (hth N j hN1 hNj) d
    calc (1 / (N:ℝ))^d * _ ≤ (1 / (N:ℝ))^d * C0^d := by gcongr
      _ = _ := by rw [← mul_pow]; congr 1; ring
  have h6 : (C0 / N)^d ≤ 8 * C0 ^ d / (j * √j) := by
    rw [div_pow]
    have a1 : (N:ℝ)^3 ≤ (N:ℝ)^d := pow_le_pow_right₀ (by exact_mod_cast hN1) hd
    have a2 : √(j:ℝ) ≤ 2 * N := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (j:ℝ) ≤ ((N:ℝ)+1)*(N+1) := by exact_mod_cast hNj2.le
      have : (1:ℝ) ≤ N := by exact_mod_cast hN1
      nlinarith
    have hjp : (0:ℝ) < j := by exact_mod_cast hj
    have a3 : (j:ℝ) * √j ≤ 8 * N^3 := by
      have a4 : (j:ℝ) = √j * √j := (Real.mul_self_sqrt hjp.le).symm
      calc (j:ℝ) * √j = √j ^ 3 := by nth_rewrite 1 [a4]; ring
        _ ≤ (2 * N)^3 := by gcongr
        _ = _ := by ring
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0:ℝ) < C0 ^ d := by positivity
    calc C0^d * (j * √j) ≤ C0^d * (8 * N^d) := mul_le_mul_of_nonneg_left (by linarith) this.le
      _ = _ := by ring
  rw [← ENNReal.ofReal_toReal (measure_ne_top (walkLaw d hd) _)]
  exact ENNReal.ofReal_le_ofReal (h1.trans (h5.trans h6))


lemma heat_tail (d : ℕ) (hd : 3 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 1 ≤ T → ∀ y : ℕ → Site d,
    ∑' j, walkLaw d hd {ω | position ω (T + j) = y j} ≤ ENNReal.ofReal (C / √T) := by
  obtain ⟨C, hC, h⟩ := heat d hd
  refine ⟨4 * C, by positivity, fun T hT y => ?_⟩
  have step : ∀ j : ℕ, 1 ≤ j → C / (j * √j) ≤ 4 * C / √j - 4 * C / √(j + 1 : ℕ) := by
    intro j hj
    have hj0 : (0:ℝ) < j := by exact_mod_cast hj
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
    set u := √(j:ℝ) with hu
    set v := √((j+1 : ℕ):ℝ) with hv
    have hu0 : 0 < u := Real.sqrt_pos.2 hj0
    have hv0 : 0 < v := Real.sqrt_pos.2 (by push_cast; linarith)
    have hu2 : u ^ 2 = j := Real.sq_sqrt hj0.le
    have hv2 : v ^ 2 = j + 1 := by rw [hv, Real.sq_sqrt (by positivity)]; push_cast; ring
    have hvu : v ≤ 3/2 * u := by
      apply le_of_sq_le_sq _ (by positivity) |> fun h => h
      rw [mul_pow, hu2, hv2]; nlinarith
    have huv : u ≤ v := Real.sqrt_le_sqrt (by push_cast; linarith)
    rw [div_sub_div _ _ hu0.ne' hv0.ne', div_le_div_iff₀ (by positivity) (by positivity), ← hu2]
    have e : (v - u) * (v + u) = 1 := by nlinarith
    have h1 : u * v * (v + u) ≤ 4 * u^3 := by
      have : v * (v+u) ≤ 4 * u^2 := by nlinarith
      nlinarith
    have h2 : u * v ≤ 4 * (v - u) * u ^ 3 := by
      have h3 : 0 ≤ v - u := by linarith
      calc u * v = (v - u) * (u * v * (v + u)) := by
            calc u * v = u * v * ((v - u) * (v + u)) := by rw [e, mul_one]
              _ = _ := by ring
        _ ≤ (v - u) * (4 * u^3) := by gcongr
        _ = _ := by ring
    nlinarith
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  have h1 : ∀ n : ℕ, ∑ j ∈ Finset.range n, C / (((T + j : ℕ):ℝ) * √((T + j : ℕ):ℝ)) ≤ 4 * C / √(T:ℝ) - 4 * C / √((T + n : ℕ):ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := step (T + n) (by omega)
      rw [show T + (n + 1) = T + n + 1 by ring]
      linarith
  calc ∑ j ∈ Finset.range n, walkLaw d hd {ω | position ω (T + j) = y j}
      ≤ ∑ j ∈ Finset.range n, ENNReal.ofReal (C / (((T + j : ℕ):ℝ) * √((T + j : ℕ):ℝ))) :=
        Finset.sum_le_sum fun j _ => h (T + j) (by omega) (y j)
    _ = ENNReal.ofReal (∑ j ∈ Finset.range n, C / (((T + j : ℕ):ℝ) * √((T + j : ℕ):ℝ))) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((h1 n).trans (by
        have : 0 ≤ 4 * C / √((T + n : ℕ):ℝ) := by positivity
        linarith))


lemma count_lower (d : ℕ) (hd : 3 ≤ d) (t : ℕ) : ∀ (u : Fin d × Bool → ℕ), ∑ x, u x = t →
    ENNReal.ofReal ((t.factorial : ℝ) / ((∏ x, ((u x).factorial : ℝ)) * (2 * d) ^ t)) ≤
      walkLaw d hd {ω | ∀ x, ((Finset.range t).filter fun k => ω k = x).card = u x} := by
  have hdp : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hmeas : ∀ (t : ℕ) (u : Fin d × Bool → ℕ), MeasurableSet {ω : Steps d | ∀ x, ((Finset.range t).filter fun k => ω k = x).card = u x} := by
    intro t u
    refine meas_dep (β := Prop) hd t (fun ω => ∀ x, ((Finset.range t).filter fun k => ω k = x).card = u x) (fun ω ω' h => ?_) (MeasurableSet.of_discrete (s := {p | p}))
    have : ∀ x, ((Finset.range t).filter fun k => ω k = x) = ((Finset.range t).filter fun k => ω' k = x) :=
      fun x => Finset.filter_congr fun k hk => by rw [h k (Finset.mem_range.1 hk)]
    simp only [this]
  induction t with
  | zero =>
    intro u hu
    have : ∀ x, u x = 0 := fun x => (Finset.sum_eq_zero_iff.1 hu) x (Finset.mem_univ x)
    simp [this]
  | succ t ih =>
    intro u hu
    have m0 : ∀ x : Fin d × Bool, MeasurableSet {ω : Steps d | ω 0 = x} := fun x =>
      (by fun_prop : Measurable fun ω : Steps d => ω 0) (MeasurableSet.singleton x)
    let up : Fin d × Bool → (Fin d × Bool → ℕ) := fun x => Function.update u x (u x - 1)
    let Ev : Fin d × Bool → Set (Steps d) := fun x => {ω | ω 0 = x} ∩ shft 1 ⁻¹' {ω | ∀ z, ((Finset.range t).filter fun k => ω k = z).card = up x z}
    have hEv : ∀ x, walkLaw d hd (Ev x) = ENNReal.ofReal ((2*d:ℝ)⁻¹) * walkLaw d hd {ω | ∀ z, ((Finset.range t).filter fun k => ω k = z).card = up x z} := by
      intro x
      rw [walk_markov d hd 1 _ _ (fun ω ω' h hω => by rw [Set.mem_ofPred_eq, ← h 0 one_pos]; exact hω) (m0 x) (hmeas t _)]
      congr 1
      obtain ⟨m, hm, hw, hx⟩ := walk_pi d hd
      have e := (measurePreserving_eval_infinitePi (fun _ : ℕ => m) 0)
      have : walkLaw d hd {ω | ω 0 = x} = m {x} := by
        rw [hw, ← e.measure_preimage (MeasurableSet.singleton x).nullMeasurableSet]; rfl
      rw [this, hx, ENNReal.ofReal_inv_of_pos (by positivity)]
      congr 1
      rw [show (2 * (d:ℝ)) = ((2 * d : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
    have hsub : ⋃ x ∈ Finset.univ.filter (fun x => 0 < u x), Ev x ⊆ {ω : Steps d | ∀ x, ((Finset.range (t+1)).filter fun k => ω k = x).card = u x} := by
      intro ω hω
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      obtain ⟨x, hx, h0, h1⟩ := hω
      intro z
      have h2 : ((Finset.range (t+1)).filter fun k => ω k = z).card = ((Finset.range t).filter fun k => ω (1 + k) = z).card + (if ω 0 = z then 1 else 0) := by
        simp only [Finset.card_filter]
        rw [Finset.sum_range_succ']
        simp only [add_comm]
      have h3 : ((Finset.range t).filter fun k => ω (1 + k) = z).card = up x z := by convert h1 z; rfl
      rw [h2, h3]
      have h0' : ω 0 = x := h0
      by_cases hz : z = x
      · subst hz; simp [up, h0']; omega
      · rw [h0', if_neg (Ne.symm hz)]; simp [up, hz]
    refine le_trans ?_ (measure_mono hsub)
    rw [measure_biUnion_finset (fun x _ y _ hne => Set.disjoint_left.2 fun ω h1 h2 => hne (h1.1.symm.trans h2.1))
      (fun x _ => (m0 x).inter (meas_shft 1 (hmeas t _)))]
    have hstep : ∀ x ∈ Finset.univ.filter (fun x => 0 < u x),
        ENNReal.ofReal ((t.factorial : ℝ) * u x / ((∏ x, ((u x).factorial : ℝ)) * (2 * d) ^ (t+1))) ≤ walkLaw d hd (Ev x) := by
      intro x hx
      have hx := (Finset.mem_filter.1 hx).2
      have hs : ∑ z, up x z = t := by
        have h1 := Finset.sum_update_of_mem (Finset.mem_univ x) u (u x - 1)
        have h2 := Finset.add_sum_erase Finset.univ u (Finset.mem_univ x)
        rw [Finset.sdiff_singleton_eq_erase] at h1
        simp only [up]; omega
      rw [hEv x]
      refine le_trans ?_ (mul_le_mul_right (ih (up x) hs) _)
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hp : ∏ z, ((u z).factorial : ℝ) = u x * ∏ z, ((up x z).factorial : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x), ← Finset.mul_prod_erase Finset.univ (fun z => ((up x z).factorial : ℝ)) (Finset.mem_univ x), ← mul_assoc]
        congr 1
        · simp only [up, Function.update_self]
          rw [← Nat.cast_mul, Nat.mul_factorial_pred hx.ne']
        · refine Finset.prod_congr rfl fun z hz => ?_
          simp [up, (Finset.mem_erase.1 hz).1]
      have hpp : (0:ℝ) < ∏ z, ((up x z).factorial : ℝ) := Finset.prod_pos fun z _ => by positivity
      have hux : (0:ℝ) < u x := by exact_mod_cast hx
      rw [hp]
      apply le_of_eq
      field_simp
      try ring
    refine le_trans ?_ (Finset.sum_le_sum hstep)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Finset.sum_div, ← Finset.mul_sum]
    apply le_of_eq
    congr 1
    have : ∑ x ∈ Finset.univ.filter (fun x => 0 < u x), (u x : ℝ) = t + 1 := by
      rw [Finset.sum_filter_of_ne (fun x _ h => Nat.pos_of_ne_zero (by exact_mod_cast h))]
      exact_mod_cast hu
    rw [this, Nat.factorial_succ]; push_cast; ring

lemma fact_upper (n : ℕ) (hn : 1 ≤ n) : (n.factorial : ℝ) ≤ Real.exp 1 * √n * (n / Real.exp 1) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  unfold Stirling.stirlingSeq at h
  have hp : (0:ℝ) < √(2 * ((m+1:ℕ):ℝ)) * (((m+1:ℕ):ℝ) / Real.exp 1) ^ (m+1) := by positivity
  rw [div_le_iff₀ hp] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num)]
  have : √(2:ℝ) ≠ 0 := by positivity
  field_simp

lemma conn (d : ℕ) (hd : 3 ≤ d) : ∃ (c : ℝ) (K : ℕ), 0 < c ∧ ∀ (r : ℕ) (z : Site d),
    (∀ i, |z i| ≤ 2 * r) →
    ∃ t, ENNReal.ofReal (c / (1 + r) ^ K) ≤ walkLaw d hd {ω | position ω t = z} := by
  have hdp : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨Real.exp (-(8 * d)) / (2 * Real.exp 1) ^ (2 * d), 2 * d, by positivity, fun r z hz => ?_⟩
  let m : ℕ := (1 + r) ^ 2
  let e : Fin d × Bool → ℕ := fun x => if x.2 = true then (z x.1).toNat else (-z x.1).toNat
  let u : Fin d × Bool → ℕ := fun x => m + e x
  have he : ∀ x, e x ≤ 2 * r := by
    intro x
    have := abs_le.1 (hz x.1)
    simp only [e]; split_ifs <;> omega
  have hm1 : 1 ≤ m := Nat.one_le_pow _ _ (by omega)
  refine ⟨∑ x, u x, ?_⟩
  set t := ∑ x, u x with ht
  refine le_trans ?_ ((count_lower d hd t u rfl).trans (measure_mono fun ω hω => ?_))
  · apply ENNReal.ofReal_le_ofReal
    have hcard : (Finset.univ : Finset (Fin d × Bool)).card = 2 * d := by simp [mul_comm]
    have hu0 : ∀ x, (0:ℝ) < u x := fun x => by
      have : 0 < u x := by simp only [u]; omega
      exact_mod_cast this
    set b : ℝ := (t:ℝ) / (2 * d) with hb
    have htR : (t:ℝ) = ∑ x, (u x : ℝ) := by rw [ht]; push_cast; rfl
    have hbm : (m:ℝ) ≤ b := by
      rw [hb, le_div_iff₀ (by positivity), htR]
      have : ∑ x : Fin d × Bool, (m:ℝ) ≤ ∑ x, (u x : ℝ) := Finset.sum_le_sum fun x _ => by simp [u]
      rw [Finset.sum_const, hcard] at this
      rw [nsmul_eq_mul] at this; push_cast at this; linarith
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
    have hb0 : 0 < b := lt_of_lt_of_le hm0 hbm
    have hbm2 : b ≤ m + 2 * r := by
      rw [hb, div_le_iff₀ (by positivity), htR]
      have : ∑ x : Fin d × Bool, (u x:ℝ) ≤ ∑ x : Fin d × Bool, ((m:ℝ) + 2 * r) := Finset.sum_le_sum fun x _ => by
        have := he x; simp only [u]; push_cast; gcongr; exact_mod_cast this
      rw [Finset.sum_const, hcard] at this
      rw [nsmul_eq_mul] at this; push_cast at this; linarith
    have h1 : ((t:ℝ) / Real.exp 1) ^ t ≤ t.factorial := by
      have hh := Stirling.le_factorial_stirling t
      have ht1 : 1 ≤ t := by
        have : (0:ℝ) < t := by have := hb0; rw [hb] at this; by_contra h; push Not at h; have : (t:ℝ)/(2*d) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (by positivity); linarith
        exact_mod_cast this
      refine le_trans ?_ hh
      have : 1 ≤ √(2 * Real.pi * t) := by
        rw [Real.one_le_sqrt]
        have : (1:ℝ) ≤ t := by exact_mod_cast ht1
        nlinarith [Real.pi_gt_three]
      exact le_mul_of_one_le_left (by positivity) this
    have h2 : ∀ x, ((u x).factorial : ℝ) ≤ (2 * Real.exp 1 * (1 + r)) * (u x / Real.exp 1) ^ (u x) := by
      intro x
      refine (fact_upper (u x) (by simp only [u]; omega)).trans ?_
      have h' : √(u x : ℝ) ≤ 2 * (1 + r) := by
        rw [Real.sqrt_le_left (by positivity)]
        have h5 : (e x : ℝ) ≤ 2 * r := by exact_mod_cast he x
        simp only [u, m]; push_cast
        nlinarith
      calc _ ≤ Real.exp 1 * (2 * (1 + r)) * (u x / Real.exp 1) ^ (u x) := by gcongr
        _ = _ := by ring
    have h3 : ∀ x, ((u x : ℝ) / Real.exp 1) ^ (u x) ≤ (b / Real.exp 1) ^ (u x) * Real.exp ((u x : ℝ) * (u x / b - 1)) := by
      intro x
      rw [Real.exp_nat_mul, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have := Real.add_one_le_exp ((u x : ℝ) / b - 1)
      calc (u x : ℝ) / Real.exp 1 = b / Real.exp 1 * (u x / b) := by field_simp
        _ ≤ _ := by gcongr; linarith
    have h4 : ∑ x, ((u x : ℝ) * (u x / b - 1)) ≤ 8 * d := by
      have e1 : ∑ x, ((u x : ℝ) * (u x / b - 1)) = ∑ x, ((u x : ℝ) - b)^2 / b := by
        have : ∀ x, ((u x : ℝ) - b)^2 / b = (u x : ℝ) * (u x / b - 1) - (u x - b) := fun x => by field_simp; try ring
        simp_rw [this]
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← htR, Finset.sum_const, hcard]
        have : ((2 * d : ℕ) • b : ℝ) = t := by rw [hb]; simp; field_simp
        rw [this]; ring
      rw [e1]
      have : ∀ x ∈ (Finset.univ : Finset (Fin d × Bool)), ((u x : ℝ) - b)^2 / b ≤ 4 := by
        intro x _
        rw [div_le_iff₀ hb0]
        have h5 : (e x : ℝ) ≤ 2 * r := by exact_mod_cast he x
        have h6 : (0:ℝ) ≤ e x := by positivity
        have h7 : |(u x : ℝ) - b| ≤ 2 * r := by
          rw [abs_le]; simp only [u]; push_cast; constructor <;> linarith
        have h8 : ((u x : ℝ) - b)^2 ≤ (2 * r)^2 := by rw [← sq_abs]; gcongr
        have h9 : (r:ℝ)^2 ≤ m := by simp only [m]; push_cast; gcongr; linarith
        nlinarith
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_const, hcard]; simp; linarith
    have h5 : ∏ x, ((u x).factorial : ℝ) ≤ (2 * Real.exp 1 * (1 + r))^(2*d) * ((b / Real.exp 1)^t * Real.exp (8 * d)) := by
      calc ∏ x, ((u x).factorial : ℝ) ≤ ∏ x, ((2 * Real.exp 1 * (1 + r)) * ((b / Real.exp 1) ^ (u x) * Real.exp ((u x : ℝ) * (u x / b - 1)))) :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun x _ => (h2 x).trans (by gcongr; exact h3 x)
        _ = (2 * Real.exp 1 * (1 + r))^(2*d) * ((b / Real.exp 1)^t * Real.exp (∑ x, ((u x : ℝ) * (u x / b - 1)))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Real.exp_sum]
        _ ≤ _ := by gcongr
    have hpos : (0:ℝ) < ∏ x, ((u x).factorial : ℝ) := Finset.prod_pos fun _ _ => by positivity
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ h1
    have h6 : b ^ t * (2 * d) ^ t = (t:ℝ)^t := by rw [← mul_pow, hb]; congr 1; field_simp
    calc _ ≤ Real.exp (-(8 * d)) / (2 * Real.exp 1) ^ (2 * d) / (1 + r) ^ (2 * d) * ((2 * Real.exp 1 * (1 + r))^(2*d) * ((b / Real.exp 1)^t * Real.exp (8 * d)) * (2 * d)^t) := by gcongr
      _ = (Real.exp (-(8 * d)) * Real.exp (8 * d)) * ((b^t * (2*d)^t) / Real.exp 1 ^ t) := by
          rw [mul_pow (2 * Real.exp 1), div_pow]; field_simp
      _ = _ := by rw [h6, ← Real.exp_add]; simp [div_pow]
      _ ≤ _ := le_rfl
  · simp only [Set.mem_ofPred_eq] at hω ⊢
    funext i
    have e1 : position ω t i = (((Finset.range t).filter fun k => ω k = (i, true)).card : ℤ) - (((Finset.range t).filter fun k => ω k = (i, false)).card : ℤ) := by
      simp only [position, Finset.card_filter]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases h : ω k with ⟨a, b⟩
      by_cases ha : a = i <;> cases b <;> simp [ha]
    rw [e1, hω, hω]
    simp only [u, e]
    push_cast
    simp
    try omega


lemma card_cube_le {d : ℕ} (z : Site d) (r : ℕ) : (cube z r).card ≤ (2 * r + 1) ^ d := by
  unfold cube
  exact Finset.card_image_le.trans (by simp)

lemma near_late (d : ℕ) (hd : 3 ≤ d) (C : ℝ) (hC : ∀ T : ℕ, 1 ≤ T → ∀ y : ℕ → Site d,
    ∑' j, walkLaw d hd {ω | position ω (T + j) = y j} ≤ ENNReal.ofReal (C / √T))
    (K : Finset (Site d)) (x : Site d) (T : ℕ) (hT : 1 ≤ T) :
    walkLaw d hd {ω | ∃ j ≥ T, x + position ω j ∈ K} ≤ K.card * ENNReal.ofReal (C / √T) := by
  have : {ω : Steps d | ∃ j ≥ T, x + position ω j ∈ K} ⊆ ⋃ y ∈ K, ⋃ j, {ω | position ω (T + j) = y - x} := by
    rintro ω ⟨j, hj, h⟩
    simp only [Set.mem_iUnion]
    exact ⟨_, h, j - T, by simp [Nat.add_sub_cancel' hj]⟩
  refine (measure_mono this).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun y _ => (measure_iUnion_le _).trans (hC T hT _)

lemma dur_ind (d : ℕ) (hd : 3 ≤ d) (C : ℝ) (hC : ∀ T : ℕ, 1 ≤ T → ∀ y : ℕ → Site d,
    ∑' j, walkLaw d hd {ω | position ω (T + j) = y j} ≤ ENNReal.ofReal (C / √T))
    (K : Finset (Site d)) (cr : ENNReal) (hcr0 : cr ≠ 0)
    (hcr : ∀ x ∈ K, ∀ y ∈ K, ∃ t, cr ≤ walkLaw d hd {ω | position ω t = y - x}) (T : ℕ) (hT : 1 ≤ T) (a : ℕ) :
    ∀ A ⊆ K, A.card = a → ∀ x ∈ K,
      walkLaw d hd (Cov A x ∩ {ω | ∃ j ≥ (a + 1) * T, x + position ω j ∈ K}) ≤
        (a + 1 : ℕ) * (K.card * ENNReal.ofReal (C / √T) * cr⁻¹) * walkLaw d hd (Cov A x) := by
  induction a with
  | zero =>
    intro A hA hcard x hx
    have hA0 : A = ∅ := Finset.card_eq_zero.1 hcard
    have h1 : Cov A x = Set.univ := by rw [hA0]; ext; simp [Cov]
    have hcr1 : 1 ≤ cr⁻¹ := by
      obtain ⟨t, ht⟩ := hcr x hx x hx
      exact ENNReal.one_le_inv.2 (ht.trans prob_le_one)
    rw [h1, Set.univ_inter, measure_univ, mul_one]
    simp only [zero_add, one_mul, Nat.cast_one]
    exact (near_late d hd C hC K x T hT).trans (le_mul_of_one_le_right' hcr1)
  | succ a ih =>
    intro A hA hcard x hx
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    set ε := (K.card * ENNReal.ofReal (C / √T) * cr⁻¹) with hε
    have hcrT : cr ≠ ⊤ := by
      obtain ⟨t, ht⟩ := hcr x hx x hx
      exact ne_top_of_le_ne_top (measure_ne_top _ _) ht
    let B : Site d → Set (Steps d) := fun y => Cov (A.erase y) y ∩ {ω | ∃ j ≥ (a + 1) * T, y + position ω j ∈ K}
    have mB : ∀ y, MeasurableSet (B y) := fun y => (meas_Cov hd _ _).inter (by
      have : {ω : Steps d | ∃ j ≥ (a + 1) * T, y + position ω j ∈ K} = ⋃ j ∈ Set.Ici ((a+1)*T), {ω | y + position ω j ∈ K} := by
        ext; simp
      rw [this]
      exact MeasurableSet.biUnion (Set.to_countable _) fun j _ => meas_pos_mem hd (fun p => y + p ∈ K) j)
    have hsub : Cov A x ∩ {ω | ∃ j ≥ (a + 1 + 1) * T, x + position ω j ∈ K} ⊆
        {ω | ∀ y ∈ A, ∃ j ≥ T, x + position ω j = y} ∪ ⋃ j, ⋃ y ∈ A, (Hit A x j y ∩ shft j ⁻¹' B y) := by
      rintro ω ⟨h1, i, hi, h2⟩
      obtain ⟨j, y, hy, h3, h4⟩ := cov_erase A x hne ω h1
      by_cases hj : j < T
      · right
        simp only [Set.mem_iUnion]
        refine ⟨j, y, hy, h3, h4, i - j, ?_, ?_⟩
        · have : (a + 1 + 1) * T = (a+1) * T + T := by ring
          simp only [ge_iff_le] at hi ⊢; omega
        · have : j ≤ i := by nlinarith
          rw [← h3.1, add_assoc, ← position_add', Nat.add_sub_cancel' this]; exact h2
      · left
        intro z hz
        obtain ⟨i, hi⟩ := h1 z hz
        refine ⟨i, ?_, hi⟩
        by_contra hlt
        exact h3.2 i (by omega) (hi ▸ hz)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    have hL := late_cov d hd A hne x T (cr⁻¹ * walkLaw d hd (Cov A x)) (fun y hy => by
      obtain ⟨t, ht⟩ := hcr x hx y (hA hy)
      rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hcr0) (Or.inl hcrT), mul_comm]
      exact (mul_le_mul_left ht _).trans (harnack d hd A x y t))
    have hL2 : walkLaw d hd {ω | ∀ y ∈ A, ∃ j ≥ T, x + position ω j = y} ≤ ε * walkLaw d hd (Cov A x) := by
      refine hL.trans ?_
      have : ∀ y ∈ A, (∑' j, walkLaw d hd {ω | position ω (T + j) = y - x}) * (cr⁻¹ * walkLaw d hd (Cov A x)) ≤
          ENNReal.ofReal (C / √T) * (cr⁻¹ * walkLaw d hd (Cov A x)) := fun y _ => by
        gcongr; exact hC T hT _
      refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
      rw [nsmul_eq_mul, hε, mul_assoc, mul_assoc]
      gcongr
    have hR : walkLaw d hd (⋃ j, ⋃ y ∈ A, (Hit A x j y ∩ shft j ⁻¹' B y)) ≤ (a + 1 : ℕ) * ε * walkLaw d hd (Cov A x) := by
      refine (measure_iUnion_le _).trans ?_
      refine le_trans ?_ (mul_le_mul_right (hit_sum_le d hd A x) _)
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun j => (measure_biUnion_finset_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      rw [walk_markov d hd j _ _ (dep_Hit A x j y) (meas_Hit hd A x j y) (mB y)]
      have := ih (A.erase y) ((Finset.erase_subset _ _).trans hA) (by rw [Finset.card_erase_of_mem hy]; omega) y (hA hy)
      calc _ ≤ walkLaw d hd (Hit A x j y) * ((a + 1 : ℕ) * ε * walkLaw d hd (Cov (A.erase y) y)) := by gcongr
        _ = _ := by ring
    refine (add_le_add hL2 hR).trans (le_of_eq ?_)
    push_cast; ring

lemma dur (d : ℕ) (hd : 3 ≤ d) : ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (r h : ℕ), 1 ≤ h → ∀ x ∈ cube (0 : Site d) r,
    walkLaw d hd (Cov (cube 0 r) x ∩ {ω | ∃ j ≥ h, x + position ω j ∈ cube (0 : Site d) r}) ≤
      ENNReal.ofReal (C * (1 + r) ^ K / √h) * walkLaw d hd (Cov (cube 0 r) x) := by
  obtain ⟨C, hC, hT⟩ := heat_tail d hd
  obtain ⟨c, K, hc, hconn⟩ := conn d hd
  refine ⟨(2 * C / c + 1) * (2 ^ (d+1)) ^ 3, 3 * d + K, by positivity, fun r h hh x hx => ?_⟩
  set V := (cube (0 : Site d) r).card with hV
  set W : ℝ := 2 ^ (d+1) * (1 + r) ^ d with hW
  have hr1 : (1:ℝ) ≤ 1 + r := by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have hW1 : 1 ≤ W := by
    have h1 : (1:ℝ) ≤ 2 ^ (d+1) := one_le_pow₀ (by norm_num)
    have h2 : (1:ℝ) ≤ (1 + r) ^ d := one_le_pow₀ hr1
    nlinarith
  have hVW : (V:ℝ) + 1 ≤ W := by
    have h1 : (V:ℝ) ≤ (2 * r + 1) ^ d := by exact_mod_cast card_cube_le 0 r
    have h2 : ((2:ℝ) * r + 1) ^ d ≤ (2 * (1 + r)) ^ d := by gcongr; linarith
    have h3 : (1:ℝ) ≤ (2 * (1 + r)) ^ d := one_le_pow₀ (by linarith)
    rw [hW, pow_succ]; rw [mul_pow] at h2 h3; nlinarith
  have hh0 : (0:ℝ) < h := by exact_mod_cast hh
  have eC : (2 * C / c + 1) * (2 ^ (d+1)) ^ 3 * (1 + (r:ℝ)) ^ (3 * d + K) = (2 * C / c + 1) * W ^ 3 * (1 + r)^K := by
    rw [hW]; ring
  rw [eC]
  have hrK : (1:ℝ) ≤ (1 + r)^K := one_le_pow₀ hr1
  have hsq : ∀ w : ℝ, 1 ≤ w → √w ≤ w := fun w hw => by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  by_cases hT0 : h / (V + 1) = 0
  · have h1 : h < V + 1 := by
      by_contra hcon
      have := Nat.div_pos (not_lt.1 hcon) (by omega : 0 < V + 1); omega
    have h2 : (h:ℝ) ≤ W := le_trans (by exact_mod_cast h1.le) hVW
    refine (measure_mono Set.inter_subset_left).trans (le_mul_of_one_le_left' ?_)
    rw [ENNReal.one_le_ofReal, one_le_div (Real.sqrt_pos.2 hh0)]
    have h3 : √(h:ℝ) ≤ W := (Real.sqrt_le_sqrt h2).trans (hsq W hW1)
    refine h3.trans ?_
    have h4 : W ≤ W^3 := le_self_pow₀ hW1 (by norm_num)
    have h5 : (1:ℝ) ≤ 2 * C / c + 1 := by have : 0 < 2 * C / c := by positivity
                                          linarith
    calc W ≤ 1 * W^3 * 1 := by linarith
      _ ≤ _ := by gcongr
  · set T := h / (V+1) with hTdef
    have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT0
    have hTh : (V + 1) * T ≤ h := Nat.mul_div_le h (V+1)
    have hTh2 : h < (V+1) * (T + 1) := Nat.lt_mul_div_succ h (by omega)
    have hsub : Cov (cube 0 r) x ∩ {ω | ∃ j ≥ h, x + position ω j ∈ cube (0 : Site d) r} ⊆
        Cov (cube 0 r) x ∩ {ω | ∃ j ≥ (V + 1) * T, x + position ω j ∈ cube (0 : Site d) r} := by
      rintro ω ⟨h1, j, hj, h2⟩; exact ⟨h1, j, le_trans hTh hj, h2⟩
    have hcp : 0 < c / (1 + (r:ℝ))^K := by positivity
    refine (measure_mono hsub).trans ((dur_ind d hd C hT (cube 0 r) (ENNReal.ofReal (c / (1 + r)^K))
      (by simpa using hcp) (fun x hx y hy => hconn r (y - x) fun i => ?_) T hT1 V _ subset_rfl hV.symm x hx).trans ?_)
    · have h1 := abs_le.1 ((mem_cube' 0 x r).1 hx i)
      have h2 := abs_le.1 ((mem_cube' 0 y r).1 hy i)
      simp only [Pi.zero_apply, sub_zero] at h1 h2
      rw [abs_le]; simp only [Pi.sub_apply]; constructor <;> omega
    · refine mul_le_mul_left ?_ _
      rw [← ENNReal.ofReal_inv_of_pos hcp, ← hV, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hTp : (0:ℝ) < T := by exact_mod_cast hT1
      have h1 : (h:ℝ) ≤ 2 * W * T := by
        have a1 : (h:ℝ) ≤ (V+1) * (T+1) := by exact_mod_cast hTh2.le
        have a2 : (1:ℝ) ≤ T := by exact_mod_cast hT1
        nlinarith
      have h2 : √(h:ℝ) ≤ 2 * W * √T := by
        calc √(h:ℝ) ≤ √(2 * W * T) := Real.sqrt_le_sqrt h1
          _ = √(2 * W) * √T := Real.sqrt_mul (by positivity) _
          _ ≤ _ := by gcongr; exact hsq _ (by linarith)
      have hsT : 0 < √(T:ℝ) := Real.sqrt_pos.2 hTp
      have hsh : 0 < √(h:ℝ) := Real.sqrt_pos.2 hh0
      have h3 : 1 / √(T:ℝ) ≤ 2 * W / √h := by
        rw [div_le_div_iff₀ hsT hsh]; linarith
      have hV0 : (0:ℝ) ≤ V := by positivity
      calc ((V + 1 : ℕ):ℝ) * (V * (C / √T) * (c / (1 + (r:ℝ))^K)⁻¹)
          = ((V:ℝ) + 1) * V * (C / c * (1 + r)^K) * (1 / √T) := by push_cast; field_simp
        _ ≤ W * W * (C / c * (1 + r)^K) * (2 * W / √h) := by gcongr; linarith
        _ = (2 * C / c) * W^3 * (1+r)^K / √h := by ring
        _ ≤ _ := by gcongr; linarith

lemma pos_bound {d : ℕ} (ω : Steps d) (j : ℕ) (i : Fin d) : |position ω j i| ≤ j := by
  simp only [position]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ k ∈ Finset.range j, |(if (ω k).1 = i then (if (ω k).2 = true then (1 : ℤ) else -1) else 0)| ≤ 1 := by
    intro k _; split_ifs <;> simp
  exact (Finset.sum_le_sum this).trans (by simp)

lemma sep_cov (d : ℕ) (hd : 3 ≤ d) (C : ℝ) (hC : ∀ T : ℕ, 1 ≤ T → ∀ y : ℕ → Site d,
    ∑' j, walkLaw d hd {ω | position ω (T + j) = y j} ≤ ENNReal.ofReal (C / √T))
    (s : ℕ) (hs : 1 ≤ s) (i0 : Fin d) (q a : ℕ) (haq : a ≤ q) : ∀ A : Finset (Site d), A.card = a →
    (∀ y ∈ A, ∀ y' ∈ A, y ≠ y' → (s:ℤ) ≤ |y i0 - y' i0|) → ∀ x : Site d, (∀ y ∈ A, (s:ℤ) ≤ |y i0 - x i0|) →
    walkLaw d hd (Cov A x) ≤ (q * ENNReal.ofReal (C / √s)) ^ a := by
  induction a with
  | zero => intro A _ _ x _; simpa using prob_le_one
  | succ a ih =>
    intro A hcard hsep x hx
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    have hsub : Cov A x ⊆ ⋃ y ∈ A, ⋃ j, ({ω | position ω (s + j) = y - x} ∩ shft (s + j) ⁻¹' Cov (A.erase y) y) := by
      intro ω hω
      obtain ⟨j, y, hy, h3, h4⟩ := cov_erase A x hne ω hω
      have hj : s ≤ j := by
        have h5 := hx y hy
        have h6 := pos_bound ω j i0
        rw [← h3.1] at h5
        simp only [Pi.add_apply, add_sub_cancel_left] at h5
        exact_mod_cast h5.trans h6
      simp only [Set.mem_iUnion]
      refine ⟨y, hy, j - s, ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, Nat.add_sub_cancel' hj]; rw [← h3.1]; abel
      · rw [Nat.add_sub_cancel' hj]; exact h4
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have : ∀ y ∈ A, walkLaw d hd (⋃ j, ({ω | position ω (s + j) = y - x} ∩ shft (s + j) ⁻¹' Cov (A.erase y) y)) ≤
        ENNReal.ofReal (C / √s) * (q * ENNReal.ofReal (C / √s)) ^ a := by
      intro y hy
      refine (measure_iUnion_le _).trans ?_
      have h1 := ih (by omega) (A.erase y) (by rw [Finset.card_erase_of_mem hy]; omega)
        (fun u hu v hv => hsep u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)) y
        (fun u hu => hsep u (Finset.mem_of_mem_erase hu) y hy (Finset.ne_of_mem_erase hu))
      refine le_trans ?_ (mul_le_mul_left (hC s hs fun _ => y - x) _)
      rw [← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun j => ?_
      · rw [walk_markov d hd (s+j) _ _ (dep_pos (fun p => p = y - x) (s+j)) (meas_pos_mem hd (fun p => p = y - x) (s+j)) (meas_Cov hd _ y)]
        gcongr

    refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
    rw [nsmul_eq_mul, pow_succ', mul_assoc, hcard]
    gcongr

lemma cover_small (d : ℕ) (hd : 3 ≤ d) (Q : ℕ) (hQ : 1 ≤ Q) : ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, ∀ x ∈ cube (0 : Site d) r,
    walkLaw d hd (Cov (cube 0 r) x) ≤ ENNReal.ofReal (C / (1 + r) ^ Q) := by
  obtain ⟨C, hC, hT⟩ := heat_tail d hd
  set q := 2 * Q with hq
  refine ⟨((q * C)^2 * (2 * q)) ^ Q + (1 + q) ^ Q, by positivity, fun r x hx => ?_⟩
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  by_cases hrq : r < q
  · refine prob_le_one.trans ?_
    rw [ENNReal.one_le_ofReal, one_le_div (by positivity)]
    have : (1 + (r:ℝ))^Q ≤ (1 + q)^Q := by gcongr
    have h2 : 0 ≤ (((q:ℝ) * C)^2 * (2 * q)) ^ Q := by positivity
    linarith
  · push Not at hrq
    set s := r / q with hs
    have hs1 : 1 ≤ s := Nat.div_pos hrq (by omega)
    have hsr : q * s ≤ r := Nat.mul_div_le r q
    have hsr2 : r < q * (s + 1) := Nat.lt_mul_div_succ r (by omega)
    let i0 : Fin d := ⟨0, by omega⟩
    let σ : ℤ := if x i0 ≤ 0 then 1 else -1
    let pt : ℕ → Site d := fun k i => if i = i0 then σ * ((k + 1) * s : ℕ) else 0
    let A := (Finset.range q).image pt
    have hpt : ∀ k, pt k i0 = σ * ((k + 1) * s : ℕ) := fun k => by simp [pt]
    have hσ : |σ| = 1 := by simp only [σ]; split_ifs <;> simp
    have hdiff : ∀ k k' : ℕ, k ≠ k' → (s:ℤ) ≤ |pt k i0 - pt k' i0| := by
      intro k k' hkk
      rw [hpt, hpt, ← mul_sub, abs_mul, hσ, one_mul]
      have : (((k+1)*s : ℕ):ℤ) - ((k'+1)*s : ℕ) = ((k:ℤ) - k') * s := by push_cast; ring
      rw [this, abs_mul, Nat.abs_cast]
      have : 1 ≤ |(k:ℤ) - k'| := Int.one_le_abs (by omega)
      nlinarith
    have hAcard : A.card = q := by
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro k k' h
      by_contra hne
      have := hdiff k k' hne
      rw [h, sub_self, abs_zero] at this; omega
    have hAsub : A ⊆ cube 0 r := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
      have hk := Finset.mem_range.1 hk
      rw [mem_cube']; intro i
      by_cases hi : i = i0
      · subst hi
        rw [hpt, Pi.zero_apply, sub_zero, abs_mul, hσ, one_mul, Nat.abs_cast]
        have : (k+1) * s ≤ q * s := Nat.mul_le_mul_right _ hk
        exact_mod_cast this.trans hsr
      · simp [pt, hi]
    have hbd := sep_cov d hd C hT s hs1 i0 q q le_rfl A hAcard (by
      intro y hy y' hy' hne
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨k', _, rfl⟩ := Finset.mem_image.1 hy'
      exact hdiff k k' fun h => hne (by rw [h])) x (by
      intro y hy
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hy
      rw [hpt]
      have h1 : (s:ℤ) ≤ ((k+1)*s : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left s (by omega)
      simp only [σ]; split_ifs with h
      · refine le_trans ?_ (le_abs_self _); linarith
      · refine le_trans ?_ (neg_le_abs _); linarith)
    refine (measure_mono (show Cov (cube 0 r) x ⊆ Cov A x from fun ω hω y hy => hω y (hAsub hy))).trans (hbd.trans ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hs0 : (0:ℝ) < s := by exact_mod_cast hs1
    have hqp : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have h1 : (1 + (r:ℝ)) ≤ 2 * q * s := by
      have : r + 1 ≤ q * (s+1) := hsr2
      have h2 : ((r:ℝ) + 1) ≤ q * (s+1) := by exact_mod_cast this
      have h3 : (1:ℝ) ≤ s := by exact_mod_cast hs1
      nlinarith
    calc ((q:ℝ) * (C / √s)) ^ q = ((q * C)^2 / s) ^ Q := by
          nth_rewrite 2 [hq]
          rw [pow_mul]; congr 1
          rw [mul_pow, div_pow, Real.sq_sqrt hs0.le]; ring
      _ ≤ ((q * C)^2 * (2 * q) / (1 + r)) ^ Q := by
          apply pow_le_pow_left₀ (by positivity)
          rw [div_le_div_iff₀ hs0 (by positivity), mul_assoc]
          gcongr
      _ = ((q * C)^2 * (2 * q)) ^ Q / (1 + r) ^ Q := by rw [div_pow]
      _ ≤ _ := by gcongr; linarith [show (0:ℝ) ≤ (1 + (q:ℝ))^Q by positivity]


def EdgeT (n B h t : ℕ) : Prop := ¬ ∃ i < n / B, i * B + h ≤ t ∧ t + h ≤ (i + 1) * B

def BadEv (d : ℕ) (n B h r t : ℕ) (w : Site d) : Set (Steps d) :=
  {ω | shft t ω ∈ Cov (cube 0 r) w ∧ (EdgeT n B h t ∨ (∃ j ≥ h, w + position (shft t ω) j ∈ cube (0 : Site d) r) ∨
    (∃ t', t' + h ≤ t ∧ position ω t' - position ω t + w ∈ cube (0 : Site d) r))}

open scoped Classical in
noncomputable def BadSet {d : ℕ} (ω : Steps d) (n B h r : ℕ) : Finset (ℕ × Site d) :=
  ((Finset.Icc 1 n) ×ˢ cube 0 r).filter (fun p => ω ∈ BadEv d n B h r p.1 p.2)

lemma meas_late {d : ℕ} (hd : 3 ≤ d) (h : ℕ) (w : Site d) (K : Finset (Site d)) :
    MeasurableSet {ω : Steps d | ∃ j ≥ h, w + position ω j ∈ K} := by
  have : {ω : Steps d | ∃ j ≥ h, w + position ω j ∈ K} = ⋃ j ∈ Set.Ici h, {ω | w + position ω j ∈ K} := by
    ext; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun j _ => meas_pos_mem hd (fun p => w + p ∈ K) j

lemma dep_past {d : ℕ} (h r t : ℕ) (hh : 1 ≤ h) (w : Site d) :
    Dep t {ω : Steps d | ∃ t', t' + h ≤ t ∧ position ω t' - position ω t + w ∈ cube (0 : Site d) r} := by
  rintro ω ω' hω ⟨t', h1, h2⟩
  refine ⟨t', h1, ?_⟩
  rwa [← position_dep ω ω' t t' (by omega) hω, ← position_dep ω ω' t t le_rfl hω]

lemma meas_past {d : ℕ} (hd : 3 ≤ d) (h r t : ℕ) (hh : 1 ≤ h) (w : Site d) :
    MeasurableSet {ω : Steps d | ∃ t', t' + h ≤ t ∧ position ω t' - position ω t + w ∈ cube (0 : Site d) r} :=
  meas_dep (β := Prop) hd t (fun ω => ω ∈ {ω : Steps d | ∃ t', t' + h ≤ t ∧ position ω t' - position ω t + w ∈ cube (0 : Site d) r})
    (fun ω ω' hω => propext ⟨dep_past h r t hh w ω ω' hω, dep_past h r t hh w ω' ω fun k hk => (hω k hk).symm⟩)
    (MeasurableSet.of_discrete (s := {p | p}))

lemma meas_BadEv {d : ℕ} (hd : 3 ≤ d) (n B h r t : ℕ) (hh : 1 ≤ h) (w : Site d) : MeasurableSet (BadEv d n B h r t w) :=
  (meas_shft t (meas_Cov hd _ _)).inter ((MeasurableSet.const _).union
    ((meas_shft t (meas_late hd h w _)).union (meas_past hd h r t hh w)))

lemma past_le (d : ℕ) (hd : 3 ≤ d) (C : ℝ) (hC : ∀ T : ℕ, 1 ≤ T → ∀ y : ℕ → Site d,
    ∑' j, walkLaw d hd {ω | position ω (T + j) = y j} ≤ ENNReal.ofReal (C / √T)) (h r t : ℕ) (hh : 1 ≤ h) (w : Site d) :
    walkLaw d hd {ω : Steps d | ∃ t', t' + h ≤ t ∧ position ω t' - position ω t + w ∈ cube (0 : Site d) r} ≤
      (cube (0 : Site d) r).card * ENNReal.ofReal (C / √h) := by
  have hsub : {ω : Steps d | ∃ t', t' + h ≤ t ∧ position ω t' - position ω t + w ∈ cube (0 : Site d) r} ⊆
      ⋃ y ∈ cube (0 : Site d) r, ⋃ j, (if h + j ≤ t then shft (t - (h + j)) ⁻¹' {ω | position ω (h + j) = w - y} else ∅) := by
    rintro ω ⟨t', h1, h2⟩
    simp only [Set.mem_iUnion]
    refine ⟨_, h2, t - t' - h, ?_⟩
    have e1 : h + (t - t' - h) = t - t' := by omega
    have e2 : t - (t - t') = t' := by omega
    rw [e1, if_pos (by omega), e2]
    have := position_add' ω t' (t - t')
    rw [Nat.add_sub_cancel' (by omega : t' ≤ t)] at this
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [this]; abel
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun y _ => (measure_iUnion_le _).trans (le_trans (ENNReal.tsum_le_tsum fun j => ?_) (hC h hh fun _ => w - y))
  split_ifs
  · rw [walk_shft d hd _ _ (meas_pos_mem hd (fun p => p = w - y) (h+j))]
  · simp

lemma edge_card (n B h : ℕ) (hB : 1 ≤ B) (S : Finset ℕ) (hS : ∀ t ∈ S, t ≤ n ∧ EdgeT n B h t) :
    S.card ≤ 2 * h * (n / B) + B := by
  have hsub : S ⊆ ((Finset.range (n / B)).biUnion fun i => Finset.Ico (i * B) (i * B + h) ∪ Finset.Ioc ((i+1) * B - h) ((i + 1) * B)) ∪ Finset.Icc (n / B * B) n := by
    intro t ht
    obtain ⟨h1, h2⟩ := hS t ht
    rw [Finset.mem_union]
    have a1 : t / B * B ≤ t := Nat.div_mul_le_self t B
    have a2 : t < (t / B + 1) * B := by rw [mul_comm]; exact Nat.lt_mul_div_succ t (by omega)
    by_cases hi : t / B < n / B
    · left
      rw [Finset.mem_biUnion]
      refine ⟨t / B, Finset.mem_range.2 hi, ?_⟩
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
      by_contra hcon
      refine h2 ⟨t / B, hi, ?_, ?_⟩ <;> omega
    · right
      rw [Finset.mem_Icc]
      exact ⟨(Nat.mul_le_mul_right B (not_lt.1 hi)).trans a1, h1⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_))
  · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ (2 * h) fun i _ => ?_).trans ?_)
    · refine (Finset.card_union_le _ _).trans ?_
      rw [Nat.card_Ico, Nat.card_Ioc]; omega
    · simp [mul_comm]
  · rw [Nat.card_Icc]
    have := Nat.lt_mul_div_succ n (by omega : 0 < B)
    have : n < n / B * B + B := by rw [mul_comm]; rwa [mul_add, mul_one] at this
    omega

lemma bad_mean (d : ℕ) (hd : 3 ≤ d) : ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (r n B h : ℕ), 1 ≤ h → 1 ≤ B → ∀ p : ℝ, 0 ≤ p →
    (∀ w ∈ cube (0 : Site d) r, walkLaw d hd (Cov (cube 0 r) w) ≤ ENNReal.ofReal p) →
    ∫⁻ ω, ((BadSet ω n B h r).card : ENNReal) ∂(walkLaw d hd) ≤
      ENNReal.ofReal (C * (1 + r) ^ K * (h * (n / B : ℝ) + B + n / √h) * p) := by
  obtain ⟨C1, K1, hC1, hdur⟩ := dur d hd
  obtain ⟨C2, hC2, hT⟩ := heat_tail d hd
  refine ⟨2 ^ d * (2 + C1 + 2 ^ d * C2), d + (K1 + d), by positivity, fun r n B h hh hB p hp hpw => ?_⟩
  set V := (cube (0 : Site d) r).card with hV
  have hr1 : (1:ℝ) ≤ 1 + r := by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have hVW : (V:ℝ) ≤ 2 ^ d * (1 + r) ^ d := by
    have h1 : (V:ℝ) ≤ (2 * r + 1) ^ d := by exact_mod_cast card_cube_le 0 r
    refine h1.trans ?_
    rw [← mul_pow]; gcongr; linarith
  classical
  have e1 : ∀ ω : Steps d, ((BadSet ω n B h r).card : ENNReal) = ∑ q ∈ (Finset.Icc 1 n) ×ˢ cube (0 : Site d) r, (BadEv d n B h r q.1 q.2).indicator 1 ω := by
    intro ω
    unfold BadSet
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [Set.indicator]
  simp_rw [e1]
  rw [lintegral_finsetSum _ (fun q _ => measurable_one.indicator (meas_BadEv hd n B h r q.1 hh q.2))]
  simp_rw [lintegral_indicator_one (meas_BadEv hd n B h r _ hh _)]
  set D := ENNReal.ofReal (C1 * (1 + r) ^ K1 / √h) + V * ENNReal.ofReal (C2 / √h) with hD
  have hev : ∀ t, ∀ w ∈ cube (0 : Site d) r, walkLaw d hd (BadEv d n B h r t w) ≤ ((if EdgeT n B h t then 1 else 0) + D) * ENNReal.ofReal p := by
    intro t w hw
    have hsub : BadEv d n B h r t w ⊆ (if EdgeT n B h t then shft t ⁻¹' (Cov (cube 0 r) w) else ∅) ∪
      (shft t ⁻¹' (Cov (cube 0 r) w ∩ {ω | ∃ j ≥ h, w + position ω j ∈ cube (0 : Site d) r}) ∪
        ({ω : Steps d | ∃ t', t' + h ≤ t ∧ position ω t' - position ω t + w ∈ cube (0 : Site d) r} ∩ shft t ⁻¹' (Cov (cube 0 r) w))) := by
      rintro ω ⟨h1, h2 | h2 | h2⟩
      · left; rw [if_pos h2]; exact h1
      · right; left; exact ⟨h1, h2⟩
      · right; right; exact ⟨h2, h1⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [add_mul]
    refine add_le_add ?_ ((measure_union_le _ _).trans ?_)
    · split_ifs
      · rw [walk_shft d hd _ _ (meas_Cov hd _ _), one_mul]; exact hpw w hw
      · simp
    · rw [hD, add_mul]
      refine add_le_add ?_ ?_
      · rw [walk_shft d hd _ _ ((meas_Cov hd _ _).inter (meas_late hd h w _))]
        refine (hdur r h hh w hw).trans ?_
        gcongr; exact hpw w hw
      · rw [walk_markov d hd t _ _ (dep_past h r t hh w) (meas_past hd h r t hh w) (meas_Cov hd _ _)]
        exact mul_le_mul' (past_le d hd C2 hT h r t hh w) (hpw w hw)
  rw [Finset.sum_product]
  have h3 : ∑ t ∈ Finset.Icc 1 n, ∑ w ∈ cube (0 : Site d) r, walkLaw d hd (BadEv d n B h r t w) ≤
      ∑ t ∈ Finset.Icc 1 n, (V : ENNReal) * (((if EdgeT n B h t then 1 else 0) + D) * ENNReal.ofReal p) := by
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun w hw => hev t w hw
  refine h3.trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hE := edge_card n B h hB ((Finset.Icc 1 n).filter fun t => EdgeT n B h t) (fun t ht => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 ht; exact ⟨(Finset.mem_Icc.1 a).2, b⟩)
  set E := ((Finset.Icc 1 n).filter fun t => EdgeT n B h t).card
  have hER : (E:ℝ) ≤ 2 * h * (n / B) + B := by
    have h1 : (E:ℝ) ≤ 2 * h * ((n / B : ℕ):ℝ) + B := by exact_mod_cast hE
    have h2 : ((n / B : ℕ):ℝ) ≤ n / B := Nat.cast_div_le
    refine h1.trans ?_; gcongr
  have hh0 : (0:ℝ) < h := by exact_mod_cast hh
  rw [hD, ← ENNReal.ofReal_natCast V, ← ENNReal.ofReal_natCast E, ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hp
  set X := (1 + (r:ℝ)) ^ (K1 + d) with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hr1
  have hK1 : (1 + (r:ℝ)) ^ K1 ≤ X := pow_le_pow_right₀ hr1 (by omega)
  have hK2 : (1 + (r:ℝ)) ^ d ≤ X := pow_le_pow_right₀ hr1 (by omega)
  set Y : ℝ := h * (n / B) + B + n / √h with hY
  have y1 : (0:ℝ) ≤ h * (n / B) := by positivity
  have y2 : (0:ℝ) ≤ n / √h := by positivity
  have y3 : (0:ℝ) ≤ B := by positivity
  have hY0 : 0 ≤ Y := by positivity
  calc (V:ℝ) * (E + n * (C1 * (1 + r) ^ K1 / √h + V * (C2 / √h)))
      ≤ (2 ^ d * (1 + r) ^ d) * ((2 * Y) * X + ((C1 * X) * Y + ((2^d * X) * C2) * Y)) := by
        have z1 : (E:ℝ) ≤ (2 * Y) * X := by
          have : (E:ℝ) ≤ 2 * Y := by rw [hY]; linarith
          nlinarith
        have z2 : (n:ℝ) * (C1 * (1 + r) ^ K1 / √h + V * (C2 / √h)) ≤ (C1 * X) * Y + ((2^d * X) * C2) * Y := by
          have : (n:ℝ) * (C1 * (1 + r) ^ K1 / √h + V * (C2 / √h)) = (C1 * (1 + r)^K1) * (n / √h) + (V * C2) * (n / √h) := by ring
          rw [this]
          have y4 : (n:ℝ) / √h ≤ Y := by rw [hY]; linarith
          have hV2 : (V:ℝ) ≤ 2 ^ d * X := hVW.trans (by gcongr)
          gcongr
        gcongr
    _ = _ := by rw [hX]; ring


lemma cheb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Set Ω)
    (mA : ∀ j, MeasurableSet (A j)) (J : ℕ) (q : ℝ) (hq : ∀ j, μ.real (A j) = q)
    (hi : ∀ i j, i < j → μ.real (A i ∩ A j) = q * q) (hJ : 0 < J * q) :
    μ {ω | (∑ j ∈ Finset.range J, (A j).indicator (1 : Ω → ℝ) ω) ≤ J * q / 2} ≤ ENNReal.ofReal (4 / (J * q)) := by
  set m : ℝ := J * q with hm
  have hq0 : 0 ≤ q := by rw [← hq 0]; exact measureReal_nonneg
  have hint : ∀ S : Set Ω, MeasurableSet S → Integrable (S.indicator (1 : Ω → ℝ)) μ := fun S hS =>
    (integrable_const (1:ℝ)).indicator hS
  let X : Ω → ℝ := fun ω => ∑ j ∈ Finset.range J, (A j).indicator (1 : Ω → ℝ) ω
  have hX : ∀ ω, (X ω - m)^2 = (∑ i ∈ Finset.range J, ∑ j ∈ Finset.range J, (A i ∩ A j).indicator (1 : Ω → ℝ) ω) - 2 * m * X ω + m^2 := by
    intro ω
    have : X ω * X ω = ∑ i ∈ Finset.range J, ∑ j ∈ Finset.range J, (A i ∩ A j).indicator (1 : Ω → ℝ) ω := by
      simp only [X]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : ω ∈ A i <;> by_cases h2 : ω ∈ A j <;> simp [Set.indicator, h1, h2]
    rw [← this]; ring
  have i1 : Integrable X μ := integrable_finset_sum _ fun j _ => hint _ (mA j)
  have i2 : Integrable (fun ω => ∑ i ∈ Finset.range J, ∑ j ∈ Finset.range J, (A i ∩ A j).indicator (1 : Ω → ℝ) ω) μ :=
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hint _ ((mA i).inter (mA j))
  have e1 : ∫ ω, X ω ∂μ = m := by
    simp only [X]
    rw [integral_finset_sum _ fun j _ => hint _ (mA j)]
    simp_rw [integral_indicator_one (mA _), hq]
    simp [hm]
  have e2 : ∫ ω, (∑ i ∈ Finset.range J, ∑ j ∈ Finset.range J, (A i ∩ A j).indicator (1 : Ω → ℝ) ω) ∂μ ≤ m^2 + m := by
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hint _ ((mA i).inter (mA j))]
    have : ∀ i ∈ Finset.range J, ∫ ω, (∑ j ∈ Finset.range J, (A i ∩ A j).indicator (1 : Ω → ℝ) ω) ∂μ ≤ J * (q * q) + q := by
      intro i hi'
      rw [integral_finset_sum _ fun j _ => hint _ ((mA i).inter (mA j))]
      simp_rw [integral_indicator_one ((mA _).inter (mA _))]
      have h3 : ∀ j ∈ Finset.range J, μ.real (A i ∩ A j) ≤ q * q + if i = j then q else 0 := by
        intro j _
        rcases lt_trichotomy i j with h | h | h
        · rw [hi i j h, if_neg h.ne]; simp
        · subst h; rw [Set.inter_self, hq, if_pos rfl]; nlinarith
        · rw [Set.inter_comm, hi j i h, if_neg h.ne']; simp
      refine (Finset.sum_le_sum h3).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hi']; simp
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp [hm]; ring
  have e3 : ∫ ω, (X ω - m)^2 ∂μ ≤ m := by
    have : ∫ ω, (X ω - m)^2 ∂μ = (∫ ω, (∑ i ∈ Finset.range J, ∑ j ∈ Finset.range J, (A i ∩ A j).indicator (1 : Ω → ℝ) ω) ∂μ) - 2 * m * (∫ ω, X ω ∂μ) + m^2 := by
      simp_rw [hX]
      rw [integral_add (f := fun ω => (∑ i ∈ Finset.range J, ∑ j ∈ Finset.range J, (A i ∩ A j).indicator (1 : Ω → ℝ) ω) - 2 * m * X ω)
        (g := fun _ => m^2) (by exact i2.sub (i1.const_mul _)) (integrable_const _), integral_sub i2 (i1.const_mul _), integral_const_mul]
      simp
    rw [this, e1]; nlinarith
  have i3 : Integrable (fun ω => (X ω - m)^2) μ := by
    have : (fun ω => (X ω - m)^2) = fun ω => (∑ i ∈ Finset.range J, ∑ j ∈ Finset.range J, (A i ∩ A j).indicator (1 : Ω → ℝ) ω) - 2 * m * X ω + m^2 := funext hX
    rw [this]; exact (i2.sub (i1.const_mul _)).add (integrable_const _)
  have h4 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Filter.Eventually.of_forall fun ω => sq_nonneg (X ω - m)) i3 (m^2/4)
  have h5 : μ.real {ω | m^2/4 ≤ (X ω - m)^2} ≤ 4 / m := by
    rw [le_div_iff₀ hJ]
    have := h4.trans e3
    have h6 : 0 ≤ μ.real {ω | m^2/4 ≤ (X ω - m)^2} := measureReal_nonneg
    by_contra hcon
    push Not at hcon
    nlinarith
  refine (measure_mono (t := {ω | m^2/4 ≤ (X ω - m)^2}) fun ω hω => ?_).trans ?_
  · have : X ω ≤ m / 2 := hω
    simp only [Set.mem_ofPred_eq]; nlinarith
  · rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal h5

lemma markov_nat {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ENNReal)
    (hF : Measurable F) (m c : ℝ) (hc : 0 < c) (h : ∫⁻ ω, F ω ∂μ ≤ ENNReal.ofReal m) :
    μ {ω | ENNReal.ofReal c ≤ F ω} ≤ ENNReal.ofReal (m / c) := by
  have h1 := meas_ge_le_lintegral_div (μ := μ) hF.aemeasurable (ε := ENNReal.ofReal c) (by simpa using hc) ENNReal.ofReal_ne_top
  refine h1.trans ?_
  rw [ENNReal.ofReal_div_of_pos hc]
  gcongr

lemma mem_cube_iff {d : ℕ} (x z : Site d) (r : ℕ) : x ∈ cube z r ↔ x - z ∈ cube 0 r := by
  simp [mem_cube']

lemma trial (d : ℕ) (hd : 3 ≤ d) (r n H : ℕ) (hH : 1 ≤ H) (w : Site d) (hw : w ∈ cube (0 : Site d) r) (p D : ℝ) (hp : 0 < p)
    (hpw : walkLaw d hd (Cov (cube 0 r) w) = ENNReal.ofReal p) (hD0 : 0 ≤ D)
    (hD : walkLaw d hd (Cov (cube 0 r) w ∩ {ω | ∃ j ≥ H, w + position ω j ∈ cube (0 : Site d) r}) ≤ ENNReal.ofReal (D * p))
    (hD4 : D ≤ 1/4) (J : ℕ) (hJ : (J + 1) * H ≤ n) (hJ1 : 1 ≤ J) :
    walkLaw d hd {ω | ((centresAt ω n r).card : ℝ) < J * p / 8} ≤ ENNReal.ofReal (16 / (J * p) + 8 * D) := by
  classical
  set K := cube (0 : Site d) r with hK
  let S : Set (Steps d) := {ω | ∀ y ∈ K, ∃ i < H, w + position ω i = y}
  let L : Set (Steps d) := Cov K w ∩ {ω | ∃ j ≥ H, w + position ω j ∈ K}
  let A : ℕ → Set (Steps d) := fun j => shft ((j + 1) * H) ⁻¹' S
  let Du : ℕ → Set (Steps d) := fun j => shft ((j + 1) * H) ⁻¹' L
  have depS : Dep H S := by
    intro ω ω' h hω y hy
    obtain ⟨i, hi, e⟩ := hω y hy
    exact ⟨i, hi, by rwa [← position_dep ω ω' H i hi.le h]⟩
  have mS : MeasurableSet S := meas_dep (β := Prop) hd H (fun ω => ω ∈ S)
    (fun ω ω' hω => propext ⟨depS ω ω' hω, depS ω' ω fun k hk => (hω k hk).symm⟩)
    (MeasurableSet.of_discrete (s := {p | p}))
  have mL : MeasurableSet L := (meas_Cov hd _ _).inter (meas_late hd H w _)
  have mA : ∀ j, MeasurableSet (A j) := fun j => meas_shft _ mS
  have mDu : ∀ j, MeasurableSet (Du j) := fun j => meas_shft _ mL
  set q := (walkLaw d hd).real S with hq
  have hAq : ∀ j, (walkLaw d hd).real (A j) = q := fun j => by
    simp only [A, Measure.real]; rw [walk_shft d hd _ _ mS]; rfl
  have hAi : ∀ i j, i < j → (walkLaw d hd).real (A i ∩ A j) = q * q := by
    intro i j hij
    have hdep : Dep ((j+1) * H) (A i) := by
      intro ω ω' h hω
      refine depS _ _ (fun k hk => h _ ?_) hω
      have : (i + 1 + 1) * H ≤ (j+1) * H := Nat.mul_le_mul_right _ (by omega)
      have e : (i + 1 + 1) * H = (i+1) * H + H := by ring
      omega
    have : (walkLaw d hd) (A i ∩ A j) = (walkLaw d hd) (A i) * (walkLaw d hd) S := walk_markov d hd _ _ _ hdep (mA i) mS
    rw [Measure.real, this, ENNReal.toReal_mul]
    change (walkLaw d hd).real (A i) * _ = _
    rw [hAq]; rfl
  have hqp : 3 / 4 * p ≤ q := by
    have h1 : Cov K w ⊆ S ∪ L := by
      intro ω hω
      by_cases h : ω ∈ S
      · left; exact h
      · right
        simp only [S, Set.mem_ofPred_eq] at h
        push Not at h
        obtain ⟨y, hy, h⟩ := h
        obtain ⟨i, hi⟩ := hω y hy
        refine ⟨hω, i, ?_, hi ▸ hy⟩
        by_contra hlt; exact h i (not_le.1 hlt) hi
    have h2 := (measure_mono (μ := walkLaw d hd) h1).trans (measure_union_le _ _)
    rw [hpw] at h2
    have h3 : ENNReal.ofReal p ≤ ENNReal.ofReal (q + D * p) := by
      rw [ENNReal.ofReal_add measureReal_nonneg (by positivity)]
      refine h2.trans (add_le_add (le_of_eq ?_) hD)
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have h4 := (ENNReal.ofReal_le_ofReal_iff (by have : 0 ≤ q := measureReal_nonneg
                                                 positivity)).1 h3
    nlinarith
  have hJ0 : (0:ℝ) < J := by exact_mod_cast hJ1
  have hq0 : 0 < q := by nlinarith
  have hc := cheb (walkLaw d hd) A mA J q hAq hAi (by positivity)
  have hdet : ∀ ω, (∑ j ∈ Finset.range J, (A j).indicator (1 : Steps d → ℝ) ω) ≤ (centresAt ω n r).card + ∑ j ∈ Finset.range J, (Du j).indicator (1 : Steps d → ℝ) ω := by
    intro ω
    have c1 : ∀ E : ℕ → Set (Steps d), ∑ j ∈ Finset.range J, (E j).indicator (1 : Steps d → ℝ) ω = (((Finset.range J).filter fun j => ω ∈ E j).card : ℝ) := by
      intro E; rw [Finset.card_filter]; push_cast; exact Finset.sum_congr rfl fun j _ => by simp [Set.indicator]
    rw [c1, c1]
    norm_cast
    set SA := (Finset.range J).filter fun j => ω ∈ A j
    set SD := (Finset.range J).filter fun j => ω ∈ Du j
    have h1 : SA.card ≤ (SA \ SD).card + SD.card := by
      have := Finset.card_le_card (show SA ⊆ (SA \ SD) ∪ SD by intro x hx; by_cases h : x ∈ SD <;> simp [h, hx])
      exact this.trans (Finset.card_union_le _ _)
    refine h1.trans (Nat.add_le_add_right ?_ _)
    refine Finset.card_le_card_of_injOn (fun j => position ω ((j+1)*H) - w) ?_ ?_
    · intro j hj
      have hj := Finset.mem_coe.1 hj
      have hj1 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hj).1)
      have hjJ := Finset.mem_range.1 hj1.1
      have hS : ∀ y ∈ K, ∃ i < H, w + position (shft ((j+1)*H) ω) i = y := hj1.2
      have hb : (j+1+1) * H ≤ (J+1) * H := Nat.mul_le_mul_right _ (by omega)
      have e : (j + 1 + 1) * H = (j+1) * H + H := by ring
      have hvis : cube (position ω ((j+1)*H) - w) r ⊆ visited ω n := by
        intro y hy
        rw [mem_cube_iff] at hy
        obtain ⟨i, hi, h⟩ := hS _ hy
        unfold visited
        refine Finset.mem_image.2 ⟨(j+1)*H + i, Finset.mem_Icc.2 ⟨?_, by omega⟩, ?_⟩
        · have : 1 * 1 ≤ (j+1) * H := Nat.mul_le_mul (by omega) hH
          omega
        · rw [position_add']
          have : y = position ω ((j+1)*H) - w + (y - (position ω ((j+1)*H) - w)) := by abel
          rw [this, ← h]; abel
      unfold centresAt
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hvis (by rw [mem_cube']; simp), hvis⟩)
    · have key : ∀ j ∈ SA \ SD, ∀ j' ∈ SA \ SD, j < j' → position ω ((j+1)*H) - w ≠ position ω ((j'+1)*H) - w := by
        intro j hj j' hj' hlt heq
        have hj1 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hj).1)
        refine (Finset.mem_sdiff.1 hj).2 (Finset.mem_filter.2 ⟨hj1.1, ?_, (j' - j) * H, ?_, ?_⟩)
        · intro y hy
          obtain ⟨i, _, h⟩ := hj1.2 y hy
          exact ⟨i, h⟩
        · exact Nat.le_mul_of_pos_left _ (by omega)
        · have h1 := position_add' ω ((j+1)*H) ((j'-j)*H)
          rw [← add_mul, show j + 1 + (j' - j) = j' + 1 by omega] at h1
          have h2 : position (shft ((j+1)*H) ω) ((j'-j)*H) = 0 := by
            have h3 : position ω ((j+1)*H) = position ω ((j'+1)*H) := by simpa using heq
            rw [← h3] at h1
            simpa using h1.symm
          rw [h2, add_zero]; exact hw
      intro j hj j' hj' heq
      rcases lt_trichotomy j j' with h | h | h
      · exact absurd heq (key j hj j' hj' h)
      · exact h
      · exact absurd heq.symm (key j' hj' j hj h)
  have mF : Measurable (fun ω => ∑ j ∈ Finset.range J, (Du j).indicator (1 : Steps d → ENNReal) ω) :=
    Finset.measurable_fun_sum _ fun j _ => measurable_one.indicator (mDu j)
  have hDm : ∫⁻ ω, (∑ j ∈ Finset.range J, (Du j).indicator (1 : Steps d → ENNReal) ω) ∂(walkLaw d hd) ≤ ENNReal.ofReal (J * (D * p)) := by
    rw [lintegral_finsetSum _ fun j _ => measurable_one.indicator (mDu j)]
    simp_rw [lintegral_indicator_one (mDu _)]
    have : ∀ j ∈ Finset.range J, walkLaw d hd (Du j) ≤ ENNReal.ofReal (D * p) := fun j _ => by
      simp only [Du]; rw [walk_shft d hd _ _ mL]; exact hD
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (p := (J:ℝ)) (Nat.cast_nonneg J), ENNReal.ofReal_natCast]
  have hDm2 := markov_nat (walkLaw d hd) _ mF _ (J * p / 8) (by positivity) hDm
  have hsub : {ω | ((centresAt ω n r).card : ℝ) < J * p / 8} ⊆
      {ω | (∑ j ∈ Finset.range J, (A j).indicator (1 : Steps d → ℝ) ω) ≤ J * q / 2} ∪
      {ω | ENNReal.ofReal (J * p / 8) ≤ ∑ j ∈ Finset.range J, (Du j).indicator (1 : Steps d → ENNReal) ω} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have h3 : (∑ j ∈ Finset.range J, (Du j).indicator (1 : Steps d → ENNReal) ω) = ENNReal.ofReal (∑ j ∈ Finset.range J, (Du j).indicator (1 : Steps d → ℝ) ω) := by
      have h0 : ∀ j ∈ Finset.range J, 0 ≤ (Du j).indicator (1 : Steps d → ℝ) ω := fun j _ =>
        Set.indicator_nonneg (fun _ _ => by simp) _
      rw [ENNReal.ofReal_sum_of_nonneg h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : ω ∈ Du j <;> simp [h]
    rw [h3] at h2
    have h4 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h2
    have := hdet ω
    nlinarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hc hDm2).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine add_le_add ?_ (le_of_eq (by field_simp))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith


lemma first_visit {d : ℕ} (ω : Steps d) (n r : ℕ) (z : Site d) (hz : z ∈ centresAt ω n r) :
    ∃ t ∈ Finset.Icc 1 n, position ω t - z ∈ cube (0 : Site d) r ∧ shft t ω ∈ Cov (cube 0 r) (position ω t - z) ∧
      ∀ t' ∈ Finset.Icc 1 n, position ω t' - z ∈ cube (0 : Site d) r → t ≤ t' := by
  classical
  unfold centresAt at hz
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
  have hex : ∃ t, t ∈ Finset.Icc 1 n ∧ position ω t - z ∈ cube (0 : Site d) r := by
    unfold visited at h1
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h1
    exact ⟨k, hk, by rw [mem_cube']; simp⟩
  obtain ⟨h3, h4⟩ := Nat.find_spec hex
  have h5 := fun m => Nat.find_min (m := m) hex
  set t := Nat.find hex
  have h6 : ∀ t' ∈ Finset.Icc 1 n, position ω t' - z ∈ cube (0 : Site d) r → t ≤ t' := fun t' h h' => by
    by_contra hlt; exact h5 t' (not_le.1 hlt) ⟨h, h'⟩
  refine ⟨t, h3, h4, fun y hy => ?_, h6⟩
  have h7 : z + y ∈ visited ω n := h2 (by rw [mem_cube_iff]; simpa using hy)
  unfold visited at h7
  obtain ⟨k, hk, hk2⟩ := Finset.mem_image.1 h7
  have h8 := h6 k hk (by rw [hk2]; simpa using hy)
  refine ⟨k - t, ?_⟩
  have := position_add' ω t (k - t)
  rw [Nat.add_sub_cancel' h8, hk2] at this
  have e : position ω t - z + position (shft t ω) (k - t) = (position ω t + position (shft t ω) (k-t)) - z := by abel
  rw [e, ← this]; abel

lemma centres_mono {d : ℕ} (ω : Steps d) (n r r' : ℕ) (h : r ≤ r') : centresAt ω n r' ⊆ centresAt ω n r := by
  intro z hz
  unfold centresAt at hz ⊢
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
  refine Finset.mem_filter.2 ⟨h1, fun y hy => h2 ?_⟩
  rw [mem_cube'] at hy ⊢
  exact fun i => (hy i).trans (by exact_mod_cast h)

lemma big_radius (d : ℕ) (hd : 3 ≤ d) (n r : ℕ) (p : ENNReal) (hp : ∀ w ∈ cube (0 : Site d) r, walkLaw d hd (Cov (cube 0 r) w) ≤ p) :
    walkLaw d hd {ω | (centresAt ω n r).Nonempty} ≤ n * ((cube (0 : Site d) r).card * p) := by
  have hsub : {ω : Steps d | (centresAt ω n r).Nonempty} ⊆ ⋃ t ∈ Finset.Icc 1 n, ⋃ w ∈ cube (0 : Site d) r, shft t ⁻¹' (Cov (cube 0 r) w) := by
    rintro ω ⟨z, hz⟩
    obtain ⟨t, h1, h2, h3, -⟩ := first_visit ω n r z hz
    simp only [Set.mem_iUnion]
    exact ⟨t, h1, _, h2, h3⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have : ∀ t ∈ Finset.Icc 1 n, walkLaw d hd (⋃ w ∈ cube (0 : Site d) r, shft t ⁻¹' (Cov (cube 0 r) w)) ≤ (cube (0 : Site d) r).card * p := by
    intro t _
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun w hw => ?_
    rw [walk_shft d hd _ _ (meas_Cov hd _ _)]; exact hp w hw
  refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
  simp

lemma meas_badcard {d : ℕ} (hd : 3 ≤ d) (n B h r : ℕ) (hh : 1 ≤ h) : Measurable (fun ω : Steps d => ((BadSet ω n B h r).card : ENNReal)) := by
  classical
  have e1 : (fun ω : Steps d => ((BadSet ω n B h r).card : ENNReal)) = fun ω => ∑ q ∈ (Finset.Icc 1 n) ×ˢ cube (0 : Site d) r, (BadEv d n B h r q.1 q.2).indicator 1 ω := by
    funext ω
    unfold BadSet
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [Set.indicator]
  rw [e1]
  exact Finset.measurable_fun_sum _ fun q _ => measurable_one.indicator (meas_BadEv hd n B h r q.1 hh q.2)

lemma level (d : ℕ) (hd : 3 ≤ d) : ∃ (C : ℝ) (K : ℕ), 1 ≤ C ∧ 1 ≤ K ∧ ∀ (a n r : ℕ), 2 ≤ a → a ^ 100 ≤ n → C * (1 + r) ^ K ≤ a →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    walkLaw d hd {ω | (centresAt ω n r).Nonempty ∧ δ * (centresAt ω n r).card < (BadSet ω n (a^40) (a^24) r).card} ≤
      ENNReal.ofReal (200 / (δ * a ^ 2)) := by
  obtain ⟨C1, K1, hC1, hbad⟩ := bad_mean d hd
  obtain ⟨C2, K2, hC2, hdur⟩ := dur d hd
  refine ⟨C1 + C2 + 1, K1 + K2 + 1, by linarith, by omega, fun a n r ha han hCa δ hδ hδ1 => ?_⟩
  have hr1 : (1:ℝ) ≤ 1 + r := by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have hK1 : C1 * (1 + (r:ℝ)) ^ K1 ≤ a := le_trans (mul_le_mul (by linarith) (pow_le_pow_right₀ hr1 (by omega)) (by positivity) (by positivity)) hCa
  have hK2 : C2 * (1 + (r:ℝ)) ^ K2 ≤ a := le_trans (mul_le_mul (by linarith) (pow_le_pow_right₀ hr1 (by omega)) (by positivity) (by positivity)) hCa
  have ha2 : (2:ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0:ℝ) < a := by linarith
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hanR : (a:ℝ)^100 ≤ n := by exact_mod_cast han
  have hn0 : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hanR
  have hne : (cube (0 : Site d) r).Nonempty := ⟨0, by rw [mem_cube']; simp⟩
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image (cube (0 : Site d) r) (fun w => walkLaw d hd (Cov (cube 0 r) w)) hne
  set p := (walkLaw d hd).real (Cov (cube 0 r) w) with hp
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hpw : walkLaw d hd (Cov (cube 0 r) w) = ENNReal.ofReal p := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hsq : √((a^24 : ℕ):ℝ) = a^12 := by
    rw [show ((a^24 : ℕ):ℝ) = ((a:ℝ)^12)^2 by push_cast; ring, Real.sqrt_sq (by positivity)]
  have hB := hbad r n (a^40) (a^24) (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) p hp0 (fun w' hw' => (hmax w' hw').trans hpw.le)
  have hm : C1 * (1 + (r:ℝ)) ^ K1 * (((a^24 : ℕ):ℝ) * (n / ((a^40 : ℕ):ℝ)) + ((a^40 : ℕ):ℝ) + n / √((a^24 : ℕ):ℝ)) * p ≤ 3 * (n * p) / a^11 := by
    have h1 : ((a^24 : ℕ):ℝ) * (n / ((a^40 : ℕ):ℝ)) ≤ n / a^12 := by
      push_cast
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (a:ℝ)^36 ≤ (a:ℝ)^40 := pow_le_pow_right₀ ha1 (by norm_num)
      calc (a:ℝ)^24 * (n:ℝ) * (a:ℝ)^12 = (n:ℝ) * (a:ℝ)^36 := by ring
        _ ≤ (n:ℝ) * (a:ℝ)^40 := by gcongr
    have h2 : ((a^40 : ℕ):ℝ) ≤ n / a^12 := by
      push_cast
      rw [le_div_iff₀ (by positivity)]
      calc (a:ℝ)^40 * (a:ℝ)^12 = (a:ℝ)^52 := by ring
        _ ≤ (a:ℝ)^100 := pow_le_pow_right₀ ha1 (by norm_num)
        _ ≤ (n:ℝ) := hanR
    rw [hsq]
    calc _ ≤ (a:ℝ) * (n / (a:ℝ)^12 + (n:ℝ) / (a:ℝ)^12 + (n:ℝ) / (a:ℝ)^12) * p := by gcongr
      _ = _ := by field_simp; ring
  have hB2 := hB.trans (ENNReal.ofReal_le_ofReal hm)
  have mB := meas_badcard hd n (a^40) (a^24) r (Nat.one_le_pow _ _ (by omega))
  by_cases hcase : n * p ≤ (a:ℝ)^9
  · refine (measure_mono (t := {ω | ENNReal.ofReal 1 ≤ ((BadSet ω n (a^40) (a^24) r).card : ENNReal)}) fun ω hω => ?_).trans
      ((markov_nat _ _ mB _ 1 one_pos hB2).trans (ENNReal.ofReal_le_ofReal ?_))
    · obtain ⟨h1, h2⟩ := hω
      have h3 : (0:ℝ) < (centresAt ω n r).card := by exact_mod_cast h1.card_pos
      have h4 : (0:ℝ) < (BadSet ω n (a^40) (a^24) r).card := lt_trans (by positivity) h2
      have h5 : 1 ≤ (BadSet ω n (a^40) (a^24) r).card := by exact_mod_cast h4
      simp only [Set.mem_ofPred_eq, ENNReal.ofReal_one]
      exact_mod_cast h5
    · rw [div_one, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 3 * (n * p) * (δ * (a:ℝ)^2) ≤ 3 * (a:ℝ)^9 * (1 * (a:ℝ)^2) := by gcongr
        _ ≤ 200 * (a:ℝ)^11 := by nlinarith [show (0:ℝ) < (a:ℝ)^11 by positivity, show (a:ℝ)^9 * (a:ℝ)^2 = (a:ℝ)^11 by ring]
  · push Not at hcase
    have hpp : 0 < p := by
      rcases hp0.lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hcase; exact absurd hcase (not_lt.2 (by positivity))
    set H := a^6 with hHdef
    have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
    have hHR : (H:ℝ) = (a:ℝ)^6 := by rw [hHdef]; push_cast; ring
    have hsqH : √(H:ℝ) = (a:ℝ)^3 := by
      rw [hHR, show ((a:ℝ)^6) = ((a:ℝ)^3)^2 by ring, Real.sqrt_sq (by positivity)]
    set J := n / H - 1 with hJdef
    have hnH : 4 * H ≤ n := by
      have h1 : 4 ≤ a^2 := by nlinarith
      calc 4 * H ≤ a^2 * a^6 := Nat.mul_le_mul_right _ h1
        _ = a^8 := by ring
        _ ≤ a^100 := Nat.pow_le_pow_right (by omega) (by norm_num)
        _ ≤ n := han
    have h4 : 4 ≤ n / H := (Nat.le_div_iff_mul_le (by omega)).2 hnH
    have hJ1 : 1 ≤ J := by omega
    have hJn : (J + 1) * H ≤ n := by
      rw [hJdef, Nat.sub_add_cancel (by omega)]; exact Nat.div_mul_le_self n H
    have hJ2 : (n:ℝ) ≤ 2 * (a:ℝ)^6 * J := by
      have h5 : n < H * (n / H + 1) := Nat.lt_mul_div_succ n (by omega)
      have h6 : n / H + 1 ≤ 2 * J := by omega
      have h7 : n ≤ H * (2 * J) := h5.le.trans (Nat.mul_le_mul_left _ h6)
      have h8 : (n:ℝ) ≤ H * (2 * J) := by exact_mod_cast h7
      rw [hHR] at h8; linarith
    have hD := hdur r H hH1 w hw
    have hT := trial d hd r n H hH1 w hw p (1 / (a:ℝ)^2) hpp hpw (by positivity) (hD.trans (by
      rw [hpw, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_right ?_ hp0
      rw [hsqH, div_le_div_iff₀ (by positivity) (by positivity)]
      calc C2 * (1 + (r:ℝ))^K2 * (a:ℝ)^2 ≤ a * (a:ℝ)^2 := by gcongr
        _ = _ := by ring)) (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith) J hJn hJ1
    have hJ0 : (0:ℝ) < J := by exact_mod_cast hJ1
    have hBig := markov_nat _ _ mB _ (δ * (J * p / 8)) (by positivity) hB2
    refine (measure_mono (t := {ω | ((centresAt ω n r).card : ℝ) < J * p / 8} ∪ {ω | ENNReal.ofReal (δ * (J * p / 8)) ≤ ((BadSet ω n (a^40) (a^24) r).card : ENNReal)}) fun ω hω => ?_).trans
      ((measure_union_le _ _).trans ((add_le_add hT hBig).trans ?_))
    · obtain ⟨h1, h2⟩ := hω
      by_cases h : ((centresAt ω n r).card : ℝ) < J * p / 8
      · left; exact h
      · right
        push Not at h
        simp only [Set.mem_ofPred_eq]
        rw [← ENNReal.ofReal_natCast]
        apply ENNReal.ofReal_le_ofReal
        exact (mul_le_mul_of_nonneg_left h hδ.le).trans h2.le
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hJp : (a:ℝ)^3 ≤ 2 * (J * p) := by
        have : (a:ℝ)^9 ≤ 2 * (a:ℝ)^6 * J * p := hcase.le.trans (by gcongr)
        have h9 : (a:ℝ)^6 * (a:ℝ)^3 ≤ (a:ℝ)^6 * (2 * (J * p)) := by
          calc (a:ℝ)^6 * (a:ℝ)^3 = (a:ℝ)^9 := by ring
            _ ≤ _ := this
            _ = _ := by ring
        exact le_of_mul_le_mul_left h9 (by positivity)
      have t1 : 16 / (J * p) ≤ 32 / (δ * (a:ℝ)^2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (a:ℝ)^2 ≤ (a:ℝ)^3 := pow_le_pow_right₀ ha1 (by norm_num)
        have : δ * (a:ℝ)^2 ≤ 1 * (a:ℝ)^2 := by gcongr
        linarith
      have t2 : 8 * (1 / (a:ℝ)^2) ≤ 8 / (δ * (a:ℝ)^2) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : δ * (a:ℝ)^2 ≤ 1 * (a:ℝ)^2 := by gcongr
        linarith
      have t3 : 3 * (n * p) / (a:ℝ)^11 / (δ * (J * p / 8)) ≤ 48 / (δ * (a:ℝ)^2) := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h7 : (a:ℝ)^8 ≤ (a:ℝ)^11 := pow_le_pow_right₀ ha1 (by norm_num)
        calc 3 * (n * p) * (δ * (a:ℝ)^2) ≤ 3 * (2 * (a:ℝ)^6 * J * p) * (δ * (a:ℝ)^2) := by gcongr
          _ = (a:ℝ)^8 * (6 * J * p * δ) := by ring
          _ ≤ (a:ℝ)^11 * (6 * J * p * δ) := by gcongr
          _ = _ := by ring
      have t4 : 32 / (δ * (a:ℝ)^2) + 8 / (δ * (a:ℝ)^2) + 48 / (δ * (a:ℝ)^2) ≤ 200 / (δ * (a:ℝ)^2) := by
        rw [← add_div, ← add_div]; gcongr; norm_num
      linarith

noncomputable def aN (n : ℕ) : ℕ := Nat.findGreatest (fun a => a ^ 100 ≤ n) n

lemma aN_le (n : ℕ) : (aN n) ^ 100 ≤ n := by
  unfold aN
  exact Nat.findGreatest_spec (P := fun a => a ^ 100 ≤ n) (Nat.zero_le n) (by simp)

lemma lt_aN (n : ℕ) : n < (aN n + 1) ^ 100 := by
  by_contra hcon
  push Not at hcon
  have h1 : aN n + 1 ≤ n := (Nat.le_self_pow (by norm_num) _).trans hcon
  have := Nat.le_findGreatest (P := fun a => a ^ 100 ≤ n) h1 hcon
  unfold aN at this
  omega

lemma aN_tendsto : Tendsto aN atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b ^ 100)] with n hn
  by_contra hlt
  push Not at hlt
  have := lt_aN n
  have h2 : (aN n + 1) ^ 100 ≤ b ^ 100 := Nat.pow_le_pow_left hlt 100
  omega

lemma bad_small (d : ℕ) (hd : 3 ≤ d) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, walkLaw d hd {ω | δ * (maxCentres ω n).card < (BadSet ω n ((aN n)^40) ((aN n)^24) (maxRadius ω n)).card} ≤ ENNReal.ofReal ε := by
  classical
  obtain ⟨C, K, hC1, hK1, hlev⟩ := level d hd
  obtain ⟨C2, hC2, hsm⟩ := cover_small d hd (100 * K + d + K) (by omega)
  set M : ℝ := (2 * C) ^ 100 * 2 ^ d * C2 * C + 200 / δ with hM
  have hM0 : 0 < M := by positivity
  have hlim : ∀ᶠ n : ℕ in atTop, M / ε ≤ aN n :=
    (tendsto_natCast_atTop_atTop.comp aN_tendsto).eventually_ge_atTop (M / ε)
  filter_upwards [hlim, aN_tendsto.eventually_ge_atTop 2, eventually_ge_atTop 1] with n h1 h2 hn1
  set a := aN n with ha
  have ha0 : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have hex : ∃ r : ℕ, (a:ℝ) < C * (1 + r) ^ K := by
    refine ⟨a, ?_⟩
    have : (1 + (a:ℝ)) ≤ (1 + a) ^ K := le_self_pow₀ (by linarith) (by omega)
    nlinarith
  have h3 := Nat.find_spec hex
  have h4 := fun m => Nat.find_min (m := m) hex
  have h5 : Nat.find hex ≤ a := Nat.find_min' hex (by
    have : (1 + (a:ℝ)) ≤ (1 + a) ^ K := le_self_pow₀ (by linarith) (by omega)
    nlinarith)
  set r0 := Nat.find hex
  have hsub : {ω : Steps d | δ * (maxCentres ω n).card < (BadSet ω n (a^40) (a^24) (maxRadius ω n)).card} ⊆
      {ω | (centresAt ω n r0).Nonempty} ∪ ⋃ r ∈ Finset.range r0, {ω | (centresAt ω n r).Nonempty ∧ δ * (centresAt ω n r).card < (BadSet ω n (a^40) (a^24) r).card} := by
    intro ω hω
    by_cases h : maxRadius ω n < r0
    · right
      simp only [Set.mem_iUnion]
      exact ⟨maxRadius ω n, Finset.mem_range.2 h, maxCentres_ne ω n hn1, hω⟩
    · left
      exact (maxCentres_ne ω n hn1).mono (centres_mono ω n _ _ (not_lt.1 h))
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have hA := big_radius d hd n r0 _ (hsm r0)
  have hB : walkLaw d hd (⋃ r ∈ Finset.range r0, {ω | (centresAt ω n r).Nonempty ∧ δ * (centresAt ω n r).card < (BadSet ω n (a^40) (a^24) r).card}) ≤ ENNReal.ofReal (a * (200 / (δ * a^2))) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (200 / (δ * a^2))) fun r hr => hlev a n r h2 (aN_le n) (not_lt.1 (h4 r (Finset.mem_range.1 hr))) δ hδ hδ1).trans ?_
    rw [Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul ha0.le, ENNReal.ofReal_natCast]
    gcongr
  refine (add_le_add hA hB).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hr1 : (1:ℝ) ≤ 1 + r0 := by linarith [(Nat.cast_nonneg r0 : (0:ℝ) ≤ r0)]
  set x : ℝ := 1 + r0 with hx
  have hV : ((cube (0 : Site d) r0).card : ℝ) ≤ 2 ^ d * x ^ d := by
    have h1 : ((cube (0 : Site d) r0).card : ℝ) ≤ (2 * r0 + 1) ^ d := by exact_mod_cast card_cube_le 0 r0
    refine h1.trans ?_
    rw [← mul_pow]; gcongr; linarith
  have hnx : (n:ℝ) ≤ (2 * C * x ^ K) ^ 100 := by
    have h6 : (n:ℝ) ≤ (a + 1) ^ 100 := by exact_mod_cast (lt_aN n).le
    refine h6.trans ?_
    gcongr
    have : 1 ≤ C * x ^ K := le_trans ha1 h3.le
    linarith
  have hxK : 0 < x ^ K := by positivity
  have p1 : (n:ℝ) * ((cube (0 : Site d) r0).card * (C2 / x ^ (100 * K + d + K))) ≤ ((2 * C) ^ 100 * 2 ^ d * C2 * C) / a := by
    calc (n:ℝ) * ((cube (0 : Site d) r0).card * (C2 / x ^ (100 * K + d + K))) ≤ (2 * C * x ^ K) ^ 100 * ((2 ^ d * x ^ d) * (C2 / x ^ (100 * K + d + K))) := by gcongr
      _ = ((2 * C) ^ 100 * 2 ^ d * C2) / x ^ K := by
          rw [mul_pow, ← pow_mul, mul_comm K 100, pow_add, pow_add]; field_simp
      _ ≤ _ := by
          rw [div_le_div_iff₀ hxK ha0, mul_assoc _ C]
          gcongr
  have p2 : (a:ℝ) * (200 / (δ * a^2)) = 200 / δ / a := by field_simp
  rw [p2]
  refine (add_le_add p1 le_rfl).trans ?_
  rw [← add_div, ← hM, div_le_iff₀ ha0]
  rw [div_le_iff₀ hε] at h1; linarith


lemma shft_shft {d : ℕ} (a b : ℕ) (ω : Steps d) : shft b (shft a ω) = shft (a + b) ω := by
  funext k; simp [shft, add_assoc]

lemma avg_compare {α : Type*} [DecidableEq α] (Z G : Finset α) (P : Finset (ℕ × α)) (ι : α → ℕ) (φ : α → ℝ) (ψ : ℕ → ℝ)
    (C ε δ : ℝ) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hδ1 : δ < 1) (hG : G ⊆ Z) (hGP : ∀ z ∈ G, (ι z, z) ∈ P)
    (hφ : ∀ z, |φ z| ≤ C) (hψ : ∀ i, |ψ i| ≤ C) (hd : ∀ z ∈ G, |φ z - ψ (ι z)| ≤ ε) (b : ℕ)
    (h1 : (Z \ G).card ≤ b) (h2 : (P \ G.image fun z => (ι z, z)).card ≤ b) (hZ : Z.Nonempty) (hb : (b:ℝ) ≤ δ * Z.card) :
    |(∑ z ∈ Z, φ z) / (Z.card : ℝ) - (∑ q ∈ P, ψ q.1) / (P.card : ℝ)| ≤ ε + 3 * C * δ := by
  set G' := G.image fun z => (ι z, z) with hG'
  have hinj : Set.InjOn (fun z => (ι z, z)) (G : Set α) := fun a _ b _ h => (Prod.ext_iff.1 h).2
  have hcG : G'.card = G.card := Finset.card_image_of_injOn hinj
  have hG'P : G' ⊆ P := by
    intro q hq; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hq; exact hGP z hz
  have c1 := Finset.card_sdiff_add_card_eq_card hG
  have c2 := Finset.card_sdiff_add_card_eq_card hG'P
  have hN : (0:ℝ) < Z.card := by exact_mod_cast hZ.card_pos
  have hGpos : 0 < G.card := by
    by_contra h
    have h0 : G.card = 0 := by omega
    have : (Z.card : ℝ) ≤ b := by exact_mod_cast (by omega : Z.card ≤ b)
    nlinarith
  have hM : (0:ℝ) < P.card := by exact_mod_cast (by omega : 0 < P.card)
  have s1 : ∑ z ∈ Z, φ z = ∑ z ∈ Z \ G, φ z + ∑ z ∈ G, φ z := (Finset.sum_sdiff hG).symm
  have s2 : ∑ q ∈ P, ψ q.1 = ∑ q ∈ P \ G', ψ q.1 + ∑ z ∈ G, ψ (ι z) := by
    rw [← Finset.sum_sdiff hG'P, hG', Finset.sum_image hinj]
  have b1 : |∑ z ∈ Z \ G, φ z| ≤ C * b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun z _ => hφ z).trans ?_)
    rw [nsmul_eq_mul, mul_comm]; gcongr
  have b2 : |∑ q ∈ P \ G', ψ q.1| ≤ C * b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun z _ => hψ _).trans ?_)
    rw [nsmul_eq_mul, mul_comm]; gcongr
  have b3 : |∑ z ∈ G, φ z - ∑ z ∈ G, ψ (ι z)| ≤ ε * Z.card := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ε hd).trans ?_)
    rw [nsmul_eq_mul, mul_comm]; gcongr
  have b4 : |∑ q ∈ P, ψ q.1| ≤ C * P.card := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun z _ => hψ _).trans ?_)
    rw [nsmul_eq_mul, mul_comm]
  have b5 : |(P.card : ℝ) - Z.card| ≤ b := by
    have : |(P.card : ℤ) - Z.card| ≤ b := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  have e : (∑ z ∈ Z, φ z) / (Z.card : ℝ) - (∑ q ∈ P, ψ q.1) / (P.card : ℝ) =
      ((∑ z ∈ Z, φ z - ∑ q ∈ P, ψ q.1) + (∑ q ∈ P, ψ q.1) * ((P.card : ℝ) - Z.card) / P.card) / Z.card := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  have b6 : |∑ z ∈ Z, φ z - ∑ q ∈ P, ψ q.1| ≤ ε * Z.card + 2 * C * b := by
    rw [s1, s2]
    have : ∑ z ∈ Z \ G, φ z + ∑ z ∈ G, φ z - (∑ q ∈ P \ G', ψ q.1 + ∑ z ∈ G, ψ (ι z)) =
      ∑ z ∈ Z \ G, φ z - ∑ q ∈ P \ G', ψ q.1 + (∑ z ∈ G, φ z - ∑ z ∈ G, ψ (ι z)) := by ring
    rw [this]
    have := abs_add_le (∑ z ∈ Z \ G, φ z - ∑ q ∈ P \ G', ψ q.1) (∑ z ∈ G, φ z - ∑ z ∈ G, ψ (ι z))
    have := abs_sub (∑ z ∈ Z \ G, φ z) (∑ q ∈ P \ G', ψ q.1)
    linarith
  have b7 : |(∑ q ∈ P, ψ q.1) * ((P.card : ℝ) - Z.card) / P.card| ≤ C * b := by
    rw [abs_div, abs_mul, abs_of_pos hM, div_le_iff₀ hM]
    calc _ ≤ (C * P.card) * b := by gcongr
      _ = _ := by ring
  have := abs_add_le (∑ z ∈ Z, φ z - ∑ q ∈ P, ψ q.1) ((∑ q ∈ P, ψ q.1) * ((P.card : ℝ) - Z.card) / P.card)
  have : C * b ≤ C * (δ * Z.card) := by gcongr
  linarith

noncomputable def Rb {d : ℕ} (ω : Steps d) (n B : ℕ) : ℕ := (Finset.range (n / B)).sup fun i => maxRadius (shft (i * B) ω) B
noncomputable def cnt {d : ℕ} (ω : Steps d) (n B i : ℕ) : ℕ := (centresAt (shft (i * B) ω) B (Rb ω n B)).card
noncomputable def Fi {d : ℕ} (n B : ℕ) (f : ℝ × Space d → ℝ) (ω : Steps d) (i : ℕ) : ℝ :=
  f (((i * B : ℕ) : ℝ) / n, scaledCentre n (position ω (i * B)))
noncomputable def Aux {d : ℕ} (n B : ℕ) (f : ℝ × Space d → ℝ) (ω : Steps d) : ℝ :=
  (∑ i ∈ Finset.range (n / B), (cnt ω n B i : ℝ) * Fi n B f ω i) / (∑ i ∈ Finset.range (n / B), (cnt ω n B i : ℝ))

lemma vis_block {d : ℕ} (ω : Steps d) (n B i : ℕ) (hi : i < n / B) (y : Site d) (hy : y ∈ visited (shft (i * B) ω) B) :
    y + position ω (i * B) ∈ visited ω n := by
  unfold visited at hy ⊢
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
  have hs := Finset.mem_Icc.1 hs
  have h1 : (i + 1) * B ≤ n := (Nat.mul_le_mul_right _ hi).trans (Nat.div_mul_le_self n B)
  have h2 : (i + 1) * B = i * B + B := by ring
  exact Finset.mem_image.2 ⟨i * B + s, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by rw [position_add', add_comm]⟩

lemma loc_glob {d : ℕ} (ω : Steps d) (n B i r : ℕ) (hi : i < n / B) (z : Site d) (hz : z ∈ centresAt (shft (i * B) ω) B r) :
    z + position ω (i * B) ∈ centresAt ω n r := by
  unfold centresAt at hz ⊢
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
  refine Finset.mem_filter.2 ⟨vis_block ω n B i hi z h1, fun y hy => ?_⟩
  have := vis_block ω n B i hi (y - position ω (i * B)) (h2 (by
    rw [mem_cube_iff] at hy ⊢
    convert hy using 1; abel))
  simpa using this

lemma loc_bad {d : ℕ} (ω : Steps d) (n B h r t : ℕ) (z : Site d) (ht : t ∈ Finset.Icc 1 n)
    (hw : position ω t - z ∈ cube (0 : Site d) r) (hc : shft t ω ∈ Cov (cube 0 r) (position ω t - z)) (hh : 1 ≤ h)
    (hb : (t, position ω t - z) ∉ BadSet ω n B h r) :
    ∃ i < n / B, i * B < t ∧ t ≤ (i + 1) * B ∧ ∀ t' ∈ Finset.Icc 1 n, position ω t' - z ∈ cube (0 : Site d) r → i * B < t' ∧ t' ≤ (i + 1) * B := by
  classical
  have hb2 : ω ∉ BadEv d n B h r t (position ω t - z) := fun hcon => hb (by
    unfold BadSet
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ht, hw⟩, hcon⟩)
  have h1 : ¬ (EdgeT n B h t ∨ (∃ j ≥ h, position ω t - z + position (shft t ω) j ∈ cube (0 : Site d) r) ∨
    (∃ t', t' + h ≤ t ∧ position ω t' - position ω t + (position ω t - z) ∈ cube (0 : Site d) r)) := fun hcon => hb2 ⟨hc, hcon⟩
  push Not at h1
  obtain ⟨h2, h3, h4⟩ := h1
  have h2 : ∃ i < n / B, i * B + h ≤ t ∧ t + h ≤ (i + 1) * B := by
    by_contra hcon; exact h2 hcon
  obtain ⟨i, hi, h5, h6⟩ := h2
  refine ⟨i, hi, by omega, by omega, fun t' ht' hz' => ?_⟩
  have a1 : t < t' + h := by
    by_contra hcon
    refine h4 t' (not_lt.1 hcon) ?_
    convert hz' using 1; abel
  have a2 : t' < t + h := by
    by_contra hcon
    push Not at hcon
    refine h3 (t' - t) (by omega) ?_
    have := position_add' ω t (t' - t)
    rw [Nat.add_sub_cancel' (by omega)] at this
    convert hz' using 1; rw [this]; abel
  constructor <;> omega

lemma vec_norm {d : ℕ} (v : Site d) (b : ℕ) (h : ∀ i, |v i| ≤ b) : ‖asVector v‖ ≤ d * b := by
  unfold asVector
  rw [EuclideanSpace.norm_eq]
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin d)), ‖((v i : ℝ))‖ ^ 2 ≤ (b:ℝ)^2 := fun i _ => by
    have : |((v i : ℝ))| ≤ b := by exact_mod_cast h i
    rw [Real.norm_eq_abs]; gcongr
  have h2 := Finset.sum_le_card_nsmul _ _ _ h1
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  rw [Real.sqrt_le_left (by positivity)]
  refine h2.trans ?_
  have : (d:ℝ) ≤ d^2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
  rw [mul_pow]; gcongr

lemma vec_dist {d : ℕ} (n : ℕ) (u v : Site d) (b : ℕ) (h : ∀ i, |u i - v i| ≤ b) :
    dist (scaledCentre n u) (scaledCentre n v) ≤ d * b / √n := by
  unfold scaledCentre
  rw [dist_eq_norm, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_eq_div]
  have : asVector u - asVector v = asVector (u - v) := by
    unfold asVector; ext i; simp
  rw [this]
  gcongr
  exact vec_norm _ b h

lemma couple {d : ℕ} (hd : 3 ≤ d) (f : ℝ × Space d → ℝ) (C L : ℝ) (hC : ∀ x, |f x| ≤ C) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |f x - f y| ≤ L * dist x y) (ω : Steps d) (n B h : ℕ) (hn : 1 ≤ n) (hB : 1 ≤ B)
    (hh : 1 ≤ h) (δ : ℝ) (hδ1 : δ < 1)
    (hbad : ((BadSet ω n B h (maxRadius ω n)).card : ℝ) ≤ δ * (maxCentres ω n).card) :
    |tieAverage n f ω - Aux n B f ω| ≤ L * (d * B / √n) + 3 * C * δ := by
  classical
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set r := maxRadius ω n with hr
  set K := cube (0 : Site d) r with hK
  have hZe : maxCentres ω n = centresAt ω n r := rfl
  set Z := centresAt ω n r with hZ
  have hZne : Z.Nonempty := maxCentres_ne ω n hn
  let good : Site d → ℕ → Prop := fun z i => i < n / B ∧ ∀ t' ∈ Finset.Icc 1 n, position ω t' - z ∈ K → i * B < t' ∧ t' ≤ (i + 1) * B
  let G := Z.filter fun z => ∃ i, good z i
  let ι : Site d → ℕ := fun z => if h : ∃ i, good z i then h.choose else 0
  have hι : ∀ z ∈ G, good z (ι z) := fun z hz => by
    have h := (Finset.mem_filter.1 hz).2
    simp only [ι, dif_pos h]; exact h.choose_spec
  let P : Finset (ℕ × Site d) := (Finset.range (n / B) ×ˢ Z).filter fun q => q.2 - position ω (q.1 * B) ∈ centresAt (shft (q.1 * B) ω) B r
  have hloc : ∀ z ∈ G, z ∈ Z ∧ ∀ y ∈ cube z r, y - position ω (ι z * B) ∈ visited (shft (ι z * B) ω) B := by
    intro z hz
    have hzZ := (Finset.mem_filter.1 hz).1
    refine ⟨hzZ, fun y hy => ?_⟩
    have h1 := (Finset.mem_filter.1 hzZ).2 hy
    unfold visited at h1
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨h2, h3⟩ := (hι z hz).2 t ht ((mem_cube_iff _ _ _).1 hy)
    have e : (ι z + 1) * B = ι z * B + B := by ring
    unfold visited
    refine Finset.mem_image.2 ⟨t - ι z * B, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    have := position_add' ω (ι z * B) (t - ι z * B)
    rw [Nat.add_sub_cancel' h2.le] at this
    rw [this]; abel
  have hzz : ∀ z : Site d, z ∈ cube z r := fun z => by rw [mem_cube']; simp
  have hGP : ∀ z ∈ G, (ι z, z) ∈ P := by
    intro z hz
    obtain ⟨h1, h2⟩ := hloc z hz
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (hι z hz).1, h1⟩, ?_⟩
    unfold centresAt
    refine Finset.mem_filter.2 ⟨h2 z (hzz z), fun y hy => ?_⟩
    have := h2 (y + position ω (ι z * B)) (by
      rw [mem_cube_iff] at hy ⊢
      convert hy using 1; simp only []; abel)
    simpa using this
  have hbadZ : (Z \ G).card ≤ (BadSet ω n B h r).card := by
    have hfv : ∀ z ∈ Z, ∃ t ∈ Finset.Icc 1 n, position ω t - z ∈ K ∧ shft t ω ∈ Cov K (position ω t - z) := fun z hz => by
      obtain ⟨t, a, b, c, -⟩ := first_visit ω n r z hz; exact ⟨t, a, b, c⟩
    choose! T hT1 hT2 hT3 using hfv
    refine Finset.card_le_card_of_injOn (fun z => (T z, position ω (T z) - z)) ?_ ?_
    · intro z hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 hz)
      by_contra hcon
      obtain ⟨i, hi, _, _, h4⟩ := loc_bad ω n B h r (T z) z (hT1 z hz1) (hT2 z hz1) (hT3 z hz1) hh hcon
      exact hz2 (Finset.mem_filter.2 ⟨hz1, i, hi, h4⟩)
    · intro z _ z' _ heq
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 heq
      simp only at h1 h2
      rw [h1] at h2; simpa using h2
  have hbadP : (P \ G.image fun z => (ι z, z)).card ≤ (BadSet ω n B h r).card := by
    have hfv : ∀ q ∈ P, ∃ t ∈ Finset.Icc 1 n, position ω t - q.2 ∈ K ∧ shft t ω ∈ Cov K (position ω t - q.2) ∧ q.1 * B < t ∧ t ≤ (q.1 + 1) * B := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      have hi := Finset.mem_range.1 (Finset.mem_product.1 h1).1
      obtain ⟨s, hs, b, c, -⟩ := first_visit (shft (q.1 * B) ω) B r _ h2
      have hs := Finset.mem_Icc.1 hs
      have h3 : (q.1 + 1) * B ≤ n := (Nat.mul_le_mul_right _ hi).trans (Nat.div_mul_le_self n B)
      have h4 : (q.1 + 1) * B = q.1 * B + B := by ring
      have h5 : position ω (q.1 * B + s) - q.2 = position (shft (q.1 * B) ω) s - (q.2 - position ω (q.1 * B)) := by
        rw [position_add']; abel
      refine ⟨q.1 * B + s, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by rw [h5]; exact b, ?_, by omega, by omega⟩
      rw [h5, ← shft_shft]; exact c
    choose! T hT1 hT2 hT3 hT4 hT5 using hfv
    have huniq : ∀ i j t : ℕ, i * B < t → t ≤ (i + 1) * B → j * B < t → t ≤ (j + 1) * B → i = j := by
      intro i j t h1 h2 h3 h4
      have h5 : i * B < (j + 1) * B := by omega
      have h6 : j * B < (i + 1) * B := by omega
      have := Nat.lt_of_mul_lt_mul_right h5
      have := Nat.lt_of_mul_lt_mul_right h6
      omega
    refine Finset.card_le_card_of_injOn (fun q => (T q, position ω (T q) - q.2)) ?_ ?_
    · intro q hq
      obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 hq)
      by_contra hcon
      obtain ⟨i, hi, h2, h3, h4⟩ := loc_bad ω n B h r (T q) q.2 (hT1 q hz1) (hT2 q hz1) (hT3 q hz1) hh hcon
      have hqG : q.2 ∈ G := Finset.mem_filter.2 ⟨(Finset.mem_product.1 (Finset.mem_filter.1 hz1).1).2, i, hi, h4⟩
      refine hz2 (Finset.mem_image.2 ⟨q.2, hqG, ?_⟩)
      obtain ⟨h5, h6⟩ := (hι _ hqG).2 (T q) (hT1 q hz1) (hT2 q hz1)
      exact Prod.ext (huniq _ _ _ h5 h6 (hT4 q hz1) (hT5 q hz1)) rfl
    · intro q hq q' hq' heq
      have hz1 := (Finset.mem_sdiff.1 (Finset.mem_coe.1 hq)).1
      have hz1' := (Finset.mem_sdiff.1 (Finset.mem_coe.1 hq')).1
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 heq
      simp only at h1 h2
      rw [h1] at h2
      refine Prod.ext (huniq _ _ (T q) (hT4 q hz1) (hT5 q hz1) (h1 ▸ hT4 q' hz1') (h1 ▸ hT5 q' hz1')) (by simpa using h2)
  have hPne : P.Nonempty := by
    have : G.Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      rw [hcon, Finset.sdiff_empty] at hbadZ
      have h1 : (0:ℝ) < Z.card := by exact_mod_cast hZne.card_pos
      have h2 : (Z.card : ℝ) ≤ (BadSet ω n B h r).card := by exact_mod_cast hbadZ
      rw [hZe] at hbad
      nlinarith
    obtain ⟨z, hz⟩ := this
    exact ⟨_, hGP z hz⟩
  have hR : Rb ω n B = r := by
    apply le_antisymm
    · unfold Rb
      refine Finset.sup_le fun i hi => ?_
      obtain ⟨z, hz⟩ := maxCentres_ne (shft (i * B) ω) B hB
      exact le_maxRadius hd ω n _ ⟨_, loc_glob ω n B i _ (Finset.mem_range.1 hi) z hz⟩
    · obtain ⟨q, hq⟩ := hPne
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      unfold Rb
      exact (le_maxRadius hd _ B r ⟨_, h2⟩).trans (Finset.le_sup (f := fun i => maxRadius (shft (i * B) ω) B) (Finset.mem_product.1 h1).1)
  have hcnt : ∀ i ∈ Finset.range (n / B), cnt ω n B i = (Z.filter fun z => z - position ω (i * B) ∈ centresAt (shft (i * B) ω) B r).card := by
    intro i hi
    unfold cnt
    rw [hR]
    refine Finset.card_bij (fun z _ => z + position ω (i * B)) ?_ ?_ ?_
    · intro z hz
      exact Finset.mem_filter.2 ⟨loc_glob ω n B i r (Finset.mem_range.1 hi) z hz, by simpa using hz⟩
    · intro z _ z' _ h; simpa using h
    · intro z hz
      exact ⟨_, (Finset.mem_filter.1 hz).2, by simp⟩
  have hsumP : ∀ ψ : ℕ → ℝ, ∑ q ∈ P, ψ q.1 = ∑ i ∈ Finset.range (n / B), (cnt ω n B i : ℝ) * ψ i := by
    intro ψ
    simp only [P]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt i hi]
  have hcardP : (P.card : ℝ) = ∑ i ∈ Finset.range (n / B), (cnt ω n B i : ℝ) := by
    have := hsumP fun _ => 1
    simpa using this
  have hAux : Aux n B f ω = (∑ q ∈ P, Fi n B f ω q.1) / (P.card : ℝ) := by
    unfold Aux
    rw [hcardP, hsumP]
  rw [hAux]
  unfold tieAverage
  simp only
  refine avg_compare Z G P ι (fun z => f ((entryTime ω n z : ℝ) / n, scaledCentre n z)) (Fi n B f ω) C (L * (d * B / √n)) δ hC0 (by positivity) hδ1
    (Finset.filter_subset _ _) hGP (fun z => hC _) (fun i => hC _) (fun z hz => ?_) _ hbadZ hbadP hZne hbad
  refine (hL _ _).trans ?_
  gcongr
  rw [Prod.dist_eq]
  obtain ⟨hzZ, hz2⟩ := hloc z hz
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  refine max_le ?_ ?_
  · obtain ⟨a1, a2, _⟩ := entry_spec ω n z hzZ
    obtain ⟨a3, a4⟩ := (hι z hz).2 _ a1 ((mem_cube_iff _ _ _).1 a2)
    have e : (ι z + 1) * B = ι z * B + B := by ring
    simp only []
    rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
    have a5 : |(entryTime ω n z : ℝ) - ((ι z * B : ℕ) : ℝ)| ≤ B := by
      have : |(entryTime ω n z : ℤ) - ((ι z * B : ℕ) : ℤ)| ≤ B := by rw [abs_le]; constructor <;> omega
      exact_mod_cast this
    have a6 : √(n:ℝ) ≤ n := by
      rw [Real.sqrt_le_left hn0.le]
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    calc _ ≤ (B:ℝ) / √n := by
          have := Real.sqrt_pos.2 hn0
          gcongr
      _ ≤ 1 * B / √n := by rw [one_mul]
      _ ≤ _ := by gcongr
  · simp only []
    refine vec_dist n _ _ B fun i => ?_
    have h1 := hz2 z (hzz z)
    unfold visited at h1
    obtain ⟨s, hs, h2⟩ := Finset.mem_image.1 h1
    have h3 := pos_bound (shft (ι z * B) ω) s i
    rw [h2] at h3
    simp only [Pi.sub_apply] at h3
    exact h3.trans (by exact_mod_cast (Finset.mem_Icc.1 hs).2)


def sw (B i l : ℕ) : ℕ → ℕ := fun m => (Equiv.swap i l (m / B)) * B + m % B

lemma sw_div (B i l m : ℕ) (hB : 1 ≤ B) : sw B i l m / B = Equiv.swap i l (m / B) ∧ sw B i l m % B = m % B := by
  unfold sw
  have h := Nat.mod_lt m (by omega : 0 < B)
  constructor
  · rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_mod]

lemma sw_inj (B i l : ℕ) (hB : 1 ≤ B) : Function.Injective (sw B i l) := by
  intro a b hab
  obtain ⟨h1, h2⟩ := sw_div B i l a hB
  obtain ⟨h3, h4⟩ := sw_div B i l b hB
  rw [hab] at h1 h2
  have h5 : a / B = b / B := (Equiv.swap i l).injective (h1.symm.trans h3)
  have h6 : a % B = b % B := h2.symm.trans h4
  rw [← Nat.div_add_mod a B, ← Nat.div_add_mod b B, h5, h6]

def Tw {d : ℕ} (B i l : ℕ) (ω : Steps d) : Steps d := fun m => ω (sw B i l m)

lemma Tw_block {d : ℕ} (B i l j : ℕ) (hB : 1 ≤ B) (ω : Steps d) : ∀ s < B, shft (j * B) (Tw B i l ω) s = shft ((Equiv.swap i l j) * B) ω s := by
  intro s hs
  simp only [shft, Tw, sw]
  rw [mul_comm j B, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

lemma swap_lt {i l j k : ℕ} (hi : i < k) (hl : l < k) (hj : j < k) : Equiv.swap i l j < k := by
  rw [Equiv.swap_apply_def]; split_ifs <;> assumption

lemma Rb_Tw {d : ℕ} (n B i l : ℕ) (hB : 1 ≤ B) (hi : i < n / B) (hl : l < n / B) (ω : Steps d) : Rb (Tw B i l ω) n B = Rb ω n B := by
  unfold Rb
  have h : ∀ j, maxRadius (shft (j * B) (Tw B i l ω)) B = maxRadius (shft ((Equiv.swap i l j) * B) ω) B := fun j =>
    maxRadius_dep _ _ B (Tw_block B i l j hB ω)
  apply le_antisymm
  · refine Finset.sup_le fun j hj => ?_
    rw [h j]
    exact Finset.le_sup (f := fun i => maxRadius (shft (i * B) ω) B) (Finset.mem_range.2 (swap_lt hi hl (Finset.mem_range.1 hj)))
  · refine Finset.sup_le fun j hj => ?_
    have := h (Equiv.swap i l j)
    rw [Equiv.swap_apply_self] at this
    have h9 := Finset.le_sup (f := fun a => maxRadius (shft (a * B) (Tw B i l ω)) B) (b := Equiv.swap i l j) (Finset.mem_range.2 (swap_lt hi hl (Finset.mem_range.1 hj)))
    exact this.symm.le.trans h9

lemma cnt_Tw {d : ℕ} (n B i l j : ℕ) (hB : 1 ≤ B) (hi : i < n / B) (hl : l < n / B) (ω : Steps d) :
    cnt (Tw B i l ω) n B j = cnt ω n B (Equiv.swap i l j) := by
  unfold cnt
  rw [Rb_Tw n B i l hB hi hl, centresAt_dep _ _ B _ (Tw_block B i l j hB ω)]

noncomputable def Wt {d : ℕ} (n B : ℕ) (ω : Steps d) (i : ℕ) : ℝ := (cnt ω n B i : ℝ) / ∑ j ∈ Finset.range (n / B), (cnt ω n B j : ℝ)

lemma Wt_Tw {d : ℕ} (n B i l : ℕ) (hB : 1 ≤ B) (hi : i < n / B) (hl : l < n / B) (ω : Steps d) :
    Wt n B (Tw B i l ω) i = Wt n B ω l := by
  unfold Wt
  simp_rw [cnt_Tw n B i l _ hB hi hl]
  rw [Equiv.swap_apply_left]
  congr 1
  refine Finset.sum_nbij' (Equiv.swap i l) (Equiv.swap i l) ?_ ?_ ?_ ?_ ?_
  · intro j hj; exact Finset.mem_range.2 (swap_lt hi hl (Finset.mem_range.1 hj))
  · intro j hj; exact Finset.mem_range.2 (swap_lt hi hl (Finset.mem_range.1 hj))
  · intro j _; exact Equiv.swap_apply_self i l j
  · intro j _; exact Equiv.swap_apply_self i l j
  · intro j _; rfl

lemma Wt_nonneg {d : ℕ} (n B : ℕ) (ω : Steps d) (i : ℕ) : 0 ≤ Wt n B ω i := by unfold Wt; positivity

lemma Wt_sum {d : ℕ} (n B : ℕ) (hB : 1 ≤ B) (hk : 1 ≤ n / B) (ω : Steps d) : ∑ i ∈ Finset.range (n / B), Wt n B ω i = 1 := by
  unfold Wt
  rw [← Finset.sum_div]
  apply div_self
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup (Finset.range (n / B)) ⟨0, Finset.mem_range.2 hk⟩ (fun i => maxRadius (shft (i * B) ω) B)
  have h1 : 0 < cnt ω n B i := by
    unfold cnt Rb
    rw [h]
    exact (maxCentres_ne (shft (i * B) ω) B hB).card_pos
  have h2 : (0:ℝ) < cnt ω n B i := by exact_mod_cast h1
  have := Finset.single_le_sum (f := fun i => (cnt ω n B i : ℝ)) (fun _ _ => by positivity) hi
  linarith

lemma Wt_dep {d : ℕ} (n B i : ℕ) (hi : i < n / B) (ω ω' : Steps d) (h : ∀ k < n, ω k = ω' k) : Wt n B ω i = Wt n B ω' i := by
  have h1 : ∀ j < n / B, ∀ s < B, shft (j * B) ω s = shft (j * B) ω' s := by
    intro j hj s hs
    have h3 : (j + 1) * B ≤ n := (Nat.mul_le_mul_right _ hj).trans (Nat.div_mul_le_self n B)
    have h4 : (j + 1) * B = j * B + B := by ring
    exact h _ (by omega)
  have h2 : Rb ω n B = Rb ω' n B := by
    unfold Rb
    exact Finset.sup_congr rfl fun j hj => maxRadius_dep _ _ B (h1 j (Finset.mem_range.1 hj))
  have h3 : ∀ j < n / B, cnt ω n B j = cnt ω' n B j := by
    intro j hj
    unfold cnt
    rw [h2, centresAt_dep _ _ B _ (h1 j hj)]
  unfold Wt
  rw [h3 i hi, Finset.sum_congr rfl fun j hj => by rw [h3 j (Finset.mem_range.1 hj)]]

lemma Fi_dep {d : ℕ} (n B i : ℕ) (f : ℝ × Space d → ℝ) (ω ω' : Steps d) (h : ∀ k < i * B, ω k = ω' k) : Fi n B f ω i = Fi n B f ω' i := by
  unfold Fi; rw [position_dep ω ω' _ _ le_rfl h]

lemma pos_blocks {d : ℕ} (ω : Steps d) (B i : ℕ) : position ω (i * B) = ∑ j ∈ Finset.range i, position (shft (j * B) ω) B := by
  induction i with
  | zero => funext x; simp [position]
  | succ i ih => rw [Finset.sum_range_succ, ← ih, add_mul, one_mul, position_add']

lemma pos_Tw {d : ℕ} (B i l : ℕ) (hB : 1 ≤ B) (ω : Steps d) (x : Fin d) :
    |position (Tw B i l ω) (i * B) x - position ω (i * B) x| ≤ (2 * B : ℕ) := by
  rw [pos_blocks, pos_blocks, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  have h : ∀ j, position (shft (j * B) (Tw B i l ω)) B = position (shft ((Equiv.swap i l j) * B) ω) B := fun j =>
    position_dep _ _ B B le_rfl (Tw_block B i l j hB ω)
  simp_rw [h]
  have h0 : ∀ j ∈ Finset.range i, j ≠ l → position (shft ((Equiv.swap i l j) * B) ω) B x - position (shft (j * B) ω) B x = 0 := by
    intro j hj hjl
    rw [Equiv.swap_apply_of_ne_of_ne (by have := Finset.mem_range.1 hj; omega) hjl, sub_self]
  by_cases hl : l ∈ Finset.range i
  · rw [Finset.sum_eq_single_of_mem l hl h0]
    have a1 := abs_le.1 (pos_bound (shft ((Equiv.swap i l l) * B) ω) B x)
    have a2 := abs_le.1 (pos_bound (shft (l * B) ω) B x)
    rw [abs_le]; push_cast; constructor <;> linarith
  · rw [Finset.sum_eq_zero fun j hj => h0 j hj (fun h => hl (h ▸ hj))]
    simp

lemma exch (d : ℕ) (hd : 3 ≤ d) (f : ℝ × Space d → ℝ) (C L : ℝ) (hC : ∀ x, |f x| ≤ C) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |f x - f y| ≤ L * dist x y) (n B : ℕ) (hB : 1 ≤ B) (hk : 1 ≤ n / B) :
    |∫ ω, Aux n B f ω ∂(walkLaw d hd) - (∑ i ∈ Finset.range (n / B), ∫ ω, Fi n B f ω i ∂(walkLaw d hd)) / (n / B : ℕ)| ≤
      L * (d * (2 * B : ℕ) / √n) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set μ := walkLaw d hd
  set k := n / B with hkdef
  set η := L * (d * (2 * B : ℕ) / √n) with hη
  have hη0 : 0 ≤ η := by positivity
  have hiB : ∀ i < k, i * B ≤ n := fun i hi => (Nat.mul_le_mul_right _ hi.le).trans (Nat.div_mul_le_self n B)
  have mW : ∀ i < k, Measurable fun ω : Steps d => Wt n B ω i := fun i hi => meas_dep hd n _ fun ω ω' h => Wt_dep n B i hi ω ω' h
  have mF : ∀ i, Measurable fun ω : Steps d => Fi n B f ω i := fun i => meas_dep hd (i * B) _ fun ω ω' h => Fi_dep n B i f ω ω' h
  have hW1 : ∀ i < k, ∀ ω : Steps d, Wt n B ω i ≤ 1 := fun i hi ω => by
    rw [← Wt_sum n B hB hk ω]
    exact Finset.single_le_sum (f := fun i => Wt n B ω i) (fun _ _ => Wt_nonneg _ _ _ _) (Finset.mem_range.2 hi)
  have iW : ∀ i < k, Integrable (fun ω : Steps d => Wt n B ω i) μ := fun i hi =>
    Integrable.of_bound (mW i hi).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Wt_nonneg _ _ _ _)]; exact hW1 i hi ω)
  have iWG : ∀ i < k, ∀ G : Steps d → ℝ, Measurable G → (∀ ω, |G ω| ≤ C) → Integrable (fun ω : Steps d => Wt n B ω i * G ω) μ := fun i hi G hG hGC =>
    Integrable.of_bound ((mW i hi).mul hG).aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Wt_nonneg _ _ _ _)]
      calc _ ≤ 1 * C := mul_le_mul (hW1 i hi ω) (hGC ω) (abs_nonneg _) zero_le_one
        _ = C := one_mul C)
  have mT : ∀ i l, MeasurePreserving (Tw (d := d) B i l) μ μ := fun i l => walk_inj d hd _ (sw_inj B i l hB)
  have key : ∀ i < k, ∀ l < k, |∫ ω, Wt n B ω i * Fi n B f ω i ∂μ - ∫ ω, Wt n B ω l * Fi n B f ω i ∂μ| ≤ η * ∫ ω, Wt n B ω l ∂μ := by
    intro i hi l hl
    have e1 : ∫ ω, Wt n B ω i * Fi n B f ω i ∂μ = ∫ ω, Wt n B ω l * Fi n B f (Tw B i l ω) i ∂μ := by
      calc ∫ ω, Wt n B ω i * Fi n B f ω i ∂μ = ∫ ω, Wt n B ω i * Fi n B f ω i ∂(Measure.map (Tw B i l) μ) := by rw [(mT i l).map_eq]
        _ = ∫ ω, Wt n B (Tw B i l ω) i * Fi n B f (Tw B i l ω) i ∂μ :=
            integral_map (mT i l).measurable.aemeasurable ((mW i hi).mul (mF i)).aestronglyMeasurable
        _ = _ := by simp_rw [Wt_Tw n B i l hB hi hl]
    have h9 : ∫ ω, Wt n B ω l * Fi n B f (Tw B i l ω) i ∂μ - ∫ ω, Wt n B ω l * Fi n B f ω i ∂μ =
        ∫ ω, (Wt n B ω l * Fi n B f (Tw B i l ω) i - Wt n B ω l * Fi n B f ω i) ∂μ :=
      (integral_sub (iWG l hl (fun ω => Fi n B f (Tw B i l ω) i) ((mF i).comp (mT i l).measurable) fun ω => hC _) (iWG l hl _ (mF i) fun ω => hC _)).symm
    rw [e1, h9, ← integral_const_mul]
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((iW l hl).const_mul η) (Filter.Eventually.of_forall fun ω => ?_)
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Wt_nonneg _ _ _ _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Wt_nonneg _ _ _ _)
    unfold Fi
    refine (hL _ _).trans ?_
    rw [hη]
    gcongr
    rw [Prod.dist_eq]
    refine max_le (by rw [dist_self]; positivity) (vec_dist n _ _ _ fun x => pos_Tw B i l hB ω x)
  have hWs : ∀ ω : Steps d, ∑ i ∈ Finset.range k, Wt n B ω i = 1 := fun ω => Wt_sum n B hB hk ω
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have e2 : ∫ ω, Aux n B f ω ∂μ = ∑ i ∈ Finset.range k, ∫ ω, Wt n B ω i * Fi n B f ω i ∂μ := by
    rw [← integral_finset_sum _ fun i hi => iWG i (Finset.mem_range.1 hi) _ (mF i) fun ω => hC _]
    congr 1; funext ω
    unfold Aux Wt
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ l ∈ Finset.range k, ∫ ω, Wt n B ω l ∂μ = 1 := by
    rw [← integral_finset_sum _ fun i hi => iW i (Finset.mem_range.1 hi)]
    simp_rw [hWs]; simp
  have e4 : ∀ i, ∑ l ∈ Finset.range k, ∫ ω, Wt n B ω l * Fi n B f ω i ∂μ = ∫ ω, Fi n B f ω i ∂μ := by
    intro i
    rw [← integral_finset_sum _ fun l hl => iWG l (Finset.mem_range.1 hl) _ (mF i) fun ω => hC _]
    simp_rw [← Finset.sum_mul, hWs, one_mul]
  have key2 : ∀ i ∈ Finset.range k, |k * ∫ ω, Wt n B ω i * Fi n B f ω i ∂μ - ∫ ω, Fi n B f ω i ∂μ| ≤ η := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    rw [← e4 i]
    have : (k:ℝ) * ∫ ω, Wt n B ω i * Fi n B f ω i ∂μ = ∑ l ∈ Finset.range k, ∫ ω, Wt n B ω i * Fi n B f ω i ∂μ := by simp
    rw [this, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l hl => key i hi l (Finset.mem_range.1 hl)).trans ?_)
    rw [← Finset.mul_sum, e3, mul_one]
  rw [e2]
  have e5 : ∑ i ∈ Finset.range k, ∫ ω, Wt n B ω i * Fi n B f ω i ∂μ - (∑ i ∈ Finset.range k, ∫ ω, Fi n B f ω i ∂μ) / (k:ℕ) =
      (∑ i ∈ Finset.range k, (k * ∫ ω, Wt n B ω i * Fi n B f ω i ∂μ - ∫ ω, Fi n B f ω i ∂μ)) / k := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; field_simp
  rw [e5, abs_div, Nat.abs_cast, div_le_iff₀ hk0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ key2).trans ?_)
  rw [Finset.card_range, nsmul_eq_mul, mul_comm]


lemma cos_lim (c : ℝ) : Tendsto (fun n : ℕ => (n:ℝ) * (Real.cos (c / √n) - 1)) atTop (𝓝 (-c^2/2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ => c^4 * (5/96) / (n:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (c^2)] with n hn hc
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs := Real.sqrt_pos.2 hn0
  have hs2 : √(n:ℝ)^2 = n := Real.sq_sqrt hn0.le
  have h1 : |c / √n| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_one hs]
    exact Real.abs_le_sqrt hc
  have h2 := Real.cos_bound h1
  have h3 : |c / √n| ^ 4 = c^4 / n^2 := by
    rw [show |c / √n| ^ 4 = (|c / √n| ^ 2)^2 by ring, sq_abs, div_pow, hs2]; ring
  rw [h3] at h2
  have h4 : (n:ℝ) * (Real.cos (c / √n) - 1) - -c^2/2 = n * (Real.cos (c / √n) - (1 - (c / √n)^2/2)) := by
    rw [div_pow, hs2]; field_simp; ring
  rw [h4, Real.norm_eq_abs, abs_mul, abs_of_pos hn0]
  calc _ ≤ (n:ℝ) * (c^4 / n^2 * (5/96)) := by gcongr
    _ = _ := by field_simp

lemma cos_pow_lim (d : ℕ) (hd : 3 ≤ d) (ξ : Fin d → ℝ) (t : ℝ) (m : ℕ → ℕ) (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => ((∑ i, Real.cos (ξ i / √n)) / d) ^ (m n)) atTop (𝓝 (Real.exp (-(∑ i, ξ i ^ 2) / (2 * d) * t))) := by
  have hdp : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set g : ℕ → ℝ := fun n => (∑ i, (Real.cos (ξ i / √n) - 1)) / d with hg
  have h1 : Tendsto (fun n : ℕ => (n:ℝ) * g n) atTop (𝓝 (-(∑ i, ξ i ^ 2) / (2 * d))) := by
    have : Tendsto (fun n : ℕ => (∑ i, (n:ℝ) * (Real.cos (ξ i / √n) - 1)) / d) atTop (𝓝 ((∑ i, -ξ i ^ 2 / 2) / d)) :=
      (tendsto_finset_sum _ fun i _ => cos_lim (ξ i)).div_const _
    have e : (∑ i, -ξ i ^ 2 / 2) / (d:ℝ) = -(∑ i, ξ i ^ 2) / (2 * d) := by
      rw [← Finset.sum_div, Finset.sum_neg_distrib]; field_simp
    rw [e] at this
    refine this.congr fun n => ?_
    simp only [hg]; rw [← Finset.mul_sum]; ring
  have h2 := Real.tendsto_one_add_pow_exp_of_tendsto h1
  have h3 := h2.rpow hm (Or.inl (Real.exp_pos _).ne')
  rw [← Real.exp_mul] at h3
  refine h3.congr' ?_
  have h4 : ∀ᶠ n in atTop, 0 < (1 + g n) ^ n := h2.eventually (lt_mem_nhds (Real.exp_pos _))
  have h5 : Tendsto g atTop (𝓝 0) := by
    have := h1.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
  have h6 : ∀ᶠ n in atTop, -1 < g n := h5.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [h6, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have e : (∑ i, Real.cos (ξ i / √n)) / d = 1 + g n := by
    simp only [hg]; rw [Finset.sum_sub_distrib]; simp; field_simp; ring
  rw [e, ← Real.rpow_natCast (1 + g n) n, ← Real.rpow_mul (by linarith), mul_div_cancel₀ _ hn0.ne', Real.rpow_natCast]

lemma meas_scaled {d : ℕ} (hd : 3 ≤ d) (n m : ℕ) : Measurable (fun ω : Steps d => scaledCentre n (position ω m)) :=
  meas_dep hd m _ fun ω ω' h => by rw [position_dep ω ω' m m le_rfl h]

lemma clt (d : ℕ) (hd : 3 ≤ d) (t : ℝ) (ht : 0 ≤ t) (m : ℕ → ℕ) (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t))
    (g : Space d → ℝ) (hg : Continuous g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) :
    Tendsto (fun n : ℕ => ∫ ω, g (scaledCentre n (position ω (m n))) ∂(walkLaw d hd)) atTop
      (𝓝 (∫ x, g (√(t / d) • x) ∂(ProbabilityTheory.stdGaussian (Space d)))) := by
  have hdp : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have ms : Measurable (fun x : Space d => √(t / d) • x) := by fun_prop
  let ν : ℕ → ProbabilityMeasure (Space d) := fun n => ⟨Measure.map (fun ω => scaledCentre n (position ω (m n))) (walkLaw d hd),
    Measure.isProbabilityMeasure_map (meas_scaled hd n (m n)).aemeasurable⟩
  let ν0 : ProbabilityMeasure (Space d) := ⟨Measure.map (fun x : Space d => √(t / d) • x) (ProbabilityTheory.stdGaussian (Space d)),
    Measure.isProbabilityMeasure_map ms.aemeasurable⟩
  have hconv : Tendsto ν atTop (𝓝 ν0) := by
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro ξ
    have e0 : charFun (ν0 : Measure (Space d)) ξ = ((Real.exp (-(∑ i, ξ i ^ 2) / (2 * d) * t) : ℝ) : ℂ) := by
      change charFun (Measure.map (fun x : Space d => √(t / d) • x) (ProbabilityTheory.stdGaussian (Space d))) ξ = _
      rw [charFun_map_smul, ProbabilityTheory.charFun_stdGaussian, Complex.ofReal_exp]
      congr 1
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have : ‖ξ‖^2 = ∑ i, ξ i ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
      have h2 : -(√(t / d) * ‖ξ‖)^2 / 2 = -(∑ i, ξ i ^ 2) / (2 * d) * t := by
        rw [mul_pow, Real.sq_sqrt (by positivity), this]; field_simp
      rw [← h2]; push_cast; ring
    have e1 : ∀ n, charFun (ν n : Measure (Space d)) ξ = ((((∑ i, Real.cos (ξ i / √n)) / d) ^ (m n) : ℝ) : ℂ) := by
      intro n
      change charFun (Measure.map (fun ω => scaledCentre n (position ω (m n))) (walkLaw d hd)) ξ = _
      rw [charFun_apply, integral_map (meas_scaled hd n (m n)).aemeasurable (by fun_prop)]
      rw [Complex.ofReal_pow, ← walk_char d hd (fun i => ξ i / √n) (m n)]
      congr 1; funext ω
      rw [mul_comm]
      congr 3
      unfold scaledCentre asVector
      rw [inner_smul_left, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp; ring
    rw [e0]
    simp_rw [e1]
    exact (Complex.continuous_ofReal.tendsto _).comp (cos_pow_lim d hd (fun i => ξ i) t m hm)
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv) (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hC)
  have e2 : ∀ n, ∫ x, (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hC) x ∂(ν n : Measure (Space d)) = ∫ ω, g (scaledCentre n (position ω (m n))) ∂(walkLaw d hd) := fun n =>
    integral_map (meas_scaled hd n (m n)).aemeasurable hg.aestronglyMeasurable
  have e3 : ∫ x, (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hC) x ∂(ν0 : Measure (Space d)) = ∫ x, g (√(t / d) • x) ∂(ProbabilityTheory.stdGaussian (Space d)) :=
    integral_map ms.aemeasurable hg.aestronglyMeasurable
  rw [e3] at h
  simp_rw [e2] at h
  exact h

lemma floor_avg (k : ℕ) (hk : 1 ≤ k) (u : ℕ → ℝ) :
    ∫ t in Set.Icc (0:ℝ) 1, u ⌊t * k⌋₊ = (∑ i ∈ Finset.range k, u i) / k := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  rw [← Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := volume) (a := (0:ℝ)) (b := 1))]
  have hfl : ∀ i : ℕ, ∀ t ∈ Set.Ico ((i:ℝ)/k) ((i+1)/k), ⌊t * k⌋₊ = i := by
    intro i t ht
    rw [Nat.floor_eq_iff (by have : (0:ℝ) ≤ i / k := by positivity
                             have := this.trans ht.1; positivity)]
    exact ⟨(div_le_iff₀ hk0).1 ht.1, (lt_div_iff₀ hk0).1 ht.2⟩
  have hU : Set.Ico (0:ℝ) 1 = ⋃ i ∈ Finset.range k, Set.Ico ((i:ℝ)/k) ((i+1)/k) := by
    ext t
    simp only [Set.mem_iUnion, Finset.mem_range]
    constructor
    · intro ht
      have h0 : 0 ≤ t * k := mul_nonneg ht.1 hk0.le
      refine ⟨⌊t * k⌋₊, ?_, (div_le_iff₀ hk0).2 (Nat.floor_le h0), (lt_div_iff₀ hk0).2 (Nat.lt_floor_add_one _)⟩
      rw [Nat.floor_lt h0]
      have := ht.2; nlinarith
    · rintro ⟨i, hi, h1, h2⟩
      have hi' : (i:ℝ) + 1 ≤ k := by exact_mod_cast hi
      exact ⟨le_trans (by positivity) h1, h2.trans_le ((div_le_one hk0).2 hi')⟩
  rw [hU, integral_biUnion_finset _ (fun i _ => measurableSet_Ico)]
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ => u i) fun t ht => by simp only [hfl i t ht]]
    rw [setIntegral_const, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by rw [← sub_div]; exact div_nonneg (by linarith) hk0.le)]
    simp; field_simp; try ring
  · intro i _ j _ hij
    refine Set.disjoint_left.2 fun t h1 h2 => hij ?_
    rw [← hfl i t h1, hfl j t h2]
  · intro i _
    refine (integrableOn_const (C := u i) (by simp)).congr_fun (fun t ht => by simp only [hfl i t ht]) measurableSet_Ico


lemma lim_avg (d : ℕ) (hd : 3 ≤ d) (f : ℝ × Space d → ℝ) (hf : Continuous f) (C L : ℝ) (hC : ∀ x, |f x| ≤ C) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |f x - f y| ≤ L * dist x y) (B : ℕ → ℕ) (hB : ∀ᶠ n in atTop, 1 ≤ B n)
    (hBn : Tendsto (fun n => (B n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ i ∈ Finset.range (n / B n), ∫ ω, Fi n (B n) f ω i ∂(walkLaw d hd)) / (n / B n : ℕ)) atTop
      (𝓝 (∫ t in Set.Icc (0:ℝ) 1, ∫ x, f (t, √(t / d) • x) ∂(ProbabilityTheory.stdGaussian (Space d)))) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hFb : ∀ n i, |∫ ω, Fi n (B n) f ω i ∂(walkLaw d hd)| ≤ C := fun n i => by
    have := norm_integral_le_of_norm_le_const (μ := walkLaw d hd) (f := fun ω => Fi n (B n) f ω i) (C := C) (Filter.Eventually.of_forall fun ω => hC _)
    simpa using this
  have hk : ∀ᶠ n in atTop, 1 ≤ n / B n := by
    filter_upwards [hB, hBn.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 1] with n h1 h2 h3
    have hn0 : (0:ℝ) < n := by exact_mod_cast h3
    rw [div_lt_one hn0] at h2
    exact Nat.div_pos (by exact_mod_cast h2.le) (by omega)
  have key : Tendsto (fun n => ∫ t in Set.Icc (0:ℝ) 1, (fun i => ∫ ω, Fi n (B n) f ω i ∂(walkLaw d hd)) ⌊t * (n / B n : ℕ)⌋₊) atTop
      (𝓝 (∫ t in Set.Icc (0:ℝ) 1, ∫ x, f (t, √(t / d) • x) ∂(ProbabilityTheory.stdGaussian (Space d)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ?_) (integrable_const _) (fun n => Filter.Eventually.of_forall fun t => hFb n _) ?_
    · exact ((Measurable.of_discrete (f := fun i => ∫ ω, Fi n (B n) f ω i ∂(walkLaw d hd))).comp
        (Nat.measurable_floor.comp (by fun_prop : Measurable fun t : ℝ => t * (n / B n : ℕ)))).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun t ht => ?_
      set m : ℕ → ℕ := fun n => ⌊t * (n / B n : ℕ)⌋₊ * B n with hmdef
      have hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t) := by
        have h0 : Tendsto (fun n => t - 2 * ((B n : ℝ) / n)) atTop (𝓝 t) := by
          have := (tendsto_const_nhds (x := t)).sub (hBn.const_mul 2)
          simpa using this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
        · filter_upwards [hB, eventually_ge_atTop 1] with n h1 h3
          have hn0 : (0:ℝ) < n := by exact_mod_cast h3
          have hb0 : (0:ℝ) < B n := by exact_mod_cast h1
          rw [le_div_iff₀ hn0]
          have a1 : t * (n / B n : ℕ) < ⌊t * (n / B n : ℕ)⌋₊ + 1 := Nat.lt_floor_add_one _
          have a2 : (n:ℝ) ≤ B n * ((n / B n : ℕ) + 1) := by exact_mod_cast (Nat.lt_mul_div_succ n (by omega : 0 < B n)).le
          have a3 : (t - 2 * ((B n : ℝ) / n)) * n = t * n - 2 * B n := by field_simp
          rw [a3]
          simp only [hmdef]; push_cast
          have a4 : t * n ≤ t * (B n * ((n / B n : ℕ) + 1)) := mul_le_mul_of_nonneg_left a2 ht.1
          have a5 : t * (n / B n : ℕ) * B n ≤ (⌊t * (n / B n : ℕ)⌋₊ + 1) * B n := mul_le_mul_of_nonneg_right a1.le hb0.le
          have a6 : t * B n ≤ 1 * B n := mul_le_mul_of_nonneg_right ht.2 hb0.le
          push_cast at a4 a5 ⊢
          linarith
        · filter_upwards [eventually_ge_atTop 1] with n h3
          have hn0 : (0:ℝ) < n := by exact_mod_cast h3
          rw [div_le_iff₀ hn0]
          have a1 : (⌊t * (n / B n : ℕ)⌋₊ : ℝ) ≤ t * (n / B n : ℕ) := Nat.floor_le (mul_nonneg ht.1 (Nat.cast_nonneg _))
          have a2 : ((n / B n : ℕ) : ℝ) * B n ≤ n := by exact_mod_cast Nat.div_mul_le_self n (B n)
          simp only [hmdef]; rw [Nat.cast_mul]
          calc _ ≤ t * (n / B n : ℕ) * B n := mul_le_mul_of_nonneg_right a1 (Nat.cast_nonneg _)
            _ = t * ((n / B n : ℕ) * B n) := by ring
            _ ≤ t * n := mul_le_mul_of_nonneg_left a2 ht.1
      have hc := clt d hd t ht.1 m hm (fun x => f (t, x)) (by fun_prop) C (fun x => hC _)
      have hdiff : Tendsto (fun n => ∫ ω, Fi n (B n) f ω ⌊t * (n / B n : ℕ)⌋₊ ∂(walkLaw d hd) - ∫ ω, f (t, scaledCentre n (position ω (m n))) ∂(walkLaw d hd)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n => L * |(m n : ℝ) / n - t|) atTop (𝓝 0) := by
          have := ((hm.sub_const t).abs).const_mul L
          simpa using this
        refine squeeze_zero_norm (fun n => ?_) h0
        have i1 : Integrable (fun ω => Fi n (B n) f ω ⌊t * (n / B n : ℕ)⌋₊) (walkLaw d hd) :=
          Integrable.of_bound (meas_dep hd _ _ fun ω ω' h => Fi_dep n (B n) _ f ω ω' h).aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => hC _)
        have i2 : Integrable (fun ω => f (t, scaledCentre n (position ω (m n)))) (walkLaw d hd) :=
          Integrable.of_bound (meas_dep hd (m n) _ fun ω ω' h => by rw [position_dep ω ω' _ _ le_rfl h]).aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => hC _)
        rw [← integral_sub i1 i2]
        have := norm_integral_le_of_norm_le_const (μ := walkLaw d hd) (f := fun ω => Fi n (B n) f ω ⌊t * (n / B n : ℕ)⌋₊ - f (t, scaledCentre n (position ω (m n)))) (C := L * |(m n : ℝ) / n - t|) (Filter.Eventually.of_forall fun ω => by
          unfold Fi
          refine (hL _ _).trans ?_
          gcongr
          rw [Prod.dist_eq]
          refine max_le (le_of_eq (Real.dist_eq _ _)) ?_
          simp only [hmdef, dist_self]; positivity)
        simpa using this
      have := hdiff.add hc
      simpa using this
  refine key.congr' ?_
  filter_upwards [hk] with n hn
  exact floor_avg (n / B n) hn (fun i => ∫ ω, Fi n (B n) f ω i ∂(walkLaw d hd))

lemma Aux_bdd {d : ℕ} (n B : ℕ) (f : ℝ × Space d → ℝ) (C : ℝ) (hC : ∀ x, |f x| ≤ C) (ω : Steps d) : |Aux n B f ω| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have h0 : 0 ≤ ∑ i ∈ Finset.range (n / B), (cnt ω n B i : ℝ) := by positivity
  unfold Aux
  rw [abs_div, abs_of_nonneg h0]
  refine div_le_of_le_mul₀ h0 hC0 ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, Nat.abs_cast, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _) (by positivity)

lemma Aux_meas {d : ℕ} (hd : 3 ≤ d) (n B : ℕ) (f : ℝ × Space d → ℝ) : Measurable (Aux n B f) := by
  refine meas_dep hd n _ fun ω ω' h => ?_
  have e : ∀ ω : Steps d, Aux n B f ω = ∑ i ∈ Finset.range (n / B), Wt n B ω i * Fi n B f ω i := by
    intro ω
    unfold Aux Wt
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, e]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [Wt_dep n B i hi ω ω' h, Fi_dep n B i f ω ω' fun k hk => h k (lt_of_lt_of_le hk ((Nat.mul_le_mul_right _ hi.le).trans (Nat.div_mul_le_self n B)))]

lemma main_lip (d : ℕ) (hd : 3 ≤ d) (f : ℝ × Space d → ℝ) (hf : Continuous f) (C L : ℝ) (hC : ∀ x, |f x| ≤ C) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |f x - f y| ≤ L * dist x y) :
    Tendsto (fun n => ∫ ω, tieAverage n f ω ∂(walkLaw d hd)) atTop
      (𝓝 (∫ t in Set.Icc (0:ℝ) 1, ∫ x, f (t, √(t / d) • x) ∂(ProbabilityTheory.stdGaussian (Space d)))) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set B : ℕ → ℕ := fun n => (aN n)^40 with hBdef
  have hBs : Tendsto (fun n => (B n : ℝ) / √n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => ((aN n : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp aN_tendsto)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ h0
    filter_upwards [aN_tendsto.eventually_ge_atTop 1] with n hn
    have ha1 : (1:ℝ) ≤ aN n := by exact_mod_cast hn
    have ha0 : (0:ℝ) < aN n := by linarith
    have h1 : ((aN n : ℕ) : ℝ)^50 ≤ √n := by
      apply Real.le_sqrt_of_sq_le
      rw [← pow_mul]; exact_mod_cast aN_le n
    have h2 : (0:ℝ) < √n := lt_of_lt_of_le (by positivity) h1
    rw [div_le_iff₀ h2]
    simp only [hBdef]; push_cast
    calc ((aN n : ℕ) : ℝ)^40 ≤ (aN n : ℝ)^49 := pow_le_pow_right₀ ha1 (by norm_num)
      _ = (aN n : ℝ)⁻¹ * (aN n : ℝ)^50 := by field_simp
      _ ≤ _ := by gcongr
  have hBn : Tendsto (fun n => (B n : ℝ) / n) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hBs
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h2 : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by linarith)
    have h3 : √(n:ℝ) ≤ n := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    gcongr
  have hB1 : ∀ᶠ n in atTop, 1 ≤ B n := by
    filter_upwards [aN_tendsto.eventually_ge_atTop 1] with n hn
    exact Nat.one_le_pow _ _ (by omega)
  have hlim := lim_avg d hd f hf C L hC hL0 hL B hB1 hBn
  have hη : Tendsto (fun n => L * (d * (2 * B n : ℕ) / √n) + L * (d * B n / √n)) atTop (𝓝 0) := by
    have := hBs.const_mul (3 * L * d)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    push_cast; ring
  have hdiff : Tendsto (fun n => ∫ ω, tieAverage n f ω ∂(walkLaw d hd) - (∑ i ∈ Finset.range (n / B n), ∫ ω, Fi n (B n) f ω i ∂(walkLaw d hd)) / (n / B n : ℕ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ : ℝ := min (1/2) (ε / (4 * (3 * C + 1))) with hδdef
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1/2 := min_le_left _ _
    have hδ2 : 3 * C * δ ≤ ε / 4 := by
      have : δ ≤ ε / (4 * (3 * C + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    set e' : ℝ := ε / (4 * (2 * C + 1)) with he'
    have he0 : 0 < e' := by positivity
    have he2 : 2 * C * e' ≤ ε / 4 := by
      have : e' * (4 * (2 * C + 1)) = ε := by rw [he']; field_simp
      nlinarith
    filter_upwards [bad_small d hd δ hδ0 (by linarith) e' he0, hη.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)), hB1,
      hBn.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 1, aN_tendsto.eventually_ge_atTop 1] with n h1 h2 h3 h4 h5 h6
    have hn0 : (0:ℝ) < n := by exact_mod_cast h5
    rw [div_lt_one hn0] at h4
    have hk : 1 ≤ n / B n := Nat.div_pos (by exact_mod_cast h4.le) (by omega)
    have hex := exch d hd f C L hC hL0 hL n (B n) h3 hk
    set μ := walkLaw d hd with hμ
    set Bd : Set (Steps d) := {ω | δ * (maxCentres ω n).card < (BadSet ω n ((aN n)^40) ((aN n)^24) (maxRadius ω n)).card} with hBd
    set E := toMeasurable μ Bd with hE
    have mE : MeasurableSet E := measurableSet_toMeasurable _ _
    have hEm : μ.real E ≤ e' := by
      rw [Measure.real, hE, measure_toMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal he0.le h1
    have hpt : ∀ ω, ‖tieAverage n f ω - Aux n (B n) f ω‖ ≤ (L * (d * B n / √n) + 3 * C * δ) + 2 * C * E.indicator (1 : Steps d → ℝ) ω := by
      intro ω
      rw [Real.norm_eq_abs]
      by_cases hω : ω ∈ Bd
      · have : ω ∈ E := subset_toMeasurable _ _ hω
        rw [Set.indicator_of_mem this]
        have a1 := abs_sub (tieAverage n f ω) (Aux n (B n) f ω)
        have a2 := tieAverage_bdd n f C hC ω
        have a3 := Aux_bdd n (B n) f C hC ω
        have a4 : 0 ≤ L * (d * B n / √n) + 3 * C * δ := by positivity
        simp only [Pi.one_apply]; linarith
      · have a1 := couple hd f C L hC hL0 hL ω n (B n) ((aN n)^24) h5 h3 (Nat.one_le_pow _ _ (by omega)) δ (by linarith) (not_lt.1 hω)
        have a2 : 0 ≤ 2 * C * E.indicator (1 : Steps d → ℝ) ω := by
          refine mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by simp) _)
        linarith
    have i1 := tieAverage_int d hd n f C hC
    have i2 : Integrable (Aux n (B n) f) μ := Integrable.of_bound (Aux_meas hd n (B n) f).aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => Aux_bdd n (B n) f C hC ω)
    have i3 : Integrable (E.indicator (1 : Steps d → ℝ)) μ := (integrable_const (1:ℝ)).indicator mE
    have hint : |∫ ω, tieAverage n f ω ∂μ - ∫ ω, Aux n (B n) f ω ∂μ| ≤ (L * (d * B n / √n) + 3 * C * δ) + 2 * C * e' := by
      rw [← integral_sub i1 i2, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le ((integrable_const _).add (i3.const_mul (2 * C))) (Filter.Eventually.of_forall hpt)).trans ?_
      have : ∫ ω, ((L * (d * B n / √n) + 3 * C * δ) + 2 * C * E.indicator (1 : Steps d → ℝ) ω) ∂μ = (L * (d * B n / √n) + 3 * C * δ) + 2 * C * μ.real E := by
        rw [integral_add (integrable_const _) (i3.const_mul _), integral_const_mul, integral_indicator_one mE]; simp
      refine this.le.trans ?_
      gcongr
    rw [Real.dist_eq, sub_zero]
    have a5 := abs_sub_le (∫ ω, tieAverage n f ω ∂μ) (∫ ω, Aux n (B n) f ω ∂μ) ((∑ i ∈ Finset.range (n / B n), ∫ ω, Fi n (B n) f ω i ∂μ) / (n / B n : ℕ))
    linarith
  have := hdiff.add hlim
  simpa using this

lemma final_part (d : ℕ) (hd : 3 ≤ d) (f : ℝ × Space d → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    Integrable (fun p : ℝ × Space d => f (p.1, Real.sqrt (p.1 / (d : ℝ)) • p.2)) (uniformGaussian d) ∧
    Tendsto (fun n : ℕ => ∫ ω, tieAverage n f ω ∂(walkLaw d hd)) atTop
      (𝓝 (∫ p, f (p.1, Real.sqrt (p.1 / (d : ℝ)) • p.2) ∂(uniformGaussian d))) := by
  haveI p1 : IsProbabilityMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) := ⟨by simp⟩
  haveI p2 : IsProbabilityMeasure (uniformGaussian d) := by unfold uniformGaussian; infer_instance
  let Φ : ℝ × Space d → ℝ × Space d := fun p => (p.1, Real.sqrt (p.1 / (d : ℝ)) • p.2)
  have hΦ : Continuous Φ := by fun_prop
  have hgi : ∀ f : ℝ × Space d → ℝ, Continuous f → ∀ C, (∀ x, |f x| ≤ C) → Integrable (fun p => f (Φ p)) (uniformGaussian d) := fun f hf C hC =>
    Integrable.of_bound (hf.comp hΦ).aestronglyMeasurable C (Filter.Eventually.of_forall fun _ => hC _)
  refine ⟨hgi f hf C hC, ?_⟩
  classical
  let κf : ℕ → Steps d → Measure (ℝ × Space d) := fun n ω => ((maxCentres ω (n+1)).card : ENNReal)⁻¹ •
    ∑ z ∈ maxCentres ω (n+1), Measure.dirac ((entryTime ω (n+1) z : ℝ) / ((n+1 : ℕ) : ℝ), scaledCentre (n+1) z)
  have mκ : ∀ n, Measurable (κf n) := fun n => meas_dep hd (n+1) _ fun ω ω' h => by
    simp only [κf, maxCentres_dep ω ω' (n+1) h, entryTime_dep ω ω' (n+1) h]
  let κ : ℕ → ProbabilityTheory.Kernel (Steps d) (ℝ × Space d) := fun n => ⟨κf n, mκ n⟩
  have hκp : ∀ n, ProbabilityTheory.IsMarkovKernel (κ n) := fun n => ⟨fun ω => ⟨by
    change κf n ω Set.univ = 1
    have h1 := (maxCentres_ne ω (n+1) (by omega)).card_pos
    simp only [κf, Measure.smul_apply, Measure.finset_sum_apply, measure_univ, Finset.sum_const, smul_eq_mul, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast h1.ne') (ENNReal.natCast_ne_top _)⟩⟩
  have hκi : ∀ n ω, ∀ f : ℝ × Space d → ℝ, Continuous f → ∫ x, f x ∂(κ n ω) = tieAverage (n+1) f ω := by
    intro n ω f hf
    change ∫ x, f x ∂(κf n ω) = _
    simp only [κf]
    rw [integral_smul_measure, integral_finsetSum_measure fun z _ => integrable_dirac (by simp)]
    simp_rw [integral_dirac]
    unfold tieAverage
    simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    rw [inv_mul_eq_div]
  let ν : ℕ → ProbabilityMeasure (ℝ × Space d) := fun n => ⟨Measure.map Prod.snd ((walkLaw d hd).compProd (κ n)),
    haveI := hκp n; Measure.isProbabilityMeasure_map measurable_snd.aemeasurable⟩
  let ν0 : ProbabilityMeasure (ℝ × Space d) := ⟨Measure.map Φ (uniformGaussian d), Measure.isProbabilityMeasure_map hΦ.measurable.aemeasurable⟩
  have hν : ∀ n, ∀ f : ℝ × Space d → ℝ, Continuous f → ∀ C, (∀ x, |f x| ≤ C) → ∫ x, f x ∂(ν n : Measure (ℝ × Space d)) = ∫ ω, tieAverage (n+1) f ω ∂(walkLaw d hd) := by
    intro n f hf C hC
    haveI := hκp n
    change ∫ x, f x ∂(Measure.map Prod.snd ((walkLaw d hd).compProd (κ n))) = _
    rw [integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable, Measure.integral_compProd]
    · simp_rw [hκi n _ f hf]
    · exact Integrable.of_bound (hf.comp continuous_snd |>.measurable.aestronglyMeasurable) C (Filter.Eventually.of_forall fun _ => hC _)
  have hν0 : ∀ f : ℝ × Space d → ℝ, Continuous f → ∫ x, f x ∂(ν0 : Measure (ℝ × Space d)) = ∫ p, f (Φ p) ∂(uniformGaussian d) := fun f hf =>
    integral_map hΦ.measurable.aemeasurable hf.aestronglyMeasurable
  have hconv : Tendsto ν atTop (𝓝 ν0) := by
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    rintro f ⟨D, hD⟩ ⟨L, hL⟩
    have hb : ∀ x, |f x| ≤ D + |f 0| := fun x => by
      have h1 := hD x 0
      rw [Real.dist_eq] at h1
      have h2 := abs_add_le (f x - f 0) (f 0)
      rw [sub_add_cancel] at h2; linarith
    simp_rw [hν _ f hL.continuous _ hb]
    rw [hν0 f hL.continuous]
    have h1 := main_lip d hd f hL.continuous _ L hb L.2 (fun x y => by
      have := hL.dist_le_mul x y
      rwa [Real.dist_eq] at this)
    have h2 : ∫ p, f (Φ p) ∂(uniformGaussian d) = ∫ t in Set.Icc (0:ℝ) 1, ∫ x, f (t, √(t / d) • x) ∂(ProbabilityTheory.stdGaussian (Space d)) := by
      have := hgi f hL.continuous _ hb
      unfold uniformGaussian at this ⊢
      rw [integral_prod _ this]
    rw [h2]
    exact h1.comp (tendsto_add_atTop_nat 1)
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv) (BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC)
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] at h
  simp_rw [hν _ f hf C hC] at h
  rw [hν0 f hf] at h
  exact (tendsto_add_atTop_iff_nat 1).1 h

end Prove2MeErdosReveszCubeCentres.Proof_joint_entry_and_uniform_centre_limit

open Prove2MeErdosReveszCubeCentres.Proof_joint_entry_and_uniform_centre_limit

theorem Prove2MeErdosReveszCubeCentres.joint_entry_and_uniform_centre_limit
    (d : ℕ) (hd : 3 ≤ d) :
    (∀ (ω : Steps d) (n : ℕ), 1 ≤ n →
      (maxCentres ω n).Nonempty ∧
      ∀ z ∈ maxCentres ω n, entryTime ω n z ∈ Finset.Icc 1 n) ∧
    (∀ f : ℝ × Space d → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      let g := fun p : ℝ × Space d => f (p.1, Real.sqrt (p.1 / (d : ℝ)) • p.2)
      (∀ n : ℕ, 1 ≤ n → Integrable (tieAverage n f) (walkLaw d hd)) ∧
      Integrable g (uniformGaussian d) ∧
      Tendsto (fun n : ℕ => ∫ ω, tieAverage n f ω ∂(walkLaw d hd))
        atTop (𝓝 (∫ p, g p ∂(uniformGaussian d)))) := by
  refine ⟨fun ω n hn => ⟨maxCentres_ne ω n hn, fun z hz => (entry_spec ω n z hz).1⟩, fun f hf hb => ?_⟩
  obtain ⟨C, hC⟩ := hb
  obtain ⟨h1, h2⟩ := final_part d hd f hf C hC
  exact ⟨fun n _ => tieAverage_int d hd n f C hC, h1, h2⟩
