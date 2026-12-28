-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosReveszFavourites.Proof_eventual_polylog_bound.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosReveszFavourites

open Prove2MeErdosReveszFavourites

namespace Prove2MeErdosReveszFavourites.Proof_eventual_polylog_bound

open MeasureTheory

noncomputable def fm (ι : Type) : Measure (ι → Bool) :=
  Measure.infinitePi (X := fun _ : ι => Bool) (fun _ : ι => (PMF.uniformOfFintype Bool).toMeasure)

instance fm_prob (ι : Type) : IsProbabilityMeasure (fm ι) := by
  unfold fm; infer_instance

def run {ι S : Type} (cell : S → ι) (step : S → Bool → S) (s0 : S) (e : ι → Bool) : ℕ → S
  | 0 => s0
  | n + 1 => step (run cell step s0 e n) (e (cell (run cell step s0 e n)))

theorem run_congr {ι S : Type} (cell : S → ι) (step : S → Bool → S) (s0 : S) (e e0 : ι → Bool) (n : ℕ)
    (h : ∀ i < n, e (cell (run cell step s0 e i)) = e0 (cell (run cell step s0 e0 i))) :
    ∀ i ≤ n, run cell step s0 e i = run cell step s0 e0 i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := h i (by omega)
    simp only [run]
    rw [h2, h1]

theorem cyl {ι S : Type} (cell : S → ι) (step : S → Bool → S) (s0 : S) (e0 : ι → Bool) (n : ℕ)
    (hinj : Function.Injective (fun i => cell (run cell step s0 e0 i))) :
    fm ι {e | ∀ i < n, e (cell (run cell step s0 e i)) = e0 (cell (run cell step s0 e0 i))}
      ≤ (1/2 : ENNReal) ^ n := by
  classical
  let F : Finset ι := (Finset.range n).image (fun i => cell (run cell step s0 e0 i))
  have hsub : {e | ∀ i < n, e (cell (run cell step s0 e i)) = e0 (cell (run cell step s0 e0 i))}
      ⊆ (F : Set ι).pi (fun c => {e0 c}) := by
    intro e he c hc
    simp only [F, Finset.coe_image, Set.mem_image, Finset.coe_range, Set.mem_Iio] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    have h1 := he i hi
    rw [run_congr cell step s0 e e0 n he i hi.le] at h1
    simpa using h1
  refine (measure_mono hsub).trans ?_
  unfold fm
  rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  have : ∀ i ∈ F, (PMF.uniformOfFintype Bool).toMeasure {e0 i} = (1/2 : ENNReal) := by
    intro i _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp
  rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_image_of_injective _ hinj,
    Finset.card_range]

theorem SM_aux {ι S : Type} (cell : S → ι) (step : S → Bool → S) (s0 : S)
    (hinj : ∀ e, Function.Injective (fun i => cell (run cell step s0 e i)))
    (Inv : S → Prop) (h0 : Inv s0) (hI : ∀ s b, Inv s → Inv (step s b))
    (V : S → ℝ) (hV : ∀ s, Inv s → 0 ≤ V s)
    (hs : ∀ s, Inv s → V (step s true) + V (step s false) ≤ 2 * V s) (E : Set (ι → Bool)) :
    ∀ k n e0, (∀ e ∈ E, 1 ≤ V (run cell step s0 e (n + k))) →
      fm ι (E ∩ {e | ∀ i < n, e (cell (run cell step s0 e i)) = e0 (cell (run cell step s0 e0 i))})
        ≤ (1/2 : ENNReal) ^ n * ENNReal.ofReal (V (run cell step s0 e0 n)) := by
  have hInv : ∀ e n, Inv (run cell step s0 e n) := by
    intro e n
    induction n with
    | zero => exact h0
    | succ n ih => exact hI _ _ ih
  intro k
  induction k with
  | zero =>
    intro n e0 hE
    rcases Set.eq_empty_or_nonempty (E ∩ {e | ∀ i < n, e (cell (run cell step s0 e i)) = e0 (cell (run cell step s0 e0 i))}) with h | ⟨e, he, he2⟩
    · rw [h]; simp
    · have h1 := hE e he
      rw [add_zero, run_congr cell step s0 e e0 n he2 n le_rfl] at h1
      calc _ ≤ (1/2 : ENNReal) ^ n := (measure_mono Set.inter_subset_right).trans (cyl cell step s0 e0 n (hinj e0))
        _ = (1/2 : ENNReal) ^ n * 1 := (mul_one _).symm
        _ ≤ _ := by gcongr; simpa using h1
  | succ k ih =>
    intro n e0 hE
    have key : ∀ β : Bool, fm ι ((E ∩ {e | ∀ i < n, e (cell (run cell step s0 e i)) = e0 (cell (run cell step s0 e0 i))}) ∩ {e | e (cell (run cell step s0 e n)) = β})
        ≤ (1/2 : ENNReal) ^ (n+1) * ENNReal.ofReal (V (step (run cell step s0 e0 n) β)) := by
      intro β
      rcases Set.eq_empty_or_nonempty ((E ∩ {e | ∀ i < n, e (cell (run cell step s0 e i)) = e0 (cell (run cell step s0 e0 i))}) ∩ {e | e (cell (run cell step s0 e n)) = β}) with h | ⟨e1, ⟨he, he2⟩, he3⟩
      · rw [h]; simp
      · have h2 := ih (n+1) e1 (by intro e he; have := hE e he; rwa [show n + 1 + k = n + (k+1) by ring])
        have h3 : run cell step s0 e1 (n+1) = step (run cell step s0 e0 n) β := by
          simp only [run]
          rw [show e1 (cell (run cell step s0 e1 n)) = β from he3, run_congr cell step s0 e1 e0 n he2 n le_rfl]
        rw [h3] at h2
        refine (measure_mono ?_).trans h2
        rintro e ⟨⟨h4, h5⟩, h6⟩
        refine ⟨h4, ?_⟩
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h7 | rfl
        · rw [h5 i h7, he2 i h7]
        · exact (show _ = β from h6).trans (show _ = β from he3).symm
    have hcov : (E ∩ {e | ∀ i < n, e (cell (run cell step s0 e i)) = e0 (cell (run cell step s0 e0 i))}) ⊆
      ((E ∩ {e | ∀ i < n, e (cell (run cell step s0 e i)) = e0 (cell (run cell step s0 e0 i))}) ∩ {e | e (cell (run cell step s0 e n)) = true}) ∪
      ((E ∩ {e | ∀ i < n, e (cell (run cell step s0 e i)) = e0 (cell (run cell step s0 e0 i))}) ∩ {e | e (cell (run cell step s0 e n)) = false}) := by
      intro e he
      cases h : e (cell (run cell step s0 e n))
      · right; exact ⟨he, h⟩
      · left; exact ⟨he, h⟩
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ((add_le_add (key true) (key false)).trans ?_))
    have hi := hInv e0 n
    rw [← mul_add, ← ENNReal.ofReal_add (hV _ (hI _ _ hi)) (hV _ (hI _ _ hi)), pow_succ, mul_assoc]
    gcongr
    calc (1/2 : ENNReal) * ENNReal.ofReal (V (step (run cell step s0 e0 n) true) + V (step (run cell step s0 e0 n) false))
        ≤ (1/2 : ENNReal) * ENNReal.ofReal (2 * V (run cell step s0 e0 n)) := by
          gcongr; exact hs _ hi
      _ = _ := by
          rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
          simp [ENNReal.inv_mul_cancel]

/-- supermartingale bound for explorers -/
theorem SM {ι S : Type} (cell : S → ι) (step : S → Bool → S) (s0 : S)
    (hinj : ∀ e, Function.Injective (fun i => cell (run cell step s0 e i)))
    (Inv : S → Prop) (h0 : Inv s0) (hI : ∀ s b, Inv s → Inv (step s b))
    (V : S → ℝ) (hV : ∀ s, Inv s → 0 ≤ V s)
    (hs : ∀ s, Inv s → V (step s true) + V (step s false) ≤ 2 * V s) (E : Set (ι → Bool))
    (hE : ∀ e ∈ E, ∃ n0, ∀ n ≥ n0, 1 ≤ V (run cell step s0 e n)) :
    fm ι E ≤ ENNReal.ofReal (V s0) := by
  have h1 : ∀ k, fm ι {e | ∀ n ≥ k, 1 ≤ V (run cell step s0 e n)} ≤ ENNReal.ofReal (V s0) := by
    intro k
    have := SM_aux cell step s0 hinj Inv h0 hI V hV hs {e | ∀ n ≥ k, 1 ≤ V (run cell step s0 e n)}
      k 0 (fun _ => true) (by intro e he; exact he _ (by omega))
    simpa [run] using this
  have h2 : E ⊆ ⋃ k, {e | ∀ n ≥ k, 1 ≤ V (run cell step s0 e n)} := by
    intro e he
    obtain ⟨k, hk⟩ := hE e he
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  refine (measure_mono h2).trans ?_
  rw [Monotone.measure_iUnion]
  · exact iSup_le h1
  · intro a b hab e he n hn
    exact he n (le_trans hab hn)

theorem CNT {ι S : Type} (cell : S → ι) (step : S → Bool → S) (s0 : S)
    (hinj : ∀ e, Function.Injective (fun i => cell (run cell step s0 e i))) (n : ℕ)
    (W : Finset (Fin n → Bool)) :
    fm ι {e : ι → Bool | (fun i : Fin n => e (cell (run cell step s0 e i))) ∈ W} ≤ W.card * (1/2 : ENNReal) ^ n := by
  have h1 : {e : ι → Bool | (fun i : Fin n => e (cell (run cell step s0 e i))) ∈ W} ⊆
      ⋃ w ∈ W, {e : ι → Bool | (fun i : Fin n => e (cell (run cell step s0 e i))) = w} := by
    intro e he
    simp only [Set.mem_iUnion]
    exact ⟨_, he, rfl⟩
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ ?_
  intro w _
  rcases Set.eq_empty_or_nonempty {e : ι → Bool | (fun i : Fin n => e (cell (run cell step s0 e i))) = w} with h | ⟨e0, he0⟩
  · rw [h]; simp
  · refine (measure_mono ?_).trans (cyl cell step s0 e0 n (hinj e0))
    intro e he i hi
    exact (congrFun (he.trans he0.symm) ⟨i, hi⟩)

theorem transfer {ι S : Type} (cell : S → ι) (step : S → Bool → S) (s0 : S)
    (hinj : ∀ e, Function.Injective (fun i => cell (run cell step s0 e i))) (n : ℕ)
    (E : Set (ℕ → Bool)) (hdep : ∀ ω ω' : ℕ → Bool, (∀ i < n, ω i = ω' i) → ω ∈ E → ω' ∈ E) :
    fairBits E ≤ fm ι {e | (fun i => e (cell (run cell step s0 e i))) ∈ E} := by
  classical
  let ext : (Fin n → Bool) → (ℕ → Bool) := fun w i => if h : i < n then w ⟨i, h⟩ else true
  let W : Finset (Fin n → Bool) := Finset.univ.filter (fun w => ext w ∈ E)
  have hW : ∀ ω : ℕ → Bool, (fun i : Fin n => ω i) ∈ W ↔ ω ∈ E := by
    intro ω
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact hdep _ _ (by intro i hi; simp [ext, hi])
    · exact hdep _ _ (by intro i hi; simp [ext, hi])
  have hr : ∀ (ω : ℕ → Bool) i, run (fun s : ℕ => s) (fun s _ => s + 1) 0 ω i = i := by
    intro ω i
    induction i with
    | zero => rfl
    | succ i ih => simp only [run, ih]
  have h1 : fairBits E ≤ W.card * (1/2 : ENNReal) ^ n := by
    have := CNT (fun s : ℕ => s) (fun s _ => s + 1) 0 (by intro e a b h; simpa [hr] using h) n W
    refine le_trans (measure_mono ?_) this
    intro ω hω
    simp only [hr, Set.mem_setOf_eq]
    exact (hW ω).mpr hω
  have h2 := CNT cell step s0 hinj n Wᶜ
  have h3 : (1 : ENNReal) ≤ fm ι {e | (fun i => e (cell (run cell step s0 e i))) ∈ E} +
      fm ι {e : ι → Bool | (fun i : Fin n => e (cell (run cell step s0 e i))) ∈ Wᶜ} := by
    rw [← measure_univ (μ := fm ι)]
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro e _
    by_cases h : (fun i => e (cell (run cell step s0 e i))) ∈ E
    · left; exact h
    · right
      simp only [Set.mem_setOf_eq, Finset.mem_compl]
      rw [hW (fun i => e (cell (run cell step s0 e i)))]
      exact h
  have h4 : (W.card : ENNReal) * (1/2 : ENNReal) ^ n + (Wᶜ.card : ENNReal) * (1/2 : ENNReal) ^ n = 1 := by
    rw [← add_mul, ← Nat.cast_add, Finset.card_add_card_compl]
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    simp [ENNReal.mul_inv_cancel]
  have h5 : (Wᶜ.card : ENNReal) * (1/2 : ENNReal) ^ n ≠ ⊤ := by
    refine ENNReal.mul_ne_top (by simp) (by simp)
  refine h1.trans ?_
  have h6 := (h4.le.trans h3).trans (add_le_add le_rfl h2)
  exact (ENNReal.add_le_add_iff_right h5).mp h6



def wcell (s : ℤ × (ℤ → ℕ)) : ℤ × ℕ := (s.1, s.2 s.1)
def wstep (s : ℤ × (ℤ → ℕ)) (b : Bool) : ℤ × (ℤ → ℕ) :=
  (s.1 + (if b = true then 1 else -1), Function.update s.2 s.1 (s.2 s.1 + 1))
def wrun (e : ℤ × ℕ → Bool) : ℕ → ℤ × (ℤ → ℕ) := run wcell wstep (0, fun _ => 0) e
def wbit (e : ℤ × ℕ → Bool) (i : ℕ) : Bool := e (wcell (wrun e i))

theorem wrun_succ (e : ℤ × ℕ → Bool) (i : ℕ) : wrun e (i+1) = wstep (wrun e i) (wbit e i) := rfl

theorem wpos (e : ℤ × ℕ → Bool) (i : ℕ) : (wrun e i).1 = position (wbit e) i := by
  induction i with
  | zero => simp [wrun, run, position]
  | succ i ih =>
    rw [wrun_succ, position, Finset.sum_range_succ]
    simp only [wstep, ih]
    rfl

theorem wcnt (e : ℤ × ℕ → Bool) (i : ℕ) (y : ℤ) :
    (wrun e i).2 y = ((Finset.range i).filter fun k => position (wbit e) k = y).card := by
  induction i with
  | zero => simp [wrun, run]
  | succ i ih =>
    rw [wrun_succ, Finset.range_add_one, Finset.filter_insert]
    simp only [wstep, Function.update_apply]
    rw [← wpos e i]
    by_cases h : y = (wrun e i).1
    · subst h
      rw [if_pos rfl, if_pos rfl, Finset.card_insert_of_notMem (by simp), ih]
    · rw [if_neg h, if_neg (fun h' => h h'.symm), ih]

theorem winj (e : ℤ × ℕ → Bool) :
    Function.Injective (fun i => wcell (run wcell wstep (0, fun _ => 0) e i)) := by
  have key : ∀ i j, i < j → wcell (wrun e i) ≠ wcell (wrun e j) := by
    intro i j hij h
    simp only [wcell, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [← h1, wcnt, wcnt] at h2
    have : ((Finset.range i).filter fun k => position (wbit e) k = (wrun e i).1) ⊂
        ((Finset.range j).filter fun k => position (wbit e) k = (wrun e i).1) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i, ?_, ?_⟩
        · simp [hij, wpos]
        · simp
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        exact ⟨by omega, hk.2⟩
    have := Finset.card_lt_card this
    omega
  intro i j h
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (key i j h1)
  · exact h1
  · exact absurd h.symm (key j i h1)

def Tc (f : ℕ → Bool) (l : ℕ) : ℕ := Nat.count (fun i => f i = true) l
def Fc (f : ℕ → Bool) (l : ℕ) : ℕ := Nat.count (fun i => f i = false) l

theorem Tc_succ (f : ℕ → Bool) (l : ℕ) : Tc f (l+1) = Tc f l + if f l = true then 1 else 0 := by
  unfold Tc; rw [Nat.count_succ]
theorem Fc_succ (f : ℕ → Bool) (l : ℕ) : Fc f (l+1) = Fc f l + if f l = false then 1 else 0 := by
  unfold Fc; rw [Nat.count_succ]
theorem Tc_mono (f : ℕ → Bool) : Monotone (Tc f) := Nat.count_monotone _
theorem Fc_mono (f : ℕ → Bool) : Monotone (Fc f) := Nat.count_monotone _
theorem Tc_add_Fc (f : ℕ → Bool) (l : ℕ) : Tc f l + Fc f l = l := by
  induction l with
  | zero => simp [Tc, Fc]
  | succ l ih => rw [Tc_succ, Fc_succ]; cases f l <;> simp <;> omega

theorem wcons (e : ℤ × ℕ → Bool) (t : ℕ) (y : ℤ) :
    (Tc (fun i => e (y, i)) ((wrun e t).2 y) : ℤ) + (if (wrun e t).1 ≤ y ∧ y < 0 then 1 else 0)
      = Fc (fun i => e (y+1, i)) ((wrun e t).2 (y+1)) + (if 0 ≤ y ∧ y < (wrun e t).1 then 1 else 0) := by
  induction t with
  | zero =>
    simp only [wrun, run, Tc, Fc, Nat.count_zero]
    split_ifs <;> first | rfl | omega
  | succ t ih =>
    rw [wrun_succ]
    have hb : wbit e t = e ((wrun e t).1, (wrun e t).2 (wrun e t).1) := rfl
    generalize wrun e t = s at *
    obtain ⟨p, c⟩ := s
    simp only [wstep, Function.update_apply] at *
    by_cases h1 : y = p
    · subst h1
      have hne : ¬ (y + 1 = y) := by omega
      simp only [if_true, hne, if_false, Tc_succ, ← hb]
      cases hh : wbit e t <;> simp only [hh, if_true, if_false, Nat.cast_add, Nat.cast_one, Nat.cast_zero, reduceCtorEq, Bool.false_eq_true] at * <;>
        split_ifs at * <;> omega
    · by_cases h2 : y + 1 = p
      · subst h2
        rw [if_neg h1, if_pos rfl, Fc_succ, ← hb]
        cases hh : wbit e t <;> simp only [hh, if_true, if_false, Nat.cast_add, Nat.cast_one, Nat.cast_zero, reduceCtorEq, Bool.false_eq_true] at * <;>
          split_ifs at * <;> omega
      · rw [if_neg h1, if_neg h2]
        cases hh : wbit e t <;> simp only [hh, if_true, if_false, reduceCtorEq, Bool.false_eq_true] at * <;>
          split_ifs at * <;> omega

noncomputable def kth (f : ℕ → Bool) (k : ℕ) : ℕ := sInf {l | k ≤ Fc f l}
noncomputable def Zf (b : ℕ → ℕ → Bool) (m : ℕ) : ℕ → ℕ
  | 0 => Tc (b 0) m
  | r + 1 => Tc (b (r+1)) (kth (b (r+1)) (Zf b m r))
def side (e : ℤ × ℕ → Bool) (x : ℤ) (σ : Bool) (r i : ℕ) : Bool :=
  if σ = true then e (x + r, i) else !(e (x - r, i))
/-- profile bounded by M -/
def Prof (b : ℕ → ℕ → Bool) (m M : ℕ) : Prop := ∀ r, ∃ l ≤ M, Zf b m r ≤ Fc (b (r+1)) l

theorem Tc_not (f : ℕ → Bool) (l : ℕ) : Tc (fun i => !(f i)) l = Fc f l := by
  unfold Tc Fc; congr 1; ext i; simp
theorem Fc_not (f : ℕ → Bool) (l : ℕ) : Fc (fun i => !(f i)) l = Tc f l := by
  unfold Tc Fc; congr 1; ext i; simp

theorem side_false (e : ℤ × ℕ → Bool) (x : ℤ) (r : ℕ) : side e x false r = fun i => !(e (x - r, i)) := by
  funext i; simp [side]
theorem side_true (e : ℤ × ℕ → Bool) (x : ℤ) (r : ℕ) : side e x true r = fun i => e (x + r, i) := by
  funext i; simp [side]

theorem kth_le {f : ℕ → Bool} {k l : ℕ} (h : k ≤ Fc f l) : kth f k ≤ l := Nat.sInf_le h

theorem walk_prof (e : ℤ × ℕ → Bool) (t : ℕ) (M : ℕ) (σ : Bool)
    (hM : ∀ y, y ≠ (wrun e t).1 → (wrun e t).2 y ≤ M) :
    Prof (side e (wrun e t).1 σ) ((wrun e t).2 (wrun e t).1) M := by
  set x := (wrun e t).1 with hx
  cases σ
  · have key : ∀ r, Zf (side e x false) ((wrun e t).2 x) r ≤ Fc (fun i => e (x - r, i)) ((wrun e t).2 (x - r)) := by
      intro r
      induction r with
      | zero =>
        simp only [Zf, side_false]
        rw [Tc_not]; simp
      | succ r ih =>
        simp only [Zf, side_false]
        rw [Tc_not]
        apply Fc_mono
        apply kth_le
        rw [Fc_not]
        refine ih.trans ?_
        have := wcons e t (x - (r+1:ℕ))
        rw [show x - ((r+1:ℕ):ℤ) + 1 = x - r by push_cast; ring, ← hx] at this
        push_cast at this ⊢
        split_ifs at this <;> omega
    intro r
    refine ⟨(wrun e t).2 (x - (r+1:ℕ)), hM _ (by push_cast; omega), ?_⟩
    simp only [side_false]
    rw [Fc_not]
    refine (key r).trans ?_
    have := wcons e t (x - (r+1:ℕ))
    rw [show x - ((r+1:ℕ):ℤ) + 1 = x - r by push_cast; ring, ← hx] at this
    push_cast at this ⊢
    split_ifs at this <;> omega
  · have key : ∀ r, Zf (side e x true) ((wrun e t).2 x) r ≤ Tc (fun i => e (x + r, i)) ((wrun e t).2 (x + r)) := by
      intro r
      induction r with
      | zero =>
        simp [Zf, side_true]
      | succ r ih =>
        simp only [Zf, side_true]
        apply Tc_mono
        apply kth_le
        refine ih.trans ?_
        have := wcons e t (x + r)
        rw [← hx] at this
        push_cast at this ⊢
        rw [← add_assoc]
        split_ifs at this <;> omega
    intro r
    refine ⟨(wrun e t).2 (x + (r+1:ℕ)), hM _ (by push_cast; omega), ?_⟩
    simp only [side_true]
    refine (key r).trans ?_
    have := wcons e t (x + r)
    rw [← hx] at this
    push_cast at this ⊢
    rw [← add_assoc]
    split_ifs at this <;> omega


noncomputable def SS {ι : Type} (c : ℕ → ι) (e : ι → Bool) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, (if e (c j) = true then (1:ℝ) else -1)

theorem hoef1 {ι : Type} (c : ℕ → ι) (hc : Function.Injective c) (i : ℕ) (θ κ : ℝ) :
    fm ι {e | κ ≤ θ * SS c e i} ≤ ENNReal.ofReal (Real.exp (i * (θ^2/2) - κ)) := by
  let step : ℕ × ℝ → Bool → ℕ × ℝ := fun s b => (s.1 + 1, if s.1 < i then s.2 + (if b = true then 1 else -1) else s.2)
  have hr1 : ∀ e n, (run (fun s : ℕ × ℝ => c s.1) step (0,0) e n) = (n, SS c e (min n i)) := by
    intro e n
    induction n with
    | zero => simp [run, SS]
    | succ n ih =>
      simp only [run, ih, step]
      by_cases h : n < i
      · rw [if_pos h, min_eq_left h.le, min_eq_left (by omega), SS, SS, Finset.sum_range_succ]
      · rw [if_neg h, min_eq_right (by omega), min_eq_right (by omega)]
  have := SM (fun s : ℕ × ℝ => c s.1) step (0,0) (by
      intro e a b h; simp only [hr1] at h; exact hc h) (fun _ => True) trivial (fun _ _ _ => trivial)
      (fun s => Real.exp (θ * s.2 - κ + ((i - s.1 : ℕ):ℝ) * (θ^2/2))) (fun _ _ => (Real.exp_pos _).le)
      (by
        rintro ⟨j, x⟩ _
        simp only [step]
        by_cases h : j < i
        · simp only [if_pos h, if_true, Bool.false_eq_true, if_false]
          have h1 := Real.cosh_le_exp_half_sq θ
          rw [Real.cosh_eq] at h1
          have h2 : ((i - j : ℕ):ℝ) = ((i - (j+1) : ℕ):ℝ) + 1 := by
            have : i - j = i - (j+1) + 1 := by omega
            rw [this]; push_cast; ring
          rw [h2]
          have e1 : θ * (x + 1) - κ + ((i - (j+1) : ℕ):ℝ) * (θ^2/2) = (θ * x - κ + ((i - (j+1) : ℕ):ℝ) * (θ^2/2)) + θ := by ring
          have e2 : θ * (x + -1) - κ + ((i - (j+1) : ℕ):ℝ) * (θ^2/2) = (θ * x - κ + ((i - (j+1) : ℕ):ℝ) * (θ^2/2)) + -θ := by ring
          have e3 : θ * x - κ + (((i - (j+1) : ℕ):ℝ) + 1) * (θ^2/2) = (θ * x - κ + ((i - (j+1) : ℕ):ℝ) * (θ^2/2)) + θ^2/2 := by ring
          rw [e1, e2, e3]
          generalize θ * x - κ + ((i - (j+1) : ℕ):ℝ) * (θ^2/2) = B
          rw [Real.exp_add, Real.exp_add, Real.exp_add]
          nlinarith [Real.exp_pos B]
        · simp only [if_neg h]
          rw [show i - (j+1) = i - j by omega]
          linarith)
      {e | κ ≤ θ * SS c e i} (by
        intro e he
        refine ⟨i, fun n hn => ?_⟩
        simp only [hr1, min_eq_right hn]
        rw [Real.one_le_exp_iff]
        have : (0:ℝ) ≤ ((i - n : ℕ):ℝ) * (θ^2/2) := by positivity
        have h : κ ≤ θ * SS c e i := he
        linarith)
  refine this.trans (le_of_eq ?_)
  congr 2
  simp; ring

theorem hoef {ι : Type} (c : ℕ → ι) (hc : Function.Injective c) (i : ℕ) (J : ℝ) (hJ : 0 ≤ J) :
    fm ι {e | J * √i < |SS c e i|} ≤ ENNReal.ofReal (2 * Real.exp (- (J^2/2))) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [SS]
  have hq : 0 < √(i:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hi)
  have hq2 : √(i:ℝ) ^ 2 = i := Real.sq_sqrt (by positivity)
  have h1 := hoef1 c hc i (J / √i) (J^2)
  have h2 := hoef1 c hc i (-(J / √i)) (J^2)
  have e1 : (i:ℝ) * ((J / √i)^2/2) - J^2 = -(J^2/2) := by
    rw [div_pow, hq2]; field_simp; ring
  rw [e1] at h1
  rw [neg_sq, e1] at h2
  have hsub : {e | J * √i < |SS c e i|} ⊆ {e | J^2 ≤ (J / √i) * SS c e i} ∪ {e | J^2 ≤ (-(J / √i)) * SS c e i} := by
    intro e he
    have he' : J * √i < |SS c e i| := he
    have e3 : (J / √i) * (J * √i) = J^2 := by field_simp
    have hp : 0 ≤ J / √i := by positivity
    rcases le_total 0 (SS c e i) with h | h
    · left
      rw [abs_of_nonneg h] at he'
      show J^2 ≤ _
      rw [← e3]; exact mul_le_mul_of_nonneg_left he'.le hp
    · right
      rw [abs_of_nonpos h] at he'
      show J^2 ≤ _
      rw [← e3, neg_mul_comm]; exact mul_le_mul_of_nonneg_left he'.le hp
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

theorem SS_Tc (f : ℕ → Bool) (i : ℕ) : SS (fun j => j) f i = 2 * (Tc f i : ℝ) - i := by
  induction i with
  | zero => simp [SS, Tc]
  | succ i ih =>
    rw [SS, Finset.sum_range_succ, ← SS, ih, Tc_succ]
    cases f i <;> simp <;> ring


def dd (σ β : Bool) : Bool := if σ = true then β else !β
def cc (x : ℤ) (σ : Bool) (r i : ℕ) : ℤ × ℕ := (if σ = true then x + r else x - r, i)
theorem side_eq (e : ℤ × ℕ → Bool) (x : ℤ) (σ : Bool) (r i : ℕ) : side e x σ r i = dd σ (e (cc x σ r i)) := by
  cases σ <;> simp [side, dd, cc]
theorem cc_inj {x : ℤ} {σ : Bool} {r i r' i' : ℕ} (h : cc x σ r i = cc x σ r' i') : r = r' ∧ i = i' := by
  cases σ <;> simp [cc] at h <;> exact ⟨by omega, h.2⟩
theorem dd_sum (σ : Bool) (g : Bool → ℝ) : g (dd σ true) + g (dd σ false) = g true + g false := by
  cases σ <;> simp [dd, add_comm]

theorem kth_zero (f : ℕ → Bool) : kth f 0 = 0 := by
  have : kth f 0 ≤ 0 := kth_le (by omega)
  omega
theorem kth_hit {f : ℕ → Bool} {k i : ℕ} (h1 : Fc f i + 1 = k) (h2 : f i = false) : kth f k = i + 1 := by
  have h3 : Fc f (i+1) = k := by rw [Fc_succ, h2]; simpa using h1
  apply le_antisymm (kth_le h3.ge)
  by_contra hlt
  have hlt' : kth f k ≤ i := by omega
  have h4 : k ≤ Fc f (kth f k) := Nat.sInf_mem (s := {l | k ≤ Fc f l}) ⟨i+1, h3.ge⟩
  have := Fc_mono f hlt'
  omega

theorem lex_inj {S : Type} (cr ci : S → ℕ) (u : ℕ → S)
    (h : ∀ n, cr (u n) < cr (u (n+1)) ∨ (cr (u n) = cr (u (n+1)) ∧ ci (u n) < ci (u (n+1)))) :
    ∀ n m, cr (u n) = cr (u m) → ci (u n) = ci (u m) → n = m := by
  have hm : StrictMono (fun n => toLex (cr (u n), ci (u n))) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [Prod.Lex.toLex_lt_toLex]
    exact h n
  intro n m h1 h2
  apply hm.injective
  simp only [h1, h2]

structure ES where
  (r i Z Z' f o o' : ℕ)

def estep (m0 s R : ℕ) (q : ES) (β : Bool) : ES :=
  if q.r = 0 then
    (if m0 + s ≤ q.i + 1 then
      ⟨1, 0, q.o + (if β = true ∧ q.i < m0 then 1 else 0), q.o' + (if β = true then 1 else 0), 0, 0, 0⟩
     else ⟨0, q.i + 1, 0, 0, 0, q.o + (if β = true ∧ q.i < m0 then 1 else 0), q.o' + (if β = true then 1 else 0)⟩)
  else if R < q.r ∨ q.Z' ≤ q.f then ⟨q.r, q.i+1, q.Z, q.Z', q.f, q.o, q.o'⟩
  else if β = true then ⟨q.r, q.i+1, q.Z, q.Z', q.f, if q.f < q.Z then q.o + 1 else q.o, q.o' + 1⟩
  else if q.f + 1 = q.Z' then ⟨q.r+1, 0, q.o, q.o', 0, 0, 0⟩
  else ⟨q.r, q.i+1, q.Z, q.Z', q.f+1, q.o, q.o'⟩

noncomputable def EV (m0 s : ℕ) (A : ℕ → ℝ) (c : ℝ) (q : ES) : ℝ :=
  if q.r = 0 then ((1 + A 1)/2)^(m0 + s - max q.i m0) * (A 1)^(q.o' - q.o) * c
  else (A q.r)^(q.Z' - max q.f q.Z) * (A (q.r+1))^(q.o' - q.o) * c

def EI (m0 s R : ℕ) (q : ES) : Prop :=
  q.o ≤ q.o' ∧ q.r ≤ R + 1 ∧ (q.r = 0 → q.i < m0 + s) ∧ (q.r ≠ 0 → q.Z ≤ q.Z' ∧ q.f ≤ q.Z')

theorem EI_step (m0 s R : ℕ) (q : ES) (β : Bool) (h : EI m0 s R q) : EI m0 s R (estep m0 s R q β) := by
  obtain ⟨r, i, Z, Z', f, o, o'⟩ := q
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  unfold estep
  simp only
  cases β <;> simp only [if_true, Bool.false_eq_true, if_false, true_and, false_and] <;> split_ifs <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> (try intro _) <;> omega

theorem EV_step (m0 s R : ℕ) (A : ℕ → ℝ) (c : ℝ) (hA : ∀ r, r ≤ R + 2 → 0 < A r)
    (hA2 : ∀ r, 1 ≤ r → r ≤ R → A (r+1) + 1 / A r = 2)
    (q : ES) (h : EI m0 s R q) :
    EV m0 s A c (estep m0 s R q true) + EV m0 s A c (estep m0 s R q false) ≤ 2 * EV m0 s A c q := by
  obtain ⟨r, i, Z, Z', f, o, o'⟩ := q
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  apply le_of_eq
  by_cases hr : r = 0
  · subst hr
    have h3 := h3 rfl
    by_cases hi : m0 + s ≤ i + 1
    · simp only [estep, EV, if_true, if_pos hi, Bool.false_eq_true, false_and, if_false, true_and, add_zero, one_ne_zero, Nat.zero_max, Nat.sub_self, pow_zero, mul_one]
      by_cases him : i < m0
      · simp only [if_pos him, show m0 + s - max i m0 = 0 by omega, pow_zero, show o' + 1 - (o+1) = o' - o by omega]; ring
      · simp only [if_neg him, show m0 + s - max i m0 = 1 by omega, pow_one, show o' + 1 - (o+0) = o' - o + 1 by omega, pow_succ]; ring
    · simp only [estep, EV, if_true, if_neg hi, Bool.false_eq_true, false_and, if_false, true_and, add_zero]
      by_cases him : i < m0
      · simp only [if_pos him, show m0 + s - max (i+1) m0 = m0 + s - max i m0 by omega, show o' + 1 - (o+1) = o' - o by omega]; ring
      · simp only [if_neg him, show m0 + s - max i m0 = m0 + s - max (i+1) m0 + 1 by omega, show o' + 1 - (o+0) = o' - o + 1 by omega, pow_succ]; ring
  · have h4 := h4 hr
    by_cases hd : R < r ∨ Z' ≤ f
    · simp only [estep, EV, if_neg hr, if_pos hd]; ring
    · push Not at hd
      have hp := hA r (by omega)
      have hrec := hA2 r (by omega) (by omega)
      simp only [estep, EV, if_neg hr, if_neg (show ¬ (R < r ∨ Z' ≤ f) by omega), if_true, Bool.false_eq_true, if_false]
      by_cases hfZ : f < Z
      · simp only [if_pos hfZ, show o' + 1 - (o+1) = o' - o by omega]
        by_cases he : f + 1 = Z'
        · simp only [if_pos he, show r + 1 ≠ 0 by omega, if_false, Nat.zero_max, Nat.sub_self, pow_zero, mul_one, show Z' - max f Z = 0 by omega]
          ring
        · simp only [if_neg he, if_neg hr, show Z' - max (f+1) Z = Z' - max f Z by omega]
          ring
      · simp only [if_neg hfZ, show o' + 1 - o = o' - o + 1 by omega]
        have e2 : Z' - max f Z = Z' - max (f+1) Z + 1 := by omega
        have e3 : A (r+1) = 2 - 1 / A r := by linarith
        have e4 : A r * A (r+1) = 2 * A r - 1 := by rw [e3]; field_simp
        by_cases he : f + 1 = Z'
        · simp only [if_pos he, show r + 1 ≠ 0 by omega, if_false, Nat.zero_max, Nat.sub_self, pow_zero, mul_one, show Z' - max f Z = 1 by omega, pow_one, pow_succ]
          linear_combination (A (r+1))^(o'-o) * c * e4
        · simp only [if_neg he, if_neg hr]
          rw [e2, pow_succ, pow_succ]
          linear_combination (A r)^(Z' - max (f+1) Z) * (A (r+1))^(o'-o) * c * e4

theorem estep_lex (m0 s R : ℕ) (q : ES) (β : Bool) : q.r < (estep m0 s R q β).r ∨
    (q.r = (estep m0 s R q β).r ∧ q.i < (estep m0 s R q β).i) := by
  obtain ⟨r, i, Z, Z', f, o, o'⟩ := q
  unfold estep
  simp only
  cases β <;> simp only [if_true, Bool.false_eq_true, if_false] <;> split_ifs <;> simp <;> assumption

theorem Zf_mono (b : ℕ → ℕ → Bool) {m m' M : ℕ} (h : m ≤ m') (hP : Prof b m' M) : ∀ r, Zf b m r ≤ Zf b m' r := by
  intro r
  induction r with
  | zero => exact Tc_mono _ h
  | succ r ih =>
    apply Tc_mono
    apply kth_le
    obtain ⟨l, _, hl⟩ := hP r
    exact ih.trans (Nat.sInf_mem (s := {l | Zf b m' r ≤ Fc (b (r+1)) l}) ⟨l, hl⟩)

theorem E_reach (m0 s R : ℕ) (hms : 1 ≤ m0 + s) (x : ℤ) (σ : Bool) (e : ℤ × ℕ → Bool) (M : ℕ)
    (hP : Prof (side e x σ) (m0+s) M) :
    ∀ r, r ≤ R → ∃ n, run (fun q : ES => cc x σ q.r q.i) (fun q β => estep m0 s R q (dd σ β)) ⟨0,0,0,0,0,0,0⟩ e n
        = ⟨r+1, 0, Zf (side e x σ) m0 r, Zf (side e x σ) (m0+s) r, 0, 0, 0⟩ ∨
        (run (fun q : ES => cc x σ q.r q.i) (fun q β => estep m0 s R q (dd σ β)) ⟨0,0,0,0,0,0,0⟩ e n = ⟨(run (fun q : ES => cc x σ q.r q.i) (fun q β => estep m0 s R q (dd σ β)) ⟨0,0,0,0,0,0,0⟩ e n).r, 0, 0, 0, 0, 0, 0⟩ ∧ 1 ≤ (run (fun q : ES => cc x σ q.r q.i) (fun q β => estep m0 s R q (dd σ β)) ⟨0,0,0,0,0,0,0⟩ e n).r) := by
  set u := run (fun q : ES => cc x σ q.r q.i) (fun q β => estep m0 s R q (dd σ β)) ⟨0,0,0,0,0,0,0⟩ e with hu
  have hus : ∀ n, u (n+1) = estep m0 s R (u n) (side e x σ (u n).r (u n).i) := by
    intro n; rw [side_eq]; rfl
  set b := side e x σ with hb
  intro r
  induction r with
  | zero =>
    intro _
    have h1 : ∀ i, i < m0 + s → u i = ⟨0, i, 0, 0, 0, Tc (b 0) (min i m0), Tc (b 0) i⟩ := by
      intro i
      induction i with
      | zero => intro _; simp [hu, run, Tc]
      | succ i ih =>
        intro hi
        rw [hus, ih (by omega)]
        simp only [estep, if_true, if_neg (show ¬ (m0 + s ≤ i + 1) by omega), Tc_succ]
        by_cases him : i < m0
        · simp only [him, and_true, min_eq_left (show i ≤ m0 by omega), min_eq_left (show i + 1 ≤ m0 by omega), Tc_succ]
        · simp only [him, and_false, if_false, min_eq_right (show m0 ≤ i by omega), min_eq_right (show m0 ≤ i+1 by omega), add_zero]
    refine ⟨m0 + s - 1 + 1, Or.inl ?_⟩
    rw [hus, h1 _ (by omega)]
    simp only [estep, if_true, if_pos (show (m0 + s ≤ m0 + s - 1 + 1) by omega), Zf]
    have e1 : Tc (b 0) (m0 + s) = Tc (b 0) (m0+s-1) + if b 0 (m0+s-1) = true then 1 else 0 := by
      rw [← Tc_succ]; congr 1; omega
    rw [e1]
    by_cases him : m0 + s - 1 < m0
    · have : m0 + s = m0 := by omega
      simp only [him, and_true, min_eq_left (show m0+s-1 ≤ m0 by omega)]
      rw [← e1, this]
    · simp only [him, and_false, if_false, min_eq_right (show m0 ≤ m0 + s - 1 by omega), add_zero]
  | succ r ih =>
    intro hr
    obtain ⟨n, h1 | h1⟩ := ih (by omega)
    swap
    · exact ⟨n, Or.inr h1⟩
    set Z := Zf b m0 r with hZ
    set Z' := Zf b (m0+s) r with hZ'
    have hZZ : Z ≤ Z' := Zf_mono b (by omega) hP r
    rcases Nat.eq_zero_or_pos Z' with h0 | hpos
    · refine ⟨n, Or.inr ⟨?_, ?_⟩⟩
      · rw [h1]; simp only [h0, show Z = 0 by omega]
      · rw [h1]; simp
    set f := b (r+1) with hf
    obtain ⟨l0, _, hl0⟩ := hP r
    have hk : Z' ≤ Fc f (kth f Z') := Nat.sInf_mem (s := {l | Z' ≤ Fc f l}) ⟨l0, hl0⟩
    have h2 : ∀ i, Fc f i < Z' → ∃ o, u (n+i) = ⟨r+1, i, Z, Z', Fc f i, o, Tc f i⟩ ∧
        (Fc f i < Z → o = Tc f i) ∧ (Z ≤ Fc f i → o = Tc f (kth f Z)) := by
      intro i
      induction i with
      | zero =>
        intro _
        refine ⟨0, by simpa [Fc, Tc] using h1, by simp [Tc], ?_⟩
        intro h
        have : Z = 0 := by simpa [Fc] using h
        rw [this, kth_zero]; simp [Tc]
      | succ i ih2 =>
        intro hi
        have hi0 : Fc f i < Z' := lt_of_le_of_lt (Fc_mono f (Nat.le_succ i)) hi
        obtain ⟨o, h3, h4, h5⟩ := ih2 hi0
        rw [← add_assoc, hus, h3]
        simp only [← hf]
        cases hfi : f i
        · rw [Fc_succ, hfi] at hi
          simp only [if_true] at hi
          refine ⟨o, ?_, ?_, ?_⟩
          · simp only [estep, if_neg (show ¬ (r + 1 = 0) by omega), if_neg (show ¬ (R < r+1 ∨ Z' ≤ Fc f i) by omega), Bool.false_eq_true, if_false, if_neg (show ¬ (Fc f i + 1 = Z') by omega), Fc_succ, Tc_succ, hfi, if_true, add_zero]
          · intro h; rw [Fc_succ] at h; rw [Tc_succ, hfi]; simpa using h4 (by omega)
          · intro h; rw [Fc_succ, hfi] at h
            simp only [if_true] at h
            by_cases h6 : Z ≤ Fc f i
            · exact h5 h6
            · rw [kth_hit (show Fc f i + 1 = Z by omega) hfi, Tc_succ, hfi]; simpa using h4 (by omega)
        · refine ⟨if Fc f i < Z then o + 1 else o, ?_, ?_, ?_⟩
          · simp only [estep, if_neg (show ¬ (r + 1 = 0) by omega), if_neg (show ¬ (R < r+1 ∨ Z' ≤ Fc f i) by omega), Bool.true_eq_false, if_false, Fc_succ, Tc_succ, hfi, if_true, add_zero]
          · intro h; rw [Fc_succ, hfi] at h
            simp only [Bool.true_eq_false, if_false, add_zero] at h
            rw [if_pos h, Tc_succ, hfi, h4 h]; simp
          · intro h; rw [Fc_succ, hfi] at h
            simp only [Bool.true_eq_false, if_false, add_zero] at h
            rw [if_neg (by omega)]; exact h5 h
    have hkpos : 0 < kth f Z' := by
      rcases Nat.eq_zero_or_pos (kth f Z') with h | h
      · rw [h] at hk; simp [Fc] at hk; omega
      · exact h
    obtain ⟨i, hi⟩ : ∃ i, kth f Z' = i + 1 := ⟨kth f Z' - 1, by omega⟩
    have h6 : Fc f i < Z' := by
      by_contra h
      have := kth_le (f := f) (k := Z') (l := i) (by omega)
      omega
    have h7 : f i = false ∧ Fc f i + 1 = Z' := by
      rw [hi, Fc_succ] at hk
      cases hfi : f i
      · rw [hfi] at hk; simp at hk; exact ⟨rfl, by omega⟩
      · rw [hfi] at hk; simp at hk; omega
    obtain ⟨o, h3, h4, h5⟩ := h2 i h6
    refine ⟨n + i + 1, Or.inl ?_⟩
    rw [hus, h3]
    simp only [← hf, h7.1]
    simp only [estep, if_neg (show ¬ (r + 1 = 0) by omega), if_neg (show ¬ (R < r+1 ∨ Z' ≤ Fc f i) by omega), Bool.false_eq_true, if_false, if_pos h7.2, Zf]
    rw [← hZ, ← hZ', ← hf, hi, Tc_succ, h7.1]
    simp only [Bool.false_eq_true, if_false, add_zero]
    have : o = Tc f (kth f Z) := by
      by_cases h8 : Z ≤ Fc f i
      · exact h5 h8
      · rw [kth_hit (show Fc f i + 1 = Z by omega) h7.1, Tc_succ, h7.1]; simpa using h4 (by omega)
    rw [this]

theorem E_bound (m0 s R : ℕ) (hms : 1 ≤ m0 + s) (x : ℤ) (σ : Bool) (M y : ℕ) (A : ℕ → ℝ)
    (hA : ∀ r, r ≤ R + 2 → 0 < A r) (hA1 : ∀ r, r ≤ R + 2 → A r ≤ 1)
    (hA2 : ∀ r, 1 ≤ r → r ≤ R → A (r+1) + 1 / A r = 2) :
    fm (ℤ × ℕ) {e | Prof (side e x σ) (m0+s) M ∧ Zf (side e x σ) (m0+s) R ≤ Zf (side e x σ) m0 R + y}
      ≤ ENNReal.ofReal (((1 + A 1)/2)^s * (1 / (A (R+1))^y)) := by
  have hp := hA (R+1) (by omega)
  have hc : 1 ≤ 1 / (A (R+1))^y := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_one₀ hp.le (hA1 _ (by omega))
  have := SM (fun q : ES => cc x σ q.r q.i) (fun q β => estep m0 s R q (dd σ β)) ⟨0,0,0,0,0,0,0⟩
    (by
      intro e n m h
      obtain ⟨h1, h2⟩ := cc_inj h
      exact lex_inj ES.r ES.i _ (fun n => estep_lex _ _ _ _ _) n m h1 h2)
    (EI m0 s R) ⟨le_rfl, by simp, by intro _; show 0 < m0 + s; omega, by simp⟩
    (fun q β h => EI_step _ _ _ _ _ h) (EV m0 s A (1 / (A (R+1))^y))
    (by
      intro q hq
      have h1 := hA 1 (by omega)
      unfold EV
      split_ifs
      · positivity
      · have h2 := hA q.r (by have := hq.2.1; omega)
        have h3 := hA (q.r+1) (by have := hq.2.1; omega)
        positivity)
    (by
      intro q hq
      rw [dd_sum σ (fun β => EV m0 s A (1 / (A (R+1))^y) (estep m0 s R q β))]
      exact EV_step m0 s R A _ hA hA2 q hq)
    {e | Prof (side e x σ) (m0+s) M ∧ Zf (side e x σ) (m0+s) R ≤ Zf (side e x σ) m0 R + y}
    (by
      rintro e ⟨hP, hy⟩
      obtain ⟨n0, h⟩ := E_reach m0 s R hms x σ e M hP R le_rfl
      refine ⟨n0, ?_⟩
      rcases h with h | ⟨h, h'⟩
      · have hf : ∀ k, run (fun q : ES => cc x σ q.r q.i) (fun q β => estep m0 s R q (dd σ β)) ⟨0,0,0,0,0,0,0⟩ e (n0 + k)
          = ⟨R+1, k, Zf (side e x σ) m0 R, Zf (side e x σ) (m0+s) R, 0, 0, 0⟩ := by
          intro k
          induction k with
          | zero => exact h
          | succ k ih => rw [← add_assoc, run, ih]; simp [estep]
        intro n hn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [hf]
        simp only [EV, if_neg (show ¬ (R + 1 = 0) by omega), Nat.zero_max, Nat.sub_self, pow_zero, mul_one]
        rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
        exact pow_le_pow_of_le_one hp.le (hA1 _ (by omega)) (by omega)
      · generalize hq : (run (fun q : ES => cc x σ q.r q.i) (fun q β => estep m0 s R q (dd σ β)) ⟨0,0,0,0,0,0,0⟩ e n0).r = ρ at h h'
        have hf : ∀ k, run (fun q : ES => cc x σ q.r q.i) (fun q β => estep m0 s R q (dd σ β)) ⟨0,0,0,0,0,0,0⟩ e (n0 + k)
          = ⟨ρ, k, 0, 0, 0, 0, 0⟩ := by
          intro k
          induction k with
          | zero => exact h
          | succ k ih => rw [← add_assoc, run, ih]; simp [estep, show ρ ≠ 0 by omega]
        intro n hn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [hf]
        simp only [EV, if_neg (show ¬ (ρ = 0) by omega), Nat.zero_max, Nat.sub_self, pow_zero, one_mul]
        exact hc)
  refine this.trans (le_of_eq ?_)
  congr 1
  simp [EV]


structure DS where
  (ph r i Z f o t z2 : ℕ)

structure DP where
  (m0 W T : ℕ) (h : ℝ) (Bd : ℕ → ℝ) (v : ℕ → ℝ → ℝ) (C0 : ℝ)

def Close (P : DP) (o : ℕ) : Prop := P.m0 ≤ 2 * o + P.W ∧ 2 * o ≤ P.m0 + P.W

noncomputable def DM (q : DS) : ℝ := (q.Z:ℝ) - q.f + q.o
def dfail (P : DP) : DS := ⟨3, 0, P.m0, 0, 0, 0, 0, 0⟩
def dsucc (P : DP) : DS := ⟨3, 0, P.m0, 1, 0, 0, 0, 0⟩
def dfin (P : DP) (ph z2 : ℕ) : DS := if ph = 1 then ⟨2, 1, 0, z2, 0, 0, 0, 0⟩ else dsucc P

open Classical in
noncomputable def dcore (P : DP) (q : DS) (β : Bool) : DS :=
  if P.Bd (q.t+1) < DM q + (if β = true then 1 else -1) then dfail P
  else if DM q + (if β = true then 1 else -1) ≤ P.h ∨ q.t + 1 = P.T then dfin P q.ph q.z2
  else if β = true then ⟨q.ph, q.r, q.i+1, q.Z, q.f, q.o+1, q.t+1, q.z2⟩
  else if q.f + 1 = q.Z then ⟨q.ph, q.r+1, 0, q.o, 0, 0, q.t+1, q.z2⟩
  else ⟨q.ph, q.r, q.i+1, q.Z, q.f+1, q.o, q.t+1, q.z2⟩

open Classical in
noncomputable def dstep (P : DP) (q : DS) (β : Bool) : DS :=
  if q.ph = 0 then
    (if P.m0 ≤ q.i + 1 then
      (if Close P (q.o + if β = true then 1 else 0) ∧ Close P (P.m0 - (q.o + if β = true then 1 else 0)) then
        ⟨1, 1, 0, q.o + (if β = true then 1 else 0), 0, 0, 0, P.m0 - (q.o + if β = true then 1 else 0)⟩ else dfail P)
     else ⟨0, 0, q.i+1, 0, 0, q.o + (if β = true then 1 else 0), 0, 0⟩)
  else if q.ph = 1 ∨ q.ph = 2 then dcore P q β
  else ⟨3, 0, q.i+1, q.Z, 0, 0, 0, 0⟩

def dcell (x : ℤ) (q : DS) : ℤ × ℕ := if q.ph = 1 then cc x true q.r q.i else if q.ph = 2 then cc x false q.r q.i else (x, q.i)
def dbit (q : DS) (β : Bool) : Bool := if q.ph = 2 then dd false β else β

noncomputable def DV (P : DP) (q : DS) : ℝ :=
  if q.ph = 0 then P.C0 * P.C0 else if q.ph = 1 then P.C0 * P.v q.t (DM q) else if q.ph = 2 then P.v q.t (DM q)
  else q.Z

def DI (P : DP) (q : DS) : Prop :=
  q.ph ≤ 3 ∧ (q.ph = 0 → q.r = 0 ∧ q.i < P.m0) ∧
  (q.ph = 1 ∨ q.ph = 2 → 1 ≤ q.r ∧ q.t < P.T ∧ P.h < DM q ∧ DM q ≤ P.Bd q.t) ∧ (q.ph = 1 → Close P q.z2) ∧
  (q.ph = 3 → q.r = 0 ∧ P.m0 ≤ q.i)

structure DOK (P : DP) : Prop where
  m0pos : 1 ≤ P.m0
  hh : 0 ≤ P.h
  Tpos : 0 < P.T
  C0nn : 0 ≤ P.C0
  hcl : ∀ o : ℕ, Close P o → P.h < o ∧ (o:ℝ) ≤ P.Bd 0 ∧ P.v 0 o ≤ P.C0
  hnn : ∀ t (M : ℝ), t ≤ P.T → -1 ≤ M → M ≤ P.Bd t + 1 → 0 ≤ P.v t M
  hmono : ∀ t, P.Bd t ≤ P.Bd (t+1)
  hv1 : ∀ t (M : ℝ), M ≤ P.Bd t → (M ≤ P.h ∨ t = P.T) → t ≤ P.T → -1 ≤ M → 1 ≤ P.v t M
  hvs : ∀ t (M : ℝ), t < P.T → P.h < M → M ≤ P.Bd t → P.v (t+1) (M+1) + P.v (t+1) (M-1) ≤ 2 * P.v t M

theorem DI_core (P : DP) (ok : DOK P) (q : DS) (β : Bool) (h : DI P q) (hp : q.ph = 1 ∨ q.ph = 2) :
    DI P (dcore P q β) ∧ DV P (dcore P q β) ≤ (if q.ph = 1 then P.C0 else 1) * P.v (q.t+1) (DM q + (if β = true then 1 else -1)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h31, h32, h33, h34⟩ := h3 hp
  have hC := ok.C0nn
  have hK : (0:ℝ) ≤ (if q.ph = 1 then P.C0 else 1) := by split_ifs <;> positivity
  have hle : DM q + (if β = true then 1 else -1) ≤ P.Bd (q.t+1) + 1 := by
    have := ok.hmono q.t
    split_ifs <;> linarith
  have hvn := ok.hnn _ _ (show q.t+1 ≤ P.T by omega) (by have := ok.hh; split_ifs <;> linarith) hle
  have hKe1 : q.ph = 1 → (if q.ph = 1 then P.C0 else 1) = P.C0 := fun h => if_pos h
  have hKe2 : q.ph = 2 → (if q.ph = 1 then P.C0 else 1) = 1 := fun h => if_neg (by omega)
  generalize (if q.ph = 1 then P.C0 else 1) = K at *
  unfold dcore
  by_cases c1 : P.Bd (q.t+1) < DM q + (if β = true then 1 else -1)
  · rw [if_pos c1]
    refine ⟨?_, ?_⟩
    · simp [DI, dfail]
    · have : DV P (dfail P) = 0 := by simp [DV, dfail]
      rw [this]; exact mul_nonneg hK hvn
  rw [if_neg c1]
  by_cases c2 : DM q + (if β = true then 1 else -1) ≤ P.h ∨ q.t + 1 = P.T
  · rw [if_pos c2]
    have hv := ok.hv1 _ _ (not_lt.mp c1) c2 (by omega) (by have := ok.hh; split_ifs <;> linarith)
    rcases hp with hp | hp
    · have hcl := ok.hcl _ (h4 hp)
      rw [hKe1 hp]
      have e : dfin P q.ph q.z2 = ⟨2, 1, 0, q.z2, 0, 0, 0, 0⟩ := by simp [dfin, hp]
      have hM : DM ⟨2, 1, 0, q.z2, 0, 0, 0, 0⟩ = q.z2 := by simp [DM]
      rw [e]
      refine ⟨⟨by simp, by simp, ?_, by simp, by simp⟩, ?_⟩
      · intro _; rw [hM]; exact ⟨le_rfl, ok.Tpos, hcl.1, hcl.2.1⟩
      · have : DV P ⟨2, 1, 0, q.z2, 0, 0, 0, 0⟩ = P.v 0 q.z2 := by unfold DV; rw [hM]; simp
        rw [this]
        calc P.v 0 q.z2 ≤ P.C0 := hcl.2.2
          _ = P.C0 * 1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hv hC
    · rw [hKe2 hp]
      have e : dfin P q.ph q.z2 = dsucc P := by simp [dfin, hp]
      rw [e]
      refine ⟨by simp [DI, dsucc], ?_⟩
      have : DV P (dsucc P) = 1 := by simp [DV, dsucc]
      rw [this]; linarith
  rw [if_neg c2]
  push Not at c1 c2
  by_cases c3 : β = true
  · have hM : DM ⟨q.ph, q.r, q.i+1, q.Z, q.f, q.o+1, q.t+1, q.z2⟩ = DM q + 1 := by simp only [DM]; push_cast; ring
    rw [if_pos c3] at c1 c2 ⊢
    rw [if_pos c3]
    refine ⟨⟨h1, fun h => by simp only at h; omega, fun _ => ⟨h31, by simp only; omega, by rw [hM]; exact c2.1, by rw [hM]; exact c1⟩, h4, fun h => by simp only at h; omega⟩, ?_⟩
    unfold DV; rw [hM]; simp only
    rcases hp with hp | hp
    · rw [hKe1 hp]; simp [hp]
    · rw [hKe2 hp]; simp [hp]
  rw [if_neg c3] at c1 c2 ⊢
  rw [if_neg c3]
  by_cases c4 : q.f + 1 = q.Z
  · have hM : DM ⟨q.ph, q.r+1, 0, q.o, 0, 0, q.t+1, q.z2⟩ = DM q + -1 := by simp only [DM]; rw [← c4]; push_cast; ring
    rw [if_pos c4]
    refine ⟨⟨h1, fun h => by simp only at h; omega, fun _ => ⟨by simp only; omega, by simp only; omega, by rw [hM]; exact c2.1, by rw [hM]; exact c1⟩, h4, fun h => by simp only at h; omega⟩, ?_⟩
    unfold DV; rw [hM]; simp only
    rcases hp with hp | hp
    · rw [hKe1 hp]; simp [hp]
    · rw [hKe2 hp]; simp [hp]
  · have hM : DM ⟨q.ph, q.r, q.i+1, q.Z, q.f+1, q.o, q.t+1, q.z2⟩ = DM q + -1 := by simp only [DM]; push_cast; ring
    rw [if_neg c4]
    refine ⟨⟨h1, fun h => by simp only at h; omega, fun _ => ⟨h31, by simp only; omega, by rw [hM]; exact c2.1, by rw [hM]; exact c1⟩, h4, fun h => by simp only at h; omega⟩, ?_⟩
    unfold DV; rw [hM]; simp only
    rcases hp with hp | hp
    · rw [hKe1 hp]; simp [hp]
    · rw [hKe2 hp]; simp [hp]

theorem DI_step (P : DP) (ok : DOK P) (q : DS) (β : Bool) (h : DI P q) : DI P (dstep P q β) := by
  have h' := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold dstep
  generalize q.o + (if β = true then 1 else 0) = o1
  split_ifs with c1 c2 c3 c4
  · have hcl := ok.hcl _ c3.1
    refine ⟨by simp, by simp, ?_, fun _ => c3.2, by simp⟩
    intro _; simp only [DM]; exact ⟨le_rfl, ok.Tpos, by simpa using hcl.1, by simpa using hcl.2.1⟩
  · simp [DI, dfail]
  · refine ⟨by simp, ?_, by simp, by simp, by simp⟩
    intro _; simp only; exact ⟨trivial, by omega⟩
  · exact (DI_core P ok q β h' c4).1
  · have := h5 (by omega)
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro _; simp only; exact ⟨trivial, by omega⟩

theorem DV_step (P : DP) (ok : DOK P) (q : DS) (h : DI P q) :
    DV P (dstep P q true) + DV P (dstep P q false) ≤ 2 * DV P q := by
  have hC := ok.C0nn
  by_cases c1 : q.ph = 0
  · have key : ∀ β, DV P (dstep P q β) ≤ P.C0 * P.C0 := by
      intro β
      unfold dstep
      rw [if_pos c1]
      generalize q.o + (if β = true then 1 else 0) = o1
      split_ifs with c2 c3
      · simp only [DV, DM]; norm_num
        have := (ok.hcl _ c3.1).2.2
        push_cast at this
        exact mul_le_mul_of_nonneg_left this hC
      · simp only [DV, dfail]; norm_num; positivity
      · simp only [DV]; norm_num
    have e : DV P q = P.C0 * P.C0 := by simp [DV, c1]
    rw [e]; linarith [key true, key false]
  · by_cases c4 : q.ph = 1 ∨ q.ph = 2
    · have k1 := (DI_core P ok q true h c4).2
      have k2 := (DI_core P ok q false h c4).2
      obtain ⟨_, a2, a3, a4⟩ := h.2.2.1 c4
      have k3 := ok.hvs _ _ a2 a3 a4
      simp only [dstep, if_neg c1, if_pos c4]
      simp only [if_true, Bool.false_eq_true, if_false] at k1 k2
      have hK : (0:ℝ) ≤ (if q.ph = 1 then P.C0 else 1) := by split_ifs <;> positivity
      have e : DV P q = (if q.ph = 1 then P.C0 else 1) * P.v q.t (DM q) := by
        rcases c4 with c | c <;> simp [DV, c]
      rw [e]
      rw [← sub_eq_add_neg] at k2
      nlinarith [mul_le_mul_of_nonneg_left k3 hK]
    · have h3 : q.ph = 3 := by have := h.1; omega
      simp only [dstep, if_neg c1, if_neg c4, DV, h3]; norm_num; linarith

theorem dstep_lex (P : DP) (q : DS) (β : Bool) (h : DI P q) : q.ph < (dstep P q β).ph ∨
    (q.ph = (dstep P q β).ph ∧ (q.r < (dstep P q β).r ∨ q.r = (dstep P q β).r ∧ q.i < (dstep P q β).i)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold dstep
  by_cases c1 : q.ph = 0
  · rw [if_pos c1]
    generalize q.o + (if β = true then 1 else 0) = o1
    by_cases c2 : P.m0 ≤ q.i + 1
    · rw [if_pos c2]
      by_cases c3 : Close P o1 ∧ Close P (P.m0 - o1)
      · rw [if_pos c3]; left; simp only; omega
      · rw [if_neg c3]; left; simp only [dfail]; omega
    · rw [if_neg c2]; right; have := h2 c1; simp only; omega
  rw [if_neg c1]
  by_cases c4 : q.ph = 1 ∨ q.ph = 2
  · rw [if_pos c4]
    unfold dcore
    by_cases d1 : P.Bd (q.t+1) < DM q + (if β = true then 1 else -1)
    · rw [if_pos d1]; left; simp only [dfail]; omega
    rw [if_neg d1]
    by_cases d2 : DM q + (if β = true then 1 else -1) ≤ P.h ∨ q.t + 1 = P.T
    · rw [if_pos d2]; left
      rcases c4 with c | c
      · simp [dfin, c]
      · simp [dfin, c, dsucc]
    rw [if_neg d2]
    by_cases d3 : β = true
    · rw [if_pos d3]; right; simp
    rw [if_neg d3]
    by_cases d4 : q.f + 1 = q.Z
    · rw [if_pos d4]; right; simp
    · rw [if_neg d4]; right; simp
  · rw [if_neg c4]; right
    have := h5 (by omega)
    simp only; omega

theorem lex3_inj {S : Type} (cp cr ci : S → ℕ) (u : ℕ → S)
    (h : ∀ n, cp (u n) < cp (u (n+1)) ∨ (cp (u n) = cp (u (n+1)) ∧ (cr (u n) < cr (u (n+1)) ∨ (cr (u n) = cr (u (n+1)) ∧ ci (u n) < ci (u (n+1)))))) :
    ∀ n m, cp (u n) = cp (u m) → cr (u n) = cr (u m) → ci (u n) = ci (u m) → n = m := by
  have hm : StrictMono (fun n => toLex (cp (u n), toLex (cr (u n), ci (u n)))) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
    exact h n
  intro n m h1 h2 h3
  apply hm.injective
  simp only [h1, h2, h3]

theorem dcell_inj (P : DP) (x : ℤ) (q q' : DS) (h : DI P q) (h' : DI P q') (hc : dcell x q = dcell x q') :
    q.ph = q'.ph ∧ q.r = q'.r ∧ q.i = q'.i := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h1', h2', h3', h4', h5'⟩ := h'
  have a3 : q.ph = 1 ∨ q.ph = 2 → 1 ≤ q.r := fun h => (h3 h).1
  have a3' : q'.ph = 1 ∨ q'.ph = 2 → 1 ≤ q'.r := fun h => (h3' h).1
  unfold dcell cc at hc
  split_ifs at hc <;> simp only [Prod.mk.injEq] at hc <;> first | omega | simp_all


noncomputable def tm (b : ℕ → ℕ → Bool) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => tm b m r + kth (b (r+1)) (Zf b m r)

def CB (P : DP) (b : ℕ → ℕ → Bool) : Prop :=
  ∀ r i, (∀ r' ≤ r, P.h < Zf b P.m0 r') → i ≤ kth (b (r+1)) (Zf b P.m0 r) → tm b P.m0 r + i ≤ P.T →
    (Zf b P.m0 r : ℝ) - Fc (b (r+1)) i + Tc (b (r+1)) i ≤ P.Bd (tm b P.m0 r + i)

noncomputable def drun (P : DP) (x : ℤ) (e : ℤ × ℕ → Bool) : ℕ → DS :=
  run (dcell x) (fun q β => dstep P q (dbit q β)) ⟨0,0,0,0,0,0,0,0⟩ e

theorem kth_spec {f : ℕ → Bool} {k l : ℕ} (h : k ≤ Fc f l) : k ≤ Fc f (kth f k) :=
  Nat.sInf_mem (s := {l | k ≤ Fc f l}) ⟨l, h⟩

theorem core_reach (P : DP) (ok : DOK P) (x : ℤ) (e : ℤ × ℕ → Bool) (σ : Bool) (ph z2 M : ℕ)
    (hph : ph = if σ = true then 1 else 2) (hP : Prof (side e x σ) P.m0 M) (hB : CB P (side e x σ)) :
    ∀ k n r i, drun P x e n = ⟨ph, r+1, i, Zf (side e x σ) P.m0 r, Fc (side e x σ (r+1)) i, Tc (side e x σ (r+1)) i,
        tm (side e x σ) P.m0 r + i, z2⟩ → i < kth (side e x σ (r+1)) (Zf (side e x σ) P.m0 r) →
      (∀ r' ≤ r, P.h < Zf (side e x σ) P.m0 r') → tm (side e x σ) P.m0 r + i < P.T →
      P.T - (tm (side e x σ) P.m0 r + i) = k → ∃ n', drun P x e n' = dfin P ph z2 := by
  intro k
  induction k with
  | zero => intro n r i _ _ _ h1 h2; omega
  | succ k ih =>
    intro n r i hu hi hr ht hk
    have hbit : drun P x e (n+1) = dcore P (drun P x e n) (side e x σ (r+1) i) := by
      show dstep P (drun P x e n) (dbit (drun P x e n) (e (dcell x (drun P x e n)))) = _
      rw [side_eq, hu]
      cases σ
      · simp only [Bool.false_eq_true, if_false] at hph
        subst hph; simp [dstep, dbit, dcell]
      · simp only [if_true] at hph
        subst hph; simp [dstep, dbit, dcell, dd]
    generalize hb : side e x σ = b at *
    set Z := Zf b P.m0 r with hZ
    obtain ⟨l0, _, hl0⟩ := hP r
    have hsp : Z ≤ Fc (b (r+1)) (kth (b (r+1)) Z) := kth_spec hl0
    have hFi : Fc (b (r+1)) i < Z := by
      by_contra h
      have := kth_le (f := b (r+1)) (k := Z) (l := i) (by omega)
      omega
    have hcb := hB r (i+1) hr (by rw [← hZ]; omega) (by omega)
    rw [← hZ, Fc_succ, Tc_succ, ← add_assoc] at hcb
    have hMM : DM (drun P x e n) + (if b (r+1) i = true then 1 else -1) = (Z:ℝ) - (Fc (b (r+1)) i + (if b (r+1) i = false then 1 else 0) : ℕ) + (Tc (b (r+1)) i + (if b (r+1) i = true then 1 else 0) : ℕ) := by
      rw [hu]; simp only [DM]; cases b (r+1) i <;> simp <;> ring
    rw [← hMM] at hcb
    by_cases hdone : DM (drun P x e n) + (if b (r+1) i = true then 1 else -1) ≤ P.h ∨ (drun P x e n).t + 1 = P.T
    · refine ⟨n+1, ?_⟩
      rw [hbit]; unfold dcore
      rw [if_neg (by rw [hu] at hcb ⊢; exact not_lt.mpr hcb), if_pos hdone, hu]
    · have hdone' := hdone
      push Not at hdone'
      have hnext : drun P x e (n+1) = if b (r+1) i = true then ⟨ph, r+1, i+1, Z, Fc (b (r+1)) i, Tc (b (r+1)) i + 1, tm b P.m0 r + i + 1, z2⟩
          else if Fc (b (r+1)) i + 1 = Z then ⟨ph, r+1+1, 0, Tc (b (r+1)) i, 0, 0, tm b P.m0 r + i + 1, z2⟩
          else ⟨ph, r+1, i+1, Z, Fc (b (r+1)) i + 1, Tc (b (r+1)) i, tm b P.m0 r + i + 1, z2⟩ := by
        rw [hbit]; unfold dcore
        rw [if_neg (by rw [hu] at hcb ⊢; exact not_lt.mpr hcb), if_neg hdone, hu]
      have htT : tm b P.m0 r + i + 1 < P.T := by
        have := hdone'.2; rw [hu] at this; simp only at this; omega
      by_cases hend : Fc (b (r+1)) i + 1 = Z ∧ b (r+1) i = false
      · obtain ⟨he, hbf⟩ := hend
        have hkth := kth_hit he hbf
        have hZ1 : Zf b P.m0 (r+1) = Tc (b (r+1)) i := by
          show Tc (b (r+1)) (kth (b (r+1)) (Zf b P.m0 r)) = _
          rw [← hZ, hkth, Tc_succ, hbf]; simp
        have htm1 : tm b P.m0 (r+1) = tm b P.m0 r + i + 1 := by
          show tm b P.m0 r + kth (b (r+1)) (Zf b P.m0 r) = _
          rw [← hZ, hkth]; ring
        have hh1 : P.h < Zf b P.m0 (r+1) := by
          have h7 := hdone'.1
          rw [hMM, hbf] at h7
          rw [hZ1]
          simp only [if_true, Bool.false_eq_true, if_false, add_zero, he] at h7
          linarith
        have hpos : 0 < Zf b P.m0 (r+1) := by
          have := ok.hh
          have : (0:ℝ) < Zf b P.m0 (r+1) := by linarith
          exact_mod_cast this
        refine ih (n+1) (r+1) 0 ?_ ?_ ?_ (by omega) (by omega)
        · rw [hnext, hbf, if_neg (by simp), if_pos he, hZ1, htm1]; simp [Fc, Tc]
        · obtain ⟨l1, _, hl1⟩ := hP (r+1)
          have h8 := kth_spec hl1
          rcases Nat.eq_zero_or_pos (kth (b (r+1+1)) (Zf b P.m0 (r+1))) with h | h
          · rw [h] at h8; simp [Fc] at h8; omega
          · exact h
        · intro r' hr'
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hr') with h | h
          · exact hr r' (by omega)
          · rw [h]; exact hh1
      · have hlt : i + 1 < kth (b (r+1)) Z := by
          by_contra h
          have h9 : kth (b (r+1)) Z = i + 1 := by omega
          rw [h9, Fc_succ] at hsp
          apply hend
          cases hbi : b (r+1) i
          · rw [hbi] at hsp; simp at hsp; exact ⟨by omega, rfl⟩
          · rw [hbi] at hsp; simp at hsp; omega
        refine ih (n+1) r (i+1) ?_ hlt hr (by omega) (by omega)
        rw [hnext, Fc_succ, Tc_succ]
        cases hbi : b (r+1) i
        · rw [if_neg (by simp), if_neg (fun h => hend ⟨h, hbi⟩)]; simp [add_assoc, ← hZ]
        · simp [add_assoc, ← hZ]

theorem D_bound (P : DP) (ok : DOK P) (x : ℤ) (M : ℕ) :
    fm (ℤ × ℕ) {e | (∀ σ, Prof (side e x σ) P.m0 M ∧ CB P (side e x σ)) ∧ Close P (Tc (fun i => e (x, i)) P.m0)}
      ≤ ENNReal.ofReal (P.C0 * P.C0) := by
  have hDI0 : DI P ⟨0,0,0,0,0,0,0,0⟩ := by
    refine ⟨by simp, ?_, by simp, by simp, by simp⟩
    intro _; exact ⟨rfl, ok.m0pos⟩
  have hInv : ∀ e n, DI P (drun P x e n) := by
    intro e n
    induction n with
    | zero => exact hDI0
    | succ n ih => exact DI_step P ok _ _ ih
  have := SM (dcell x) (fun q β => dstep P q (dbit q β)) ⟨0,0,0,0,0,0,0,0⟩
    (by
      intro e n m h
      obtain ⟨h1, h2, h3⟩ := dcell_inj P x _ _ (hInv e n) (hInv e m) h
      exact lex3_inj DS.ph DS.r DS.i (drun P x e) (fun n => dstep_lex P _ _ (hInv e n)) n m h1 h2 h3)
    (DI P) hDI0 (fun q β h => DI_step P ok q _ h) (DV P)
    (by
      intro q hq
      have hC := ok.C0nn
      unfold DV
      split_ifs with a1 a2 a3
      · positivity
      · have h3 := hq.2.2.1 (Or.inl a2)
        have := ok.hh
        exact mul_nonneg hC (ok.hnn _ _ (by omega) (by linarith [h3.2.2.1]) (by linarith [h3.2.2.2]))
      · have h3 := hq.2.2.1 (Or.inr a3)
        have := ok.hh
        exact ok.hnn _ _ (by omega) (by linarith [h3.2.2.1]) (by linarith [h3.2.2.2])
      · positivity)
    (by
      intro q hq
      have h1 := DV_step P ok q hq
      by_cases h2 : q.ph = 2
      · simp only [dbit, if_pos h2]
        rw [dd_sum false (fun β => DV P (dstep P q β))]; exact h1
      · simp only [dbit, if_neg h2]; exact h1)
    {e | (∀ σ, Prof (side e x σ) P.m0 M ∧ CB P (side e x σ)) ∧ Close P (Tc (fun i => e (x, i)) P.m0)}
    (by
      rintro e ⟨hPB, hcl⟩
      set b0 : ℕ → Bool := fun i => e (x, i) with hb0
      have hTF := Tc_add_Fc b0 P.m0
      have hZt : Zf (side e x true) P.m0 0 = Tc b0 P.m0 := by
        show Tc (side e x true 0) P.m0 = _
        rw [side_true]; simp [hb0]
      have hZf : Zf (side e x false) P.m0 0 = P.m0 - Tc b0 P.m0 := by
        show Tc (side e x false 0) P.m0 = _
        rw [side_false, Tc_not]
        have : (fun i => e (x - ((0:ℕ):ℤ), i)) = b0 := by simp [hb0]
        rw [this]; omega
      have hcl2 : Close P (P.m0 - Tc b0 P.m0) := by
        unfold Close at hcl ⊢; omega
      have h1 : ∀ i, i < P.m0 → drun P x e i = ⟨0, 0, i, 0, 0, Tc b0 i, 0, 0⟩ := by
        intro i
        induction i with
        | zero => intro _; simp [drun, run, Tc]
        | succ i ih =>
          intro hi
          show dstep P (drun P x e i) (dbit (drun P x e i) (e (dcell x (drun P x e i)))) = _
          rw [ih (by omega)]
          simp only [dstep, dbit, dcell, if_true, if_neg (show ¬ (P.m0 ≤ i + 1) by omega), Tc_succ]
          simp [hb0]
      have hm := ok.m0pos
      have h2 : drun P x e (P.m0 - 1 + 1) = ⟨1, 1, 0, Tc b0 P.m0, 0, 0, 0, P.m0 - Tc b0 P.m0⟩ := by
        show dstep P (drun P x e (P.m0-1)) (dbit (drun P x e (P.m0-1)) (e (dcell x (drun P x e (P.m0-1))))) = _
        rw [h1 _ (by omega)]
        have e1 : Tc b0 P.m0 = Tc b0 (P.m0-1) + if e (x, P.m0-1) = true then 1 else 0 := by
          have := Tc_succ b0 (P.m0-1)
          rw [show P.m0 - 1 + 1 = P.m0 by omega] at this
          exact this
        have e2 : dstep P ⟨0, 0, P.m0-1, 0, 0, Tc b0 (P.m0-1), 0, 0⟩ (e (x, P.m0-1)) = ⟨1, 1, 0, Tc b0 P.m0, 0, 0, 0, P.m0 - Tc b0 P.m0⟩ := by
          unfold dstep
          simp only
          rw [← e1, if_pos trivial, if_pos (by omega), if_pos ⟨hcl, hcl2⟩]
        simpa [dbit, dcell] using e2
      have hstart : ∀ (σ : Bool) (ph z2 n : ℕ), (ph = if σ = true then 1 else 2) →
          Close P (Zf (side e x σ) P.m0 0) →
          drun P x e n = ⟨ph, 1, 0, Zf (side e x σ) P.m0 0, 0, 0, 0, z2⟩ → ∃ n', drun P x e n' = dfin P ph z2 := by
        intro σ ph z2 n hph hc hn
        have hpos : P.h < Zf (side e x σ) P.m0 0 := (ok.hcl _ hc).1
        have hpos' : 0 < Zf (side e x σ) P.m0 0 := by
          have := ok.hh
          have : (0:ℝ) < Zf (side e x σ) P.m0 0 := by linarith
          exact_mod_cast this
        refine core_reach P ok x e σ ph z2 M hph (hPB σ).1 (hPB σ).2 _ n 0 0 ?_ ?_ ?_ (by simpa [tm] using ok.Tpos) rfl
        · rw [hn]; simp [Fc, Tc, tm]
        · obtain ⟨l1, _, hl1⟩ := (hPB σ).1 0
          have h8 := kth_spec hl1
          rcases Nat.eq_zero_or_pos (kth (side e x σ (0+1)) (Zf (side e x σ) P.m0 0)) with h | h
          · rw [h] at h8; simp [Fc] at h8; omega
          · exact h
        · intro r' hr'; rw [Nat.le_zero.mp hr']; exact hpos
      obtain ⟨n1, hn1⟩ := hstart true 1 _ _ rfl (by rw [hZt]; exact hcl) (by rw [h2, hZt])
      obtain ⟨n2, hn2⟩ := hstart false 2 0 n1 rfl (by rw [hZf]; exact hcl2) (by rw [hn1, hZf]; simp [dfin])
      refine ⟨n2, ?_⟩
      have hf : ∀ k, drun P x e (n2 + k) = ⟨3, 0, P.m0 + k, 1, 0, 0, 0, 0⟩ := by
        intro k
        induction k with
        | zero => rw [add_zero, hn2]; simp [dfin, dsucc]
        | succ k ih =>
          show dstep P (drun P x e (n2+k)) _ = _
          rw [ih]; simp [dstep, add_assoc]
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      show 1 ≤ DV P (drun P x e (n2 + k))
      rw [hf]; simp [DV])
  refine this.trans (le_of_eq ?_)
  simp [DV]


theorem xlogx_avg (v : ℝ) (hv : 2 ≤ v) :
    2 * (v * Real.log v) + 2 / (3 * v) ≤ (v+1) * Real.log (v+1) + (v-1) * Real.log (v-1) := by
  have h0 : 0 < v - 1 := by linarith
  have h1 : 0 < v := by linarith
  have h2 : 0 < v + 1 := by linarith
  have e1 : Real.log (v+1) + Real.log (v-1) = 2 * Real.log v + Real.log (1 - 1/v^2) := by
    rw [← Real.log_mul h2.ne' h0.ne']
    have : (1 - 1/v^2) = (v+1)*(v-1) / v^2 := by field_simp; ring
    rw [this, Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have e2 : Real.log (v+1) - Real.log (v-1) = Real.log (1 + 2/(v-1)) := by
    rw [← Real.log_div h2.ne' h0.ne']; congr 1; field_simp; ring
  have b1 : 2 / v ≤ Real.log (1 + 2/(v-1)) := by
    refine le_trans (le_of_eq ?_) (Real.le_log_one_add_of_nonneg (by positivity))
    field_simp; ring
  have hpos : 0 < 1 - 1/v^2 := by
    have : (1 - 1/v^2) = (v+1)*(v-1) / v^2 := by field_simp; ring
    rw [this]; positivity
  have b2 : -(4/3) / v ≤ v * Real.log (1 - 1/v^2) := by
    have h := Real.one_sub_inv_le_log_of_pos hpos
    have : -(4/3)/v ≤ v * (1 - (1 - 1/v^2)⁻¹) := by
      have e : v * (1 - (1 - 1/v^2)⁻¹) = - (v / (v^2-1)) := by
        have h5 : v^2 - 1 ≠ 0 := by nlinarith
        have : (1 - 1/v^2) = (v^2-1) / v^2 := by field_simp
        rw [this, inv_div]; field_simp; ring
      rw [e, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by nlinarith) h1]
      nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left h h1.le)
  have e3 : (v+1) * Real.log (v+1) + (v-1) * Real.log (v-1) = v * (Real.log (v+1) + Real.log (v-1)) + (Real.log (v+1) - Real.log (v-1)) := by ring
  rw [e3, e1, e2]
  have e4 : 2 / (3*v) = -(4/3)/v + 2/v := by field_simp; ring
  rw [e4]; linarith

noncomputable def FF (Λ w : ℝ) : ℝ := w * (Λ - Real.log w)

theorem FF_avg (Λ w δ : ℝ) (hw : 4 ≤ w) (hd : 0 ≤ δ) (hd1 : δ ≤ 1) :
    FF Λ (w+δ+1) + FF Λ (w+δ-1) ≤ 2 * (FF Λ w + δ * Λ - 1/(6*w)) := by
  have h1 := xlogx_avg (w+δ) (by linarith)
  have h2 : Real.log w ≤ Real.log (w+δ) := Real.log_le_log (by linarith) (by linarith)
  have h3 : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
  have h4 : 1/(3*w) ≤ 2/(3*(w+δ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h5 : w * Real.log w ≤ (w+δ) * Real.log (w+δ) := by nlinarith
  have h6 : 2 * (1/(6*w)) = 1/(3*w) := by field_simp; ring
  unfold FF
  nlinarith

theorem FF_step (Λ w δ ρ : ℝ) (hw : 4 ≤ w) (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (hΛ : 1 ≤ Λ)
    (hlog : 2 * Real.log w ≤ Λ) (hρ : 0 ≤ ρ) (hρ2 : ρ ≤ 2) :
    ρ * (FF Λ (w+δ+1) + FF Λ (w+δ-1)) ≤ 2 * ((ρ + 6 * Λ * δ^2) * FF Λ w) := by
  have h1 := mul_le_mul_of_nonneg_left (FF_avg Λ w δ hw hd hd1) hρ
  have h2 : w * Λ / 2 ≤ FF Λ w := by unfold FF; nlinarith
  have h3 : ρ * (δ * Λ - 1/(6*w)) ≤ 6 * Λ * δ^2 * FF Λ w := by
    have h4 : 6 * Λ * δ^2 * (w * Λ / 2) ≤ 6 * Λ * δ^2 * FF Λ w := mul_le_mul_of_nonneg_left h2 (by positivity)
    refine le_trans ?_ h4
    rcases le_total (δ * Λ) (1/(6*w)) with h | h
    · have : ρ * (δ * Λ - 1/(6*w)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ (by linarith)
      have : 0 ≤ 6 * Λ * δ^2 * (w * Λ / 2) := by positivity
      linarith
    · have h5 : ρ * (δ * Λ - 1/(6*w)) ≤ 2 * (δ * Λ - 1/(6*w)) := mul_le_mul_of_nonneg_right hρ2 (by linarith)
      refine h5.trans ?_
      have h6 : 2 * (δ * Λ - 1/(6*w)) = (12 * w * δ * Λ - 2)/(6*w) := by field_simp; ring
      rw [h6, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (w * δ * Λ * 3 - 1), sq_nonneg (w*δ*Λ)]
  nlinarith

noncomputable def rho (Λ ε : ℝ) (t : ℕ) : ℝ := 2 - ∑ j ∈ Finset.range t, 6 * Λ * (ε * (√((j:ℝ)+1) - √(j:ℝ)))^2

theorem sqrt_diff (j : ℕ) : 0 ≤ √((j:ℝ)+1) - √(j:ℝ) ∧ (√((j:ℝ)+1) - √(j:ℝ))^2 ≤ 1/((j:ℝ)+1) := by
  have h0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : √(j:ℝ) ≤ √((j:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
  have h2 := Real.sq_sqrt h0
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ j + 1 by linarith)
  have h4 := Real.sqrt_nonneg (j:ℝ)
  have h5 : 0 < √((j:ℝ)+1) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨by linarith, ?_⟩
  have h6 : (√((j:ℝ)+1) - √(j:ℝ)) * √((j:ℝ)+1) ≤ 1 := by nlinarith
  rw [le_div_iff₀ (by linarith)]
  have : (√((j:ℝ)+1) - √(j:ℝ))^2 * ((j:ℝ)+1) = ((√((j:ℝ)+1) - √(j:ℝ)) * √((j:ℝ)+1))^2 := by
    rw [mul_pow, h3]
  rw [this]
  have h7 : 0 ≤ (√((j:ℝ)+1) - √(j:ℝ)) * √((j:ℝ)+1) := mul_nonneg (by linarith) h5.le
  nlinarith

theorem rho_ge (Λ ε : ℝ) (hΛ : 0 ≤ Λ) (T t : ℕ) (ht : t ≤ T) (h : 6 * Λ * ε^2 * (1 + Real.log T) ≤ 1) :
    1 ≤ rho Λ ε t := by
  have h1 : ∑ j ∈ Finset.range t, 6 * Λ * (ε * (√((j:ℝ)+1) - √(j:ℝ)))^2 ≤ ∑ j ∈ Finset.range T, 6 * Λ * ε^2 * (1/((j:ℝ)+1)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) (by intros; positivity)).trans ?_
    apply Finset.sum_le_sum
    intro j _
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (sqrt_diff j).2 (by positivity)
  have h2 : ∑ j ∈ Finset.range T, (1/((j:ℝ)+1)) ≤ 1 + Real.log T := by
    have := harmonic_le_one_add_log T
    simpa [harmonic] using this
  replace h1 := h1.trans_eq (Finset.mul_sum _ _ _).symm
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 6 * Λ * ε^2 by positivity)
  unfold rho; linarith

theorem rho_le (Λ ε : ℝ) (hΛ : 0 ≤ Λ) (t : ℕ) : rho Λ ε t ≤ 2 := by
  have : 0 ≤ ∑ j ∈ Finset.range t, 6 * Λ * (ε * (√((j:ℝ)+1) - √(j:ℝ)))^2 := Finset.sum_nonneg (by intros; positivity)
  unfold rho; linarith

noncomputable def mkP (m0 W T : ℕ) (h B0 ε a A Λ w0 : ℝ) : DP where
  m0 := m0
  W := W
  T := T
  h := h
  Bd := fun t => B0 + ε * √(t:ℝ)
  v := fun t M => (2 * ((B0 + ε * √(T:ℝ) + a + 2)/A^2 + 1/A) / Λ) * (rho Λ ε t * FF Λ (B0 + ε * √(t:ℝ) + a - M))
      + (1/(1 + 1/(2*A^2))^(T - t)) * (2 - (B0 + ε * √(t:ℝ) + a - M)^2 / A^2)
  C0 := 4 * ((B0 + ε * √(T:ℝ) + a + 2)/A^2 + 1/A) * w0 + 2 * (1/(1 + 1/(2*A^2))^T)

theorem quad_step (A w δ : ℝ) (hw : 0 ≤ w) (hd : 0 ≤ δ) :
    (1 + 1/(2*A^2)) * ((2 - (w+δ-1)^2/A^2) + (2 - (w+δ+1)^2/A^2)) ≤ 2 * (2 - w^2/A^2) := by
  have e3 : 1/(2*A^2) = (A^2)⁻¹/2 := by rw [one_div, mul_inv]; ring
  have hX0 : 0 ≤ (A^2)⁻¹ := by positivity
  rw [e3]
  simp only [div_eq_mul_inv _ (A^2)]
  generalize (A^2)⁻¹ = X at *
  have : 2 * (2 - w^2*X) - (1 + X/2) * ((2 - (w+δ-1)^2*X) + (2 - (w+δ+1)^2*X)) = 2*X*(2*w*δ+δ^2) + (w+δ)^2*X^2 + X^2 := by ring
  have : 0 ≤ 2*X*(2*w*δ+δ^2) + (w+δ)^2*X^2 + X^2 := by positivity
  linarith

theorem pow_aux (Y : ℝ) (hY : Y ≠ 0) (m : ℕ) : 1/Y^m = 1/Y^(m+1) * Y := by
  rw [pow_succ]; field_simp

theorem comb_step (c r' F1 F2 r F g Y q1 q2 q0 : ℝ) (h4 : c * (r' * (F2 + F1)) ≤ c * (2 * (r * F)))
    (h7 : g * (Y * (q1 + q2)) ≤ g * (2 * q0)) :
    c * (r' * F2) + g * Y * q2 + (c * (r' * F1) + g * Y * q1) ≤ 2 * (c * (r * F) + g * q0) := by nlinarith

set_option maxHeartbeats 1600000 in
theorem mkP_ok (m0 W T : ℕ) (h B0 ε a A Λ w0 : ℝ) (hm0 : 1 ≤ m0) (hT : 0 < T) (hh : 0 ≤ h) (hB0 : 0 ≤ B0)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : 4 ≤ a) (hA : 1 ≤ A) (hAh : A ≤ B0 + a - h) (hΛ : 1 ≤ Λ)
    (hΛ2 : 2 * Real.log (B0 + ε * √(T:ℝ) + a + 2) ≤ Λ) (hs : 6 * Λ * ε^2 * (1 + Real.log T) ≤ 1)
    (hc1 : h < ((m0:ℝ) - W)/2) (hc2 : ((m0:ℝ) + W)/2 ≤ B0) (hc3 : B0 + a - ((m0:ℝ) - W)/2 ≤ w0) :
    DOK (mkP m0 W T h B0 ε a A Λ w0) := by
  set Wm := B0 + ε * √(T:ℝ) + a + 2 with hWm
  have hsT := Real.sqrt_nonneg (T:ℝ)
  have hWm0 : 6 ≤ Wm := by have : 0 ≤ ε * √(T:ℝ) := by positivity
                           rw [hWm]; linarith
  set Q := Wm / A^2 + 1/A with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hstle : ∀ t : ℕ, t ≤ T → ε * √(t:ℝ) ≤ ε * √(T:ℝ) := fun t ht =>
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast ht)) hε
  have hst0 : ∀ t : ℕ, 0 ≤ ε * √(t:ℝ) := fun t => by positivity
  have hG : ∀ k : ℕ, 0 ≤ 1/(1 + 1/(2*A^2))^k ∧ 1/(1 + 1/(2*A^2))^k ≤ 1 := by
    intro k
    have h1 : 1 ≤ (1 + 1/(2*A^2))^k := one_le_pow₀ (by have : 0 ≤ 1/(2*A^2) := by positivity
                                                       linarith)
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact h1⟩
  have hFl : ∀ w, 3 ≤ w → w ≤ Wm → w * Λ / 2 ≤ FF Λ w := by
    intro w h3 h4
    have := Real.log_le_log (by linarith) h4
    unfold FF; nlinarith
  have hmain : ∀ (t : ℕ) (w : ℝ), t ≤ T → 3 ≤ w → w ≤ Wm → Q * w ≤ (2 * Q / Λ) * (rho Λ ε t * FF Λ w) := by
    intro t w ht h3 h4
    have h5 := hFl w h3 h4
    have h6 := rho_ge Λ ε (by linarith) T t ht hs
    have h7 : w * Λ / 2 ≤ rho Λ ε t * FF Λ w := by nlinarith [show 0 ≤ w * Λ / 2 by positivity]
    calc Q * w = (2 * Q / Λ) * (w * Λ / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
  have hw2 : ∀ w, 0 ≤ w → w ≤ Wm → w^2/A^2 + w/A ≤ Q * w := by
    intro w h3 h4
    rw [hQ, add_mul]
    have : w^2/A^2 ≤ Wm/A^2 * w := by
      rw [div_mul_eq_mul_div]; gcongr; nlinarith
    have e : 1/A * w = w/A := by ring
    linarith
  clear_value Q Wm
  refine ⟨hm0, hh, hT, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mkP]
    have : 0 ≤ w0 := by have : (0:ℝ) ≤ W := Nat.cast_nonneg W
                        linarith
    have := (hG T).1
    positivity
  · intro o ho
    simp only [Close, mkP] at ho
    have h1 : (m0:ℝ) ≤ 2 * o + W := by exact_mod_cast ho.1
    have h2 : 2 * (o:ℝ) ≤ m0 + W := by exact_mod_cast ho.2
    simp only [mkP]
    refine ⟨by linarith, by simp; linarith, ?_⟩
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero, Nat.sub_zero]
    rw [← hWm, ← hQ]
    set w := B0 + a - (o:ℝ) with hw
    have hw4 : 4 ≤ w := by rw [hw]; linarith
    have hr2 : rho Λ ε 0 = 2 := by simp [rho]
    rw [hr2]
    have h3 : FF Λ w ≤ w0 * Λ := by
      have h5 : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
      have : w ≤ w0 := by rw [hw]; linarith
      unfold FF; nlinarith [mul_nonneg (show 0 ≤ w by linarith) h5]
    have h4 : (2 * Q / Λ) * (2 * FF Λ w) ≤ 4 * Q * w0 := by
      calc _ ≤ (2 * Q / Λ) * (2 * (w0 * Λ)) := by gcongr
        _ = _ := by field_simp; ring
    have h6 : (1/(1 + 1/(2*A^2))^T) * (2 - w^2/A^2) ≤ (1/(1 + 1/(2*A^2))^T) * 2 :=
      mul_le_mul_of_nonneg_left (by have : 0 ≤ w^2/A^2 := by positivity
                                    linarith) (hG T).1
    linarith
  · intro t M ht hM1 hM2
    simp only [mkP] at hM2 ht ⊢
    rw [← hWm, ← hQ]
    have := hstle t ht
    have := hst0 t
    set w := B0 + ε * √(t:ℝ) + a - M with hw
    have hw3 : 3 ≤ w := by rw [hw]; linarith
    have hw4 : w ≤ Wm := by rw [hw, hWm]; linarith
    have h1 := hmain t w ht hw3 hw4
    have h2 := hw2 w (by linarith) hw4
    have h3 : -(w^2/A^2) ≤ (1/(1 + 1/(2*A^2))^(T-t)) * (2 - w^2/A^2) := by
      have h5 : 0 ≤ w^2/A^2 := by positivity
      nlinarith [hG (T-t), mul_nonneg h5 (sub_nonneg.mpr (hG (T-t)).2)]
    have : 0 ≤ w/A := by positivity
    linarith
  · intro t
    simp only [mkP]
    have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show (t:ℝ) ≤ ((t+1:ℕ):ℝ) by push_cast; linarith)) hε
    linarith
  · intro t M hM1 hM2 ht hM3
    simp only [mkP] at hM1 hM2 ht ⊢
    rw [← hWm, ← hQ]
    have := hstle t ht
    have := hst0 t
    set w := B0 + ε * √(t:ℝ) + a - M with hw
    have hw3 : 3 ≤ w := by rw [hw]; linarith
    have hw4 : w ≤ Wm := by rw [hw, hWm]; linarith
    have h1 := hmain t w ht hw3 hw4
    have h2 := hw2 w (by linarith) hw4
    have h5 : 0 ≤ w^2/A^2 := by positivity
    by_cases hwA : A ≤ w
    · have h3 : -(w^2/A^2) ≤ (1/(1 + 1/(2*A^2))^(T-t)) * (2 - w^2/A^2) := by
        nlinarith [hG (T-t), mul_nonneg h5 (sub_nonneg.mpr (hG (T-t)).2)]
      have : 1 ≤ w/A := by rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    · rcases hM2 with h | h
      · exfalso; apply hwA; rw [hw]; linarith
      · rw [h, Nat.sub_self, pow_zero, div_one, one_mul]
        rw [h] at h1
        have h6 : w^2/A^2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          push Not at hwA
          nlinarith
        have : 0 ≤ Q * w := by positivity
        linarith
  · intro t M ht hM1 hM2
    simp only [mkP] at hM1 hM2 ht ⊢
    rw [← hWm, ← hQ]
    have h1 := hstle t ht.le
    have h2 := hst0 t
    obtain ⟨d1, d2⟩ := sqrt_diff t
    set δ := ε * (√((t:ℝ)+1) - √(t:ℝ)) with hδ
    have hd0 : 0 ≤ δ := by positivity
    have hd1 : δ ≤ 1 := by
      have : (√((t:ℝ)+1) - √(t:ℝ))^2 ≤ 1 := d2.trans (by rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ t := Nat.cast_nonneg t
                                                         linarith)
      have : √((t:ℝ)+1) - √(t:ℝ) ≤ 1 := by nlinarith
      rw [hδ]; nlinarith
    set w := B0 + ε * √(t:ℝ) + a - M with hw
    have hw4 : 4 ≤ w := by rw [hw]; linarith
    have hwm : w ≤ Wm := by rw [hw, hWm]; linarith
    have e1 : B0 + ε * √((t+1:ℕ):ℝ) + a - (M+1) = w + δ - 1 := by rw [hw, hδ]; push_cast; ring
    have e2 : B0 + ε * √((t+1:ℕ):ℝ) + a - (M-1) = w + δ + 1 := by rw [hw, hδ]; push_cast; ring
    rw [e1, e2]
    have hr : rho Λ ε t = rho Λ ε (t+1) + 6 * Λ * δ^2 := by
      unfold rho; rw [Finset.sum_range_succ, hδ]; ring
    have h3 := FF_step Λ w δ (rho Λ ε (t+1)) hw4 hd0 hd1 hΛ
      ((mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hwm) (by norm_num)).trans hΛ2)
      (by have := rho_ge Λ ε (by linarith) T (t+1) ht hs; linarith) (rho_le Λ ε (by linarith) _)
    rw [← hr] at h3
    have hcc : 0 ≤ 2 * Q / Λ := by positivity
    generalize 2 * Q / Λ = c at hcc ⊢
    have h4 := mul_le_mul_of_nonneg_left h3 hcc
    have hX : (0:ℝ) < 1 + 1/(2*A^2) := by positivity
    have h5 : 1/(1 + 1/(2*A^2))^(T-(t+1)) = (1/(1 + 1/(2*A^2))^(T-t)) * (1 + 1/(2*A^2)) := by
      rw [show T - t = T - (t+1) + 1 by omega]; exact pow_aux _ hX.ne' _
    rw [h5]
    set g := 1/(1 + 1/(2*A^2))^(T-t) with hg
    have hg0 := (hG (T-t)).1
    have h6 := quad_step A w δ (by linarith) hd0
    have h7 := mul_le_mul_of_nonneg_left h6 hg0
    have h8 := comb_step c (rho Λ ε (t+1)) (FF Λ (w+δ+1)) (FF Λ (w+δ-1)) (rho Λ ε t) (FF Λ w) g (1 + 1/(2*A^2)) (2 - (w+δ+1)^2/A^2) (2 - (w+δ-1)^2/A^2) (2 - w^2/A^2) (by rw [add_comm (FF Λ (w+δ-1))]; exact h4) (by rw [add_comm (2 - (w+δ+1)^2/A^2)]; exact h7)
    exact h8


def Bal (e : ℤ × ℕ → Bool) (x : ℤ) (J : ℝ) (N I : ℕ) : Prop :=
  ∀ σ, ∀ r ≤ N, ∀ i ≤ I, |2 * (Tc (side e x σ r) i : ℝ) - i| ≤ J * √(i:ℝ)

theorem union_bd {α β : Type} [MeasurableSpace α] (μ : Measure α) (S : Finset β) (E : β → Set α) (p : ℝ) (hp : 0 ≤ p)
    (h : ∀ b ∈ S, μ (E b) ≤ ENNReal.ofReal p) (N : ℝ) (hN : (S.card : ℝ) ≤ N) :
    μ (⋃ b ∈ S, E b) ≤ ENNReal.ofReal (N * p) := by
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hN hp)

theorem Bal_bd (x : ℤ) (J : ℝ) (hJ : 0 ≤ J) (N I : ℕ) :
    fm (ℤ × ℕ) {e | ¬ Bal e x J N I} ≤ ENNReal.ofReal ((2 * (N+1) * (I+1)) * (2 * Real.exp (-(J^2/2)))) := by
  have h1 : {e | ¬ Bal e x J N I} ⊆ ⋃ b ∈ (Finset.univ ×ˢ (Finset.range (N+1) ×ˢ Finset.range (I+1)) : Finset (Bool × ℕ × ℕ)),
      {e | J * √(b.2.2:ℝ) < |SS (fun j => cc x b.1 b.2.1 j) e b.2.2|} := by
    intro e he
    simp only [Bal, Set.mem_setOf_eq] at he
    push Not at he
    obtain ⟨σ, r, hr, i, hi, h⟩ := he
    simp only [Set.mem_iUnion]
    refine ⟨(σ, r, i), by simp; omega, ?_⟩
    show J * √(i:ℝ) < |SS (fun j => cc x σ r j) e i|
    have e1 : SS (fun j => cc x σ r j) e i = SS (fun j => j) (fun j => e (cc x σ r j)) i := rfl
    rw [e1, SS_Tc]
    cases σ
    · rw [side_false, Tc_not] at h
      have := Tc_add_Fc (fun i => e (x - r, i)) i
      have h2 : (Tc (fun i => e (x - r, i)) i : ℝ) + Fc (fun i => e (x - r, i)) i = i := by exact_mod_cast this
      have e2 : (fun j => e (cc x false r j)) = fun i => e (x - r, i) := by funext j; simp [cc]
      have e3 : 2 * (Tc (fun i => e (x - r, i)) i : ℝ) - i = -(2 * (Fc (fun i => e (x - r, i)) i : ℝ) - i) := by linarith
      rw [e2, e3, abs_neg]; exact h
    · rw [side_true] at h
      have e2 : (fun j => e (cc x true r j)) = fun i => e (x + r, i) := by funext j; simp [cc]
      rw [e2]; exact h
  refine (measure_mono h1).trans (union_bd _ _ _ _ (by positivity) ?_ _ ?_)
  · intro b _
    exact hoef _ (by intro a c h; exact (cc_inj h).2) _ J hJ
  · simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_range]; push_cast; linarith

theorem E_tail (m0 s d r : ℕ) (hms : 1 ≤ m0 + s) (hsd : s ≤ d) (hr : r + 1 ≤ d) (hd : 2 ≤ d) (x : ℤ) (σ : Bool) (M : ℕ) (J : ℝ) (hJ : 1 ≤ J) :
    fm (ℤ × ℕ) {e | Prof (side e x σ) (m0+s) M ∧ 2 * (Zf (side e x σ) (m0+s) r : ℝ) ≤ 2 * Zf (side e x σ) m0 r + s - 2 * (J * √((d:ℝ)*(r+1)))}
      ≤ ENNReal.ofReal (Real.exp (1 - J/2)) := by
  set q := √((d:ℝ)*(r+1)) with hq
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hr' : (r:ℝ) + 1 ≤ d := by exact_mod_cast hr
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have hs' : (s:ℝ) ≤ d := by exact_mod_cast hsd
  have hq2 : q^2 = (d:ℝ)*(r+1) := Real.sq_sqrt (by positivity)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : (r:ℝ) + 1 ≤ q := by
    apply Real.le_sqrt_of_sq_le; nlinarith
  have hqq : 1.4 ≤ q := by
    apply Real.le_sqrt_of_sq_le; nlinarith
  by_cases hneg : (s:ℝ)/2 - J * q < 0
  · have h0 : {e | Prof (side e x σ) (m0+s) M ∧ 2 * (Zf (side e x σ) (m0+s) r : ℝ) ≤ 2 * Zf (side e x σ) m0 r + s - 2 * (J * q)} = ∅ := by
      ext e
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hP, h⟩
      have : (Zf (side e x σ) m0 r : ℝ) ≤ Zf (side e x σ) (m0+s) r := by exact_mod_cast Zf_mono _ (by omega) hP r
      linarith
    rw [h0]; simp
  push Not at hneg
  set y := ⌊(s:ℝ)/2 - J * q⌋₊ with hy
  have hy1 : (y:ℝ) ≤ s/2 - J * q := Nat.floor_le hneg
  let A : ℕ → ℝ := fun k => 1 - 1/(2*q + 1 - k)
  have hAk : ∀ k, k ≤ r + 2 → (k:ℝ) ≤ r + 2 := fun k hk => by exact_mod_cast hk
  have hb := E_bound m0 s r hms x σ M y A
    (by intro k hk; have := hAk k hk
        have h1 : 1 < 2*q+1-k ∨ 2*q+1-k ≤ 1 := lt_or_ge _ _
        rcases h1 with h1 | h1
        · simp only [A]; rw [sub_pos, div_lt_one (by linarith)]; exact h1
        · exfalso
          have hq3 : (r:ℝ) + 2 < 2*q := by
            rcases Nat.eq_zero_or_pos r with h | h
            · rw [h]; simp; linarith
            · have : (1:ℝ) ≤ r := by exact_mod_cast h
              linarith
          linarith)
    (by intro k hk; have := hAk k hk
        simp only [A]
        have : 0 ≤ 1/(2*q+1-k) := by
          apply div_nonneg zero_le_one; linarith
        linarith)
    (by
      intro k h1 h2
      have h1' : (1:ℝ) ≤ k := by exact_mod_cast h1
      have h2' : (k:ℝ) ≤ r := by exact_mod_cast h2
      simp only [A]; push_cast
      have a1 : 2*q+1-(k:ℝ) ≠ 0 := by linarith
      have a2 : 2*q+1-((k:ℝ)+1) ≠ 0 := by linarith
      have a3 : 1 - 1/(2*q+1-(k:ℝ)) = (2*q-k)/(2*q+1-k) := by field_simp; ring
      have a4 : 2*q-(k:ℝ) ≠ 0 := by linarith
      rw [a3, one_div_div, show 2*q+1-((k:ℝ)+1) = 2*q-k by ring]
      field_simp; ring)
  refine (measure_mono ?_).trans (hb.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro e ⟨hP, h⟩
    refine ⟨hP, ?_⟩
    have hle := Zf_mono _ (by omega : m0 ≤ m0 + s) hP r
    have h3 : Zf (side e x σ) (m0+s) r - Zf (side e x σ) m0 r ≤ y := by
      apply Nat.le_floor
      rw [Nat.cast_sub hle]; linarith
    omega
  · have hb1 : 0 < 2*q - (r+1) := by linarith
    have b1 : (1 + A 1)/2 ≤ Real.exp (-(1/(4*q))) := by
      have := Real.add_one_le_exp (-(1/(4*q)))
      refine le_trans (le_of_eq ?_) this
      simp only [A]; push_cast; field_simp; ring
    have b0 : 0 ≤ (1 + A 1)/2 := by
      have : (1 + A 1)/2 = 1 - 1/(4*q) := by simp only [A]; push_cast; field_simp; ring
      rw [this, sub_nonneg, div_le_one (by positivity)]; linarith
    have hAr : A (r+1) = 1 - 1/(2*q - r) := by simp only [A]; push_cast; ring_nf
    have hpA : 0 < A (r+1) := by
      rw [hAr, sub_pos, div_lt_one (by linarith)]; linarith
    have b2 : 1/A (r+1) ≤ Real.exp (1/(2*q-(r+1))) := by
      have := Real.add_one_le_exp (1/(2*q-(r+1)))
      refine le_trans (le_of_eq ?_) this
      rw [hAr]
      have a1 : 2*q-(r:ℝ) ≠ 0 := by linarith
      have a3 : 1 - 1/(2*q-(r:ℝ)) = (2*q-(r+1))/(2*q-r) := by field_simp; ring
      rw [a3, one_div_div]; field_simp; ring
    rw [← one_div_pow]
    calc ((1 + A 1)/2)^s * (1/A (r+1))^y ≤ (Real.exp (-(1/(4*q))))^s * (Real.exp (1/(2*q-(r+1))))^y := by gcongr
      _ = Real.exp (-(s/(4*q)) + y/(2*q-(r+1))) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have c1 : (y:ℝ)/(2*q-(r+1)) ≤ (s/2 - J*q)/(2*q-(r+1)) := by gcongr
          have c2 : (s/2 - J*q)/(2*q-(r+1)) - s/(4*q) = (s*(r+1) - 4*J*q^2)/(4*q*(2*q-(r+1))) := by field_simp; ring
          have c3 : (s*(r+1) - 4*J*q^2)/(4*q*(2*q-(r+1))) ≤ 1 - J/2 := by
            rw [div_le_iff₀ (by positivity)]
            have : (s:ℝ)*(r+1) ≤ q^2 := by rw [hq2]; gcongr
            nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq1), mul_nonneg (mul_nonneg hq0 hr0) (sub_nonneg.mpr hJ), mul_nonneg hq0 (sub_nonneg.mpr hJ), mul_nonneg (sub_nonneg.mpr hJ) (sq_nonneg q)]
          linarith


theorem kth_eq {f : ℕ → Bool} {k l : ℕ} (h : k ≤ Fc f l) : Fc f (kth f k) = k := by
  have h1 := kth_spec h
  apply le_antisymm _ h1
  by_contra h2
  rcases Nat.eq_zero_or_pos (kth f k) with h3 | h3
  · rw [h3] at h2; simp [Fc] at h2
  · have h4 := Fc_succ f (kth f k - 1)
    rw [show kth f k - 1 + 1 = kth f k by omega] at h4
    have : k ≤ Fc f (kth f k - 1) := by split_ifs at h4 <;> omega
    have := kth_le this
    omega

theorem Prof_mono {b : ℕ → ℕ → Bool} {m m' M : ℕ} (h : m ≤ m') (hP : Prof b m' M) : Prof b m M := by
  intro r
  obtain ⟨l, h1, h2⟩ := hP r
  exact ⟨l, h1, (Zf_mono b h hP r).trans h2⟩

theorem tm_ge (b : ℕ → ℕ → Bool) (m M : ℕ) (hP : Prof b m M) (h : ℝ) :
    ∀ r, (∀ r' < r, h < Zf b m r') → h * r ≤ tm b m r := by
  intro r
  induction r with
  | zero => intro _; simp [tm]
  | succ r ih =>
    intro hr
    have h1 := ih (fun r' hr' => hr r' (by omega))
    have h2 := hr r (by omega)
    obtain ⟨l, _, hl⟩ := hP r
    have h3 := Tc_add_Fc (b (r+1)) (kth (b (r+1)) (Zf b m r))
    rw [kth_eq hl] at h3
    have h4 : (Zf b m r : ℝ) ≤ kth (b (r+1)) (Zf b m r) := by exact_mod_cast (by omega : Zf b m r ≤ kth (b (r+1)) (Zf b m r))
    simp only [tm]; push_cast; linarith

set_option maxHeartbeats 800000 in
theorem CB_good (e : ℤ × ℕ → Bool) (x : ℤ) (m0 s d : ℕ) (J : ℝ) (P : DP) (hJ : 0 ≤ J) (hm0 : 1 ≤ m0) (hd : 2 ≤ d) (hdm : d ≤ m0) (hs : s < d)
    (hP : ∀ σ, Prof (side e x σ) (m0+s) (m0+s+1)) (hB : Bal e x J d (2*m0))
    (hE : ∀ σ r, r + 1 ≤ d → ¬ (2 * (Zf (side e x σ) (m0+s) r : ℝ) ≤ 2 * Zf (side e x σ) m0 r + s - 2 * (J * √((d:ℝ)*(r+1)))))
    (hPm : P.m0 = m0) (hPh : P.h = (m0:ℝ)/4) (hPT : P.T = m0*(d-1)/4)
    (hBd : ∀ t, P.Bd t = ((m0:ℝ)/2 + 2 + 4 * (J * √(m0:ℝ))) + (2 * J * √((d:ℝ)/m0)) * √(t:ℝ)) (σ : Bool) :
    CB P (side e x σ) := by
  have hP := hP σ
  have hB := hB σ
  have hE := hE σ
  generalize side e x σ = b at *
  intro r i hr hi ht
  rw [hPm] at hr hi ht ⊢
  rw [hPh] at hr
  rw [hBd]
  have hP0 : Prof b m0 (m0+s+1) := Prof_mono (by omega) hP
  have hm0' : (1:ℝ) ≤ m0 := by exact_mod_cast hm0
  have hdm' : (d:ℝ) ≤ m0 := by exact_mod_cast hdm
  have htm := tm_ge b m0 _ hP0 ((m0:ℝ)/4) r (fun r' h => hr r' h.le)
  have hrd : r + 1 ≤ d := by
    by_contra hcon
    have h1 : (d:ℝ) ≤ r := by exact_mod_cast (by omega : d ≤ r)
    have h2 : 4 * P.T ≤ m0 * (d-1) := by rw [hPT]; omega
    have h3 : (4:ℝ) * P.T ≤ m0 * (d - 1) := by
      have : ((4 * P.T : ℕ):ℝ) ≤ ((m0 * (d-1) : ℕ):ℝ) := by exact_mod_cast h2
      push_cast [Nat.cast_sub (show 1 ≤ d by omega)] at this; exact this
    have h4 : (tm b m0 r : ℝ) ≤ P.T := by exact_mod_cast (by omega : tm b m0 r ≤ P.T)
    nlinarith
  have hq0 : 0 ≤ √(m0:ℝ) := Real.sqrt_nonneg _
  have hsq : ∀ l : ℕ, l ≤ 2 * m0 → J * √(l:ℝ) ≤ 1.5 * (J * √(m0:ℝ)) := by
    intro l hl
    have h1 : √(l:ℝ) ≤ 1.5 * √(m0:ℝ) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      have : (l:ℝ) ≤ 2 * m0 := by exact_mod_cast hl
      linarith
    nlinarith
  have hk : ∀ q, kth (b (q+1)) (Zf b m0 q) ≤ m0 + s + 1 := by
    intro q; obtain ⟨l, h1, h2⟩ := hP0 q; exact (kth_le h2).trans h1
  have hlen : ∀ q, kth (b (q+1)) (Zf b m0 q) = Zf b m0 q + Zf b m0 (q+1) := by
    intro q; obtain ⟨l, h1, h2⟩ := hP0 q
    have := Tc_add_Fc (b (q+1)) (kth (b (q+1)) (Zf b m0 q))
    rw [kth_eq h2] at this
    show _ = Zf b m0 q + Tc (b (q+1)) (kth (b (q+1)) (Zf b m0 q)); omega
  have hlen' : ∀ q, Zf b (m0+s) q + Zf b (m0+s) (q+1) ≤ m0 + s + 1 := by
    intro q; obtain ⟨l, h1, h2⟩ := hP q
    have := Tc_add_Fc (b (q+1)) (kth (b (q+1)) (Zf b (m0+s) q))
    rw [kth_eq h2] at this
    have h3 := (kth_le h2).trans h1
    show Zf b (m0+s) q + Tc (b (q+1)) (kth (b (q+1)) (Zf b (m0+s) q)) ≤ _; omega
  have hi2 : i ≤ 2 * m0 := by have := hk r; omega
  have h1 := abs_le.mp (hB (r+1) hrd i hi2)
  have h2 := hsq i hi2
  have h3 : (Tc (b (r+1)) i : ℝ) + Fc (b (r+1)) i = i := by exact_mod_cast Tc_add_Fc (b (r+1)) i
  have hε : 0 ≤ (2 * J * √((d:ℝ)/m0)) * √((tm b m0 r + i : ℕ):ℝ) := by positivity
  rcases r with _ | r
  · have h4 := abs_le.mp (hB 0 (by omega) m0 (by omega))
    have h5 : (Zf b m0 0 : ℝ) = Tc (b 0) m0 := rfl
    rw [h5]
    have : 0 ≤ J * √(m0:ℝ) := by positivity
    linarith [h4.2, h1.2]
  · have h4 := abs_le.mp (hB (r+1) (by omega) (kth (b (r+1)) (Zf b m0 r)) (by have := hk r; omega))
    have h5 := hsq (kth (b (r+1)) (Zf b m0 r)) (by have := hk r; omega)
    have h6 : (Tc (b (r+1)) (kth (b (r+1)) (Zf b m0 r)) : ℝ) = Zf b m0 (r+1) := rfl
    rw [h6] at h4
    have h7 : (kth (b (r+1)) (Zf b m0 r) : ℝ) = Zf b m0 r + Zf b m0 (r+1) := by exact_mod_cast hlen r
    have h8 : (Zf b (m0+s) r : ℝ) + Zf b (m0+s) (r+1) ≤ m0 + s + 1 := by exact_mod_cast hlen' r
    have h9 := not_le.mp (hE r (by omega))
    have h10 := not_le.mp (hE (r+1) hrd)
    set t := tm b m0 (r+1) with htt
    have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
    have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
    have hl1 : J * √((d:ℝ)*(r+1)) ≤ (2 * J * √((d:ℝ)/m0)) * √((t + i : ℕ):ℝ) := by
      have : √((d:ℝ)*(r+1)) ≤ 2 * √((d:ℝ)/m0) * √((t + i : ℕ):ℝ) := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have h11 : (m0:ℝ) * (r+1) ≤ 4 * (t + i : ℕ) := by
          push_cast at htm ⊢
          have : (0:ℝ) ≤ i := Nat.cast_nonneg i
          linarith
        have e : (2:ℝ)^2 * ((d:ℝ)/m0) * ((t + i : ℕ):ℝ) = d * (4 * ((t + i : ℕ):ℝ) / m0) := by ring
        rw [e]
        apply mul_le_mul_of_nonneg_left _ hd0
        rw [le_div_iff₀ (by linarith)]; linarith
      nlinarith
    have hl2 : J * √((d:ℝ)*(((r+1:ℕ):ℝ)+1)) ≤ J * √(m0:ℝ) + J * √((d:ℝ)*(r+1)) := by
      have : √((d:ℝ)*(((r+1:ℕ):ℝ)+1)) ≤ √(m0:ℝ) + √((d:ℝ)*(r+1)) := by
        have h12 := Real.sqrt_nonneg ((d:ℝ)*(r+1))
        rw [Real.sqrt_le_left (by positivity)]
        have h13 := Real.sq_sqrt (show 0 ≤ (d:ℝ)*(r+1) by positivity)
        have h14 := Real.sq_sqrt (show 0 ≤ (m0:ℝ) by positivity)
        push_cast; nlinarith [mul_nonneg hq0 h12]
      nlinarith
    have : 0 ≤ J * √(m0:ℝ) := by positivity
    linarith [h4.2, h1.2]

theorem le_of_sq_aux (a b : ℝ) (hb : 0 ≤ b) (h : a^2 ≤ b^2) : a ≤ b := (le_abs_self a).trans (abs_le_of_sq_le_sq h hb)


theorem pow_exp_aux (T : ℕ) (J : ℝ) (hT : 0 < T) (hJ : 0 ≤ J) (hJT : 2 * J ≤ T) :
    1/(1 + 2*J/(T:ℝ))^T ≤ Real.exp (-J) := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hx : 2*J/(T:ℝ) ≤ 1 := by rw [div_le_one hT']; exact hJT
  have hx0 : 0 ≤ 2*J/(T:ℝ) := by positivity
  have h1 : Real.exp (J/T) ≤ 1 + 2*J/(T:ℝ) := by
    have h2 := Real.add_one_le_exp (-(J/T))
    have e : 2*J/(T:ℝ) = 2*(J/T) := by ring
    rw [e] at hx hx0 ⊢
    generalize J/(T:ℝ) = y at *
    have h3 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    have h4 := Real.exp_pos y
    have h5 : Real.exp y * (1 - y) ≤ 1 := by nlinarith
    have h6 : 1 ≤ (1 + 2*y) * (1-y) := by nlinarith
    by_contra h
    push Not at h
    nlinarith
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (Real.exp_pos _)
  calc Real.exp J = (Real.exp (J/T))^T := by rw [← Real.exp_nat_mul]; congr 1; field_simp
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1600000 in
theorem PAR (J q M D T S : ℝ) (hJ : 100 ≤ J) (hq : 0 ≤ q) (hqM : q^2 = M) (hM : 2 * J^5 ≤ M) (hD : 2 ≤ D) (hDM : J^5 * D ≤ M)
    (hT1 : T ≤ M * D / 4) (hT2 : M * D / 16 ≤ T) (hS : 0 ≤ S) (hS2 : S^2 = T) :
    100 * (J * q) ≤ M ∧ 100 ≤ J * q ∧ S ≤ M ∧ 4 * J ≤ T ∧ T / (4*J) ≤ (M/4)^2 ∧ (D/J)^2 ≤ T/(4*J) ∧ D ≤ M := by
  have hJ2 : 10000 ≤ J^2 := by nlinarith
  have hJ4 : 100000000 ≤ J^4 := by nlinarith [sq_nonneg (J^2 - 10000)]
  have hJ5 : 100 * J^4 ≤ J^5 := by nlinarith
  have hq2 : J^2 ≤ q := by
    apply le_of_sq_aux _ _ hq
    nlinarith
  have h1 : 100 * J ≤ q := by nlinarith
  have hDM' : D ≤ M := by nlinarith
  have hMD : M * D ≤ M * M := by nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_, ?_, ?_, ?_, hDM'⟩
  · apply le_of_sq_aux _ _ (by nlinarith)
    nlinarith
  · have h3 : J ≤ J^4 := by nlinarith
    nlinarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith
  · rw [div_pow, div_le_div_iff₀ (by positivity) (by linarith)]
    have h5 : 64 * J * D^2 ≤ M * D * J^2 := by
      have h6 : 64 * J * D ≤ M * J^2 := by
        have : J^5 * D * 1 ≤ M * J^2 := by
          apply mul_le_mul hDM (by linarith) zero_le_one (by nlinarith)
        have : 64 * J * D ≤ J^5 * D := by
          have : 64 * J ≤ J^5 := by nlinarith
          nlinarith
        linarith
      nlinarith
    nlinarith



set_option maxHeartbeats 3200000 in
theorem DOK_par (m0 d : ℕ) (J : ℝ) (hJ : 100 ≤ J) (hm : (m0:ℝ) ≤ Real.exp (J/100)) (hM : 2 * J^5 ≤ m0) (hd : 2 ≤ d)
    (hDM : J^5 * d ≤ m0) :
    ∃ P : DP, DOK P ∧ P.m0 = m0 ∧ P.h = (m0:ℝ)/4 ∧ P.T = m0*(d-1)/4 ∧
      (∀ t, P.Bd t = ((m0:ℝ)/2 + 2 + 4 * (J * √(m0:ℝ))) + (2 * J * √((d:ℝ)/m0)) * √(t:ℝ)) ∧
      (P.W : ℝ) ≥ J * √(m0:ℝ) ∧ P.C0 ≤ 2582 * J^2 * √(m0:ℝ) / d := by
  have hD : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hJ5p : 0 < J^5 := by positivity
  have hMpos : (0:ℝ) < m0 := by linarith
  have hq2 : √(m0:ℝ)^2 = m0 := Real.sq_sqrt hMpos.le
  have hq0 : 0 ≤ √(m0:ℝ) := Real.sqrt_nonneg _
  have hJ4 : (100:ℝ) ≤ J^5 := by
    have : J^1 ≤ J^5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hm0 : 1 ≤ m0 := by exact_mod_cast hMpos
  obtain ⟨T, hTdef⟩ : ∃ T, T = m0*(d-1)/4 := ⟨_, rfl⟩
  have hT1n : 4 * T ≤ m0 * (d-1) := by omega
  have hT2n : m0 * (d-1) < 4 * T + 4 := by omega
  have hT1r : (4:ℝ) * T ≤ m0 * (d-1) := by
    have : ((4 * T : ℕ):ℝ) ≤ ((m0 * (d-1) : ℕ):ℝ) := by exact_mod_cast hT1n
    push_cast [Nat.cast_sub (show 1 ≤ d by omega)] at this; exact this
  have hT2r : (m0:ℝ) * (d-1) < 4 * T + 4 := by
    have : ((m0 * (d-1) : ℕ):ℝ) < ((4 * T + 4 : ℕ):ℝ) := by exact_mod_cast hT2n
    push_cast [Nat.cast_sub (show 1 ≤ d by omega)] at this; exact this
  have hT1 : (T:ℝ) ≤ m0 * d / 4 := by nlinarith
  have hT2 : (m0:ℝ) * d / 16 ≤ T := by nlinarith
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := PAR J (√(m0:ℝ)) m0 d T (√(T:ℝ)) hJ hq0 hq2 hM hD hDM hT1 hT2
    (Real.sqrt_nonneg _) (Real.sq_sqrt (Nat.cast_nonneg T))
  have hTpos : (0:ℝ) < T := by linarith
  set u := J * √(m0:ℝ) with hu
  set ε := 2 * J * √((d:ℝ)/m0) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε2 : ε^2 ≤ 4 / J^3 := by
    rw [hε, mul_pow, Real.sq_sqrt (by positivity)]
    have : (d:ℝ)/m0 ≤ 1/J^5 := by
      rw [div_le_div_iff₀ hMpos hJ5p]; linarith
    calc (2*J)^2 * ((d:ℝ)/m0) ≤ (2*J)^2 * (1/J^5) := by gcongr
      _ = 4 / J^3 := by field_simp; ring
  have hε1 : ε ≤ 1 := by
    have : (4:ℝ)/J^3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : J^1 ≤ J^3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    apply le_of_sq_aux _ _ zero_le_one; linarith
  set A := √((T:ℝ)/(4*J)) with hA
  have hA2 : A^2 = (T:ℝ)/(4*J) := Real.sq_sqrt (by positivity)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hA1 : 1 ≤ A := by
    apply le_of_sq_aux _ _ hA0; rw [hA2, le_div_iff₀ (by linarith)]; linarith
  have hAM : A ≤ m0/4 := by apply le_of_sq_aux _ _ (by positivity); rw [hA2]; exact p5
  have hAd : d/J ≤ A := by apply le_of_sq_aux _ _ hA0; rw [hA2]; exact p6
  have hεT0 : 0 ≤ ε * √(T:ℝ) := by positivity
  have hεT : ε * √(T:ℝ) ≤ m0 := by nlinarith [Real.sqrt_nonneg (T:ℝ)]
  have hlogm : Real.log m0 ≤ J/100 := by
    rw [← Real.log_exp (J/100)]; exact Real.log_le_log hMpos hm
  have hWle : (m0:ℝ)/2 + 2 + 4*u + ε * √(T:ℝ) + 4 + 2 ≤ 2 * m0 := by linarith
  refine ⟨mkP m0 ⌈u⌉₊ T ((m0:ℝ)/4) ((m0:ℝ)/2 + 2 + 4*u) ε 4 A J (5*u), ?_, rfl, rfl, hTdef, fun t => rfl, Nat.le_ceil _, ?_⟩
  · have hWc : (⌈u⌉₊:ℝ) < u + 1 := Nat.ceil_lt_add_one (by linarith)
    refine mkP_ok _ _ _ _ _ _ _ _ _ _ hm0 (by exact_mod_cast hTpos) (by positivity) (by linarith) hε0 hε1 le_rfl hA1 (by linarith) (by linarith) ?_ ?_ (by linarith) (by linarith) (by linarith)
    · have h1 := Real.log_le_log (by linarith) hWle
      rw [Real.log_mul (by norm_num) hMpos.ne'] at h1
      have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      linarith
    · have h1 : Real.log T ≤ 2 * (J/100) := by
        have h2 : Real.log T ≤ Real.log ((m0:ℝ)^2) := by
          apply Real.log_le_log hTpos
          have h9 := mul_le_mul_of_nonneg_left p7 hMpos.le
          have h10 : 0 ≤ (m0:ℝ) * d := by positivity
          rw [pow_two]; linarith
        rw [Real.log_pow] at h2; push_cast at h2; linarith
      have h3 : 1 + Real.log T ≤ J/25 := by linarith
      have h4 : 0 ≤ 1 + Real.log T := by
        have : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
        linarith
      calc 6 * J * ε^2 * (1 + Real.log T) ≤ 6 * J * (4/J^3) * (J/25) := by gcongr
        _ = (24/25)/J := by field_simp; norm_num
        _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  · simp only [mkP]
    have hg : 1/(1 + 1/(2*A^2))^T ≤ Real.exp (-J) := by
      have e : 1/(2*A^2) = 2*J/(T:ℝ) := by rw [hA2]; field_simp; ring
      rw [e]; exact pow_exp_aux T J (by exact_mod_cast hTpos) (by linarith) (by linarith)
    have hg2 : Real.exp (-J) ≤ 1/m0 := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le hMpos
      exact hm.trans (Real.exp_le_exp.mpr (by linarith))
    have hd0 : (0:ℝ) < d := by linarith
    have hQ1 : ((m0:ℝ)/2 + 2 + 4*u + ε * √(T:ℝ) + 4 + 2)/A^2 ≤ 128 * J / d := by
      calc _ ≤ (2 * m0)/A^2 := by gcongr
        _ = 8 * J * m0 / T := by rw [hA2]; field_simp; ring
        _ ≤ 8 * J * m0 / (m0 * d / 16) := by gcongr
        _ = _ := by field_simp; ring
    have hQ2 : 1/A ≤ J/d := by
      calc 1/A ≤ 1/(d/J) := one_div_le_one_div_of_le (by positivity) hAd
        _ = J/d := by rw [one_div_div]
    have h5 : 4 * (((m0:ℝ)/2 + 2 + 4*u + ε * √(T:ℝ) + 4 + 2)/A^2 + 1/A) * (5*u) ≤ 4 * (128*J/d + J/d) * (5*u) := by gcongr
    have h6 : 1/(m0:ℝ) ≤ J^2 * √(m0:ℝ) / d := by
      rw [div_le_div_iff₀ hMpos hd0]
      have hq1 : 1 ≤ √(m0:ℝ) := by
        apply le_of_sq_aux _ _ hq0; rw [hq2]; linarith
      have : 1 ≤ J^2 := by nlinarith
      have : 1 ≤ J^2 * √(m0:ℝ) := by nlinarith
      nlinarith
    have e : 4 * (128*J/d + J/d) * (5*u) = 2580 * (J^2 * √(m0:ℝ) / d) := by rw [hu]; field_simp; ring
    rw [e] at h5
    have e2 : 2582 * J^2 * √(m0:ℝ) / d = 2582 * (J^2 * √(m0:ℝ) / d) := by ring
    rw [e2]; linarith

set_option maxHeartbeats 800000 in
theorem BLOCK (J H m0 d : ℕ) (x : ℤ) (hJ : 100 ≤ J) (hm : (m0:ℝ) ≤ Real.exp ((J:ℝ)/100)) (hH : 2 * J^5 ≤ H)
    (h1 : H ≤ m0) (h2 : m0 < 2 * H) (hd : d = H / J^5) :
    fm (ℤ × ℕ) {e | ∃ s < d, ∀ σ, Prof (side e x σ) (m0+s) (m0+s+1)} ≤ ENNReal.ofReal (10^8 * (J:ℝ)^14 / H) := by
  have hJ' : (100:ℝ) ≤ J := by exact_mod_cast hJ
  have hJ5 : 0 < J^5 := by positivity
  have hd2 : 2 ≤ d := by rw [hd, Nat.le_div_iff_mul_le hJ5]; exact hH
  have hdH : J^5 * d ≤ H := by rw [hd]; exact Nat.mul_div_le _ _
  have hHd : H < J^5 * (d + 1) := by rw [hd]; exact Nat.lt_mul_div_succ _ hJ5
  have hHpos : 0 < H := by omega
  have hH' : (0:ℝ) < H := by exact_mod_cast hHpos
  have hMr : 2 * (J:ℝ)^5 ≤ m0 := by exact_mod_cast hH.trans h1
  have hDr : (J:ℝ)^5 * d ≤ m0 := by exact_mod_cast hdH.trans h1
  have hDr2 : (2:ℝ) ≤ d := by exact_mod_cast hd2
  have hHdr : (H:ℝ) ≤ J^5 * (d+1) := by exact_mod_cast hHd.le
  have h1r : (H:ℝ) ≤ m0 := by exact_mod_cast h1
  have h2r : (m0:ℝ) ≤ 2 * H := by exact_mod_cast h2.le
  have hJ5r : (1:ℝ) ≤ (J:ℝ)^5 := one_le_pow₀ (by linarith)
  have hdm : (d:ℝ) ≤ m0 := by nlinarith
  have hdmn : d ≤ m0 := by exact_mod_cast hdm
  have hm1 : (1:ℝ) ≤ m0 := by linarith
  obtain ⟨P, ok, hPm, hPh, hPT, hPB, hPW, hPC⟩ := DOK_par m0 d J hJ' hm hMr hd2 hDr
  let S : Finset (Bool × ℕ × ℕ) := Finset.univ ×ˢ (Finset.range d ×ˢ Finset.range d)
  have hsub : {e | ∃ s < d, ∀ σ, Prof (side e x σ) (m0+s) (m0+s+1)} ⊆
      ({e | ¬ Bal e x J d (2*m0)} ∪ ⋃ b ∈ S, {e | Prof (side e x b.1) (m0+b.2.1) (2*m0) ∧ 2 * (Zf (side e x b.1) (m0+b.2.1) b.2.2 : ℝ) ≤ 2 * Zf (side e x b.1) m0 b.2.2 + b.2.1 - 2 * ((J:ℝ) * √((d:ℝ)*(b.2.2+1)))}) ∪
      {e | (∀ σ, Prof (side e x σ) P.m0 (2*m0) ∧ CB P (side e x σ)) ∧ Close P (Tc (fun i => e (x, i)) P.m0)} := by
    rintro e ⟨s, hs, hP⟩
    have hPw : ∀ σ, Prof (side e x σ) (m0+s) (2*m0) := by
      intro σ r; obtain ⟨l, a, b⟩ := hP σ r; exact ⟨l, by omega, b⟩
    by_cases hB : Bal e x J d (2*m0)
    · by_cases hE : ∀ σ r, r + 1 ≤ d → ¬ (2 * (Zf (side e x σ) (m0+s) r : ℝ) ≤ 2 * Zf (side e x σ) m0 r + s - 2 * ((J:ℝ) * √((d:ℝ)*(r+1))))
      · right
        refine ⟨fun σ => ⟨by rw [hPm]; exact Prof_mono (by omega) (hPw σ), CB_good e x m0 s d J P (by linarith) (by omega) hd2 hdmn hs hP hB hE hPm hPh hPT hPB σ⟩, ?_⟩
        have h3 := abs_le.mp (hB true 0 (by omega) m0 (by omega))
        have e1 : side e x true 0 = fun i => e (x, i) := by rw [side_true]; simp
        rw [e1] at h3
        unfold Close; rw [hPm]
        constructor
        · have : (m0:ℝ) ≤ 2 * (Tc (fun i => e (x, i)) m0 : ℝ) + P.W := by linarith [h3.1]
          exact_mod_cast this
        · have : 2 * (Tc (fun i => e (x, i)) m0 : ℝ) ≤ m0 + P.W := by linarith [h3.2]
          exact_mod_cast this
      · left; right
        push Not at hE
        obtain ⟨σ, r, hr, hE⟩ := hE
        simp only [Set.mem_iUnion]
        exact ⟨(σ, s, r), by simp [S]; omega, hPw σ, hE⟩
    · left; left; exact hB
  have hC0 := ok.C0nn
  have b1 := Bal_bd x J (by linarith) d (2*m0)
  have b2 := union_bd (fm (ℤ × ℕ)) S (fun b => {e | Prof (side e x b.1) (m0+b.2.1) (2*m0) ∧ 2 * (Zf (side e x b.1) (m0+b.2.1) b.2.2 : ℝ) ≤ 2 * Zf (side e x b.1) m0 b.2.2 + b.2.1 - 2 * ((J:ℝ) * √((d:ℝ)*(b.2.2+1)))})
    (Real.exp (1 - (J:ℝ)/2)) (Real.exp_pos _).le (by
      rintro ⟨σ, s, r⟩ hb
      simp only [S, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and] at hb
      exact E_tail m0 s d r (by omega) (by omega) (by omega) hd2 x σ _ J (by linarith)) (2 * (d * d)) (by simp [S])
  have b3 := D_bound P ok x (2*m0)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add b1 b2)) b3).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hexp : (m0:ℝ)^3 * Real.exp (-((J:ℝ)/2)) ≤ 1 := by
    have h3 : (m0:ℝ)^3 ≤ (Real.exp ((J:ℝ)/100))^3 := by gcongr
    rw [← Real.exp_nat_mul] at h3
    calc _ ≤ Real.exp ((3:ℕ) * ((J:ℝ)/100)) * Real.exp (-((J:ℝ)/2)) := by gcongr
      _ = Real.exp ((3:ℕ) * ((J:ℝ)/100) + -((J:ℝ)/2)) := by rw [Real.exp_add]
      _ ≤ 1 := by rw [Real.exp_le_one_iff]; push_cast; linarith
  have hE0 := Real.exp_pos (-((J:ℝ)/2))
  have hx1 : (m0:ℝ)^2 * Real.exp (-((J:ℝ)/2)) ≤ 1/H := by
    have : (m0:ℝ)^2 * Real.exp (-((J:ℝ)/2)) ≤ 1/m0 := by rw [le_div_iff₀ (by linarith)]; linarith
    exact this.trans (one_div_le_one_div_of_le hH' h1r)
  have hx2 : Real.exp (-((J:ℝ)^2/2)) ≤ Real.exp (-((J:ℝ)/2)) := Real.exp_le_exp.mpr (by nlinarith)
  have hx3 : Real.exp (1 - (J:ℝ)/2) ≤ 3 * Real.exp (-((J:ℝ)/2)) := by
    rw [sub_eq_add_neg, Real.exp_add]
    have := Real.exp_one_lt_d9
    gcongr; linarith
  have t1 : (2 * ((d:ℝ)+1) * (((2*m0:ℕ):ℝ)+1)) * (2 * Real.exp (-((J:ℝ)^2/2))) ≤ 24 * (1/H) := by
    calc _ ≤ (2 * ((m0:ℝ)+m0) * (2*m0+m0)) * (2 * Real.exp (-((J:ℝ)/2))) := by push_cast; gcongr
      _ = 24 * ((m0:ℝ)^2 * Real.exp (-((J:ℝ)/2))) := by ring
      _ ≤ _ := by gcongr
  have t2 : 2 * ((d:ℝ) * d) * Real.exp (1 - (J:ℝ)/2) ≤ 6 * (1/H) := by
    calc _ ≤ 2 * ((m0:ℝ) * m0) * (3 * Real.exp (-((J:ℝ)/2))) := by gcongr
      _ = 6 * ((m0:ℝ)^2 * Real.exp (-((J:ℝ)/2))) := by ring
      _ ≤ _ := by gcongr
  have t3 : P.C0 * P.C0 ≤ 54000000 * ((J:ℝ)^14 / H) := by
    have hd0 : (0:ℝ) < d := by linarith
    calc P.C0 * P.C0 ≤ (2582 * (J:ℝ)^2 * √(m0:ℝ) / d) * (2582 * (J:ℝ)^2 * √(m0:ℝ) / d) := by gcongr
      _ = 6666724 * (J:ℝ)^4 * (√(m0:ℝ))^2 / d^2 := by ring
      _ = 6666724 * (J:ℝ)^4 * m0 / d^2 := by rw [Real.sq_sqrt (by linarith)]
      _ ≤ 6666724 * (J:ℝ)^4 * (2*H) / d^2 := by gcongr
      _ ≤ 54000000 * ((J:ℝ)^14 / H) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hH']
        have h5 : (H:ℝ) ≤ J^5 * (2*d) := hHdr.trans (by gcongr; linarith)
        have h6 : (H:ℝ)^2 ≤ (J^5 * (2*d))^2 := by gcongr
        calc 6666724 * (J:ℝ)^4 * (2*H) * H = 13333448 * (J:ℝ)^4 * (H:ℝ)^2 := by ring
          _ ≤ 13333448 * (J:ℝ)^4 * (J^5 * (2*d))^2 := by gcongr
          _ = 53333792 * ((J:ℝ)^14 * d^2) := by ring
          _ ≤ 54000000 * ((J:ℝ)^14 * d^2) := by gcongr; norm_num
          _ = _ := by ring
  have t4 : 1/(H:ℝ) ≤ (J:ℝ)^14/H := by gcongr; exact one_le_pow₀ (by linarith)
  have e : 10^8 * (J:ℝ)^14 / H = 10^8 * ((J:ℝ)^14 / H) := by ring
  have hz : 0 ≤ (J:ℝ)^14/H := by positivity
  rw [e]; linarith


theorem MK {α β : Type} [MeasurableSpace α] (μ : Measure α) (S : Finset β) (E : β → Set α) (K : ENNReal)
    (hK0 : K ≠ 0) (hKt : K ≠ ⊤) [∀ ω, DecidablePred (fun x => ω ∈ E x)] :
    μ {ω | K ≤ ((S.filter (fun x => ω ∈ E x)).card : ENNReal)} ≤ (∑ x ∈ S, μ (E x)) / K := by
  let f : α → ENNReal := fun ω => ∑ x ∈ S, (toMeasurable μ (E x)).indicator 1 ω
  have hf : Measurable f := Finset.measurable_sum _ (fun x _ => measurable_one.indicator (measurableSet_toMeasurable _ _))
  have h1 := mul_meas_ge_le_lintegral (μ := μ) hf K
  have h2 : ∫⁻ ω, f ω ∂μ = ∑ x ∈ S, μ (E x) := by
    simp only [f]
    rw [lintegral_finset_sum _ (fun x _ => measurable_one.indicator (measurableSet_toMeasurable _ _))]
    apply Finset.sum_congr rfl
    intro x _
    rw [lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
  rw [h2] at h1
  rw [ENNReal.le_div_iff_mul_le (Or.inl hK0) (Or.inl hKt), mul_comm]
  refine le_trans (mul_le_mul_right (measure_mono ?_) K) h1
  intro ω hω
  refine le_trans (show K ≤ _ from hω) ?_
  simp only [f]
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_le_sum
  intro x _
  by_cases h : ω ∈ E x
  · rw [if_pos h, Set.indicator_of_mem (subset_toMeasurable _ _ h)]; simp
  · rw [if_neg h]; simp

theorem fav_walk (e : ℤ × ℕ → Bool) (T : ℕ) (x : ℤ) (J : ℝ) (hJ : 1 ≤ J)
    (hR : ∀ i ≤ T, |(position (wbit e) i : ℝ)| ≤ J * √(i:ℝ)) (hx : x ∈ favourites (wbit e) T) :
    ∃ m ≤ T, |(x:ℝ)| ≤ 3 * J^2 * (m+1) ∧ ∀ σ, Prof (side e x σ) m (m+1) := by
  set ω := wbit e with hω
  simp only [favourites, Finset.mem_filter] at hx
  obtain ⟨hx1, hx2⟩ := hx
  set V := (Finset.range (T+1)).filter (fun k => position ω k = x) with hV
  have hVne : V.Nonempty := by
    obtain ⟨k, hk, hk2⟩ := Finset.mem_image.mp hx1
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hk2⟩⟩
  set t := V.max' hVne with ht
  have htV := V.max'_mem hVne
  rw [← ht] at htV
  obtain ⟨htT, htx⟩ := Finset.mem_filter.mp htV
  rw [Finset.mem_range] at htT
  have hins : V = insert t ((Finset.range t).filter (fun k => position ω k = x)) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hk
      have h1 := V.le_max' k hk
      rw [← ht] at h1
      rcases Nat.lt_or_eq_of_le h1 with h2 | h2
      · right; exact ⟨h2, (Finset.mem_filter.mp hk).2⟩
      · left; exact h2
    · rintro (h | ⟨h1, h2⟩)
      · rw [h]; exact htV
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2⟩
  have hpos : (wrun e t).1 = x := by rw [wpos]; exact htx
  set m := (wrun e t).2 x with hm
  have hmc : m = ((Finset.range t).filter (fun k => position ω k = x)).card := wcnt e t x
  have hLx : localTime ω T x = m + 1 := by
    show V.card = _
    rw [hins, Finset.card_insert_of_notMem (by simp), hmc]
  have hsup : ∀ y ∈ (Finset.range (T+1)).image (position ω), localTime ω T y ≤ m + 1 := by
    intro y hy
    rw [← hLx, hx2]
    exact Finset.le_sup (f := localTime ω T) hy
  have hmt : m ≤ t := by
    rw [hmc]; exact (Finset.card_filter_le _ _).trans (by simp)
  refine ⟨m, by omega, ?_, ?_⟩
  · set s := √(T:ℝ) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s^2 = T := Real.sq_sqrt (Nat.cast_nonneg T)
    have hB0 : 0 ≤ J * s := by positivity
    have hRT : ∀ i ≤ T, |(position ω i : ℝ)| ≤ J * s := by
      intro i hi
      refine (hR i hi).trans ?_
      have : √(i:ℝ) ≤ s := Real.sqrt_le_sqrt (by exact_mod_cast hi)
      gcongr
    have hxs : |(x:ℝ)| ≤ J * s := by rw [← htx]; exact hRT t (by omega)
    have hcard : ((Finset.range (T+1)).image (position ω)).card ≤ 2 * ⌊J*s⌋₊ + 1 := by
      have h1 : (Finset.range (T+1)).image (position ω) ⊆ Finset.Icc (-(⌊J*s⌋₊:ℤ)) (⌊J*s⌋₊:ℤ) := by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
        have h2 := hRT k (by rw [Finset.mem_range] at hk; omega)
        have h3 : (position ω k).natAbs ≤ ⌊J*s⌋₊ := by
          apply Nat.le_floor
          rw [Nat.cast_natAbs]; push_cast; exact h2
        rw [Finset.mem_Icc]; omega
      refine (Finset.card_le_card h1).trans ?_
      rw [Int.card_Icc]; omega
    have hsum : T + 1 ≤ (2 * ⌊J*s⌋₊ + 1) * (m+1) := by
      have h1 := Finset.card_eq_sum_card_image (position ω) (Finset.range (T+1))
      rw [Finset.card_range] at h1
      rw [h1]
      refine (Finset.sum_le_card_nsmul _ _ (m+1) hsup).trans ?_
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ hcard
    have hsum' : (T:ℝ) + 1 ≤ (2 * (J*s) + 1) * (m+1) := by
      have h1 : ((T + 1 : ℕ):ℝ) ≤ (((2 * ⌊J*s⌋₊ + 1) * (m+1) : ℕ):ℝ) := by exact_mod_cast hsum
      push_cast at h1
      have h2 := Nat.floor_le hB0
      refine h1.trans ?_
      gcongr
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have hs3 : s ≤ 3 * J * (m+1) := by
      by_contra hcon
      push Not at hcon
      have h1 : 1 ≤ s := by nlinarith
      have h2 : 3 * J * (m+1) * s ≤ s * s := by gcongr
      have h3 : (m:ℝ)+1 ≤ J * (m+1) * s := by
        have : 1 ≤ J * s := by nlinarith
        nlinarith
      nlinarith
    calc |(x:ℝ)| ≤ J * s := hxs
      _ ≤ J * (3 * J * (m+1)) := by gcongr
      _ = _ := by ring
  · intro σ
    have h1 := walk_prof e t (m+1) σ (by
      intro y hy
      by_cases hy2 : y ∈ (Finset.range (T+1)).image (position ω)
      · refine le_trans ?_ (hsup y hy2)
        rw [wcnt]
        apply Finset.card_le_card
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        exact ⟨by omega, hk.2⟩
      · rw [wcnt, Finset.card_eq_zero.mpr]
        · omega
        · rw [Finset.filter_eq_empty_iff]
          intro k hk h
          apply hy2
          rw [Finset.mem_range] at hk
          exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), h⟩)
    rw [hpos] at h1
    exact h1


theorem pos_congr (ω ω' : ℕ → Bool) (n : ℕ) (h : ∀ i < n, ω i = ω' i) : ∀ i ≤ n, position ω i = position ω' i := by
  intro i hi
  unfold position
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [h k (by omega)]

theorem fav_congr (ω ω' : ℕ → Bool) (T : ℕ) (h : ∀ i ≤ T, position ω i = position ω' i) : favourites ω T = favourites ω' T := by
  have h1 : ∀ x, localTime ω T x = localTime ω' T x := by
    intro x
    unfold localTime
    congr 1
    apply Finset.filter_congr
    intro k hk
    rw [Finset.mem_range] at hk
    rw [h k (by omega)]
  have h2 : (Finset.range (T+1)).image (position ω) = (Finset.range (T+1)).image (position ω') := by
    apply Finset.image_congr
    intro k hk
    exact h k (by have := Finset.mem_range.mp (Finset.mem_coe.mp hk); omega)
  have h3 : localTime ω T = localTime ω' T := funext h1
  unfold favourites
  simp only [h2, h3]

theorem pos_SS (ω : ℕ → Bool) (i : ℕ) : (position ω i : ℝ) = SS (fun j => j) ω i := by
  unfold position SS; push_cast; rfl

def Rg (J : ℝ) (n : ℕ) (ω : ℕ → Bool) : Prop := ∀ i ≤ n, |(position ω i : ℝ)| ≤ J * √(i:ℝ)
def EE (J : ℝ) (n : ℕ) (x : ℤ) : Set (ℕ → Bool) := {ω | Rg J n ω ∧ ∃ T ≤ n, x ∈ favourites ω T}

theorem Rg_bd (J : ℝ) (hJ : 0 ≤ J) (n : ℕ) :
    fairBits {ω | ¬ Rg J n ω} ≤ ENNReal.ofReal (((n:ℝ)+1) * (2 * Real.exp (-(J^2/2)))) := by
  have h1 : {ω | ¬ Rg J n ω} ⊆ ⋃ i ∈ Finset.range (n+1), {ω | J * √(i:ℝ) < |SS (fun j => j) ω i|} := by
    intro ω h
    simp only [Rg, Set.mem_setOf_eq] at h
    push Not at h
    obtain ⟨i, hi, h⟩ := h
    simp only [Set.mem_iUnion]
    refine ⟨i, by simp; omega, ?_⟩
    rw [pos_SS] at h; exact h
  refine (measure_mono h1).trans (union_bd _ _ _ _ (by positivity) ?_ _ (by simp))
  intro i _
  exact hoef (ι := ℕ) (fun j => j) (fun a b h => h) i J hJ

theorem EE_bd (j J : ℕ) (hJ : J = 100 * (j+1)) (x : ℤ) (hx : 12 * (J:ℝ)^7 < |(x:ℝ)|) :
    fairBits (EE J (2^j) x) ≤ ENNReal.ofReal (∑ p ∈ Finset.range (j+1) ×ˢ Finset.range (2*J^5),
      if |(x:ℝ)| ≤ 6 * (J:ℝ)^2 * 2^p.1 then 10^8 * (J:ℝ)^14 / 2^p.1 else 0) := by
  have hJ1 : 100 ≤ J := by omega
  have hJr : (100:ℝ) ≤ J := by exact_mod_cast hJ1
  have hJ5 : 0 < J^5 := by positivity
  refine (transfer wcell wstep (0, fun _ => 0) winj (2^j) (EE J (2^j) x) ?_).trans ?_
  · rintro ω ω' h ⟨h1, T, hT, h2⟩
    have hp := pos_congr ω ω' _ h
    refine ⟨fun i hi => by rw [← hp i hi]; exact h1 i hi, T, hT, ?_⟩
    rw [← fav_congr ω ω' T (fun i hi => hp i (by omega))]; exact h2
  rw [ENNReal.ofReal_sum_of_nonneg (by intro p _; split_ifs <;> positivity)]
  let Bd : ℕ × ℕ → Set (ℤ × ℕ → Bool) := fun p => {e | |(x:ℝ)| ≤ 6 * (J:ℝ)^2 * 2^p.1 ∧ 2*J^5 ≤ 2^p.1 ∧
      2^p.1 + (2^p.1/J^5)*p.2 < 2 * 2^p.1 ∧ 2^p.1 + (2^p.1/J^5)*p.2 ≤ 2^j ∧
      ∃ s < 2^p.1/J^5, ∀ σ, Prof (side e x σ) ((2^p.1 + (2^p.1/J^5)*p.2)+s) ((2^p.1 + (2^p.1/J^5)*p.2)+s+1)}
  have hsub : {e | (fun i => e (wcell (run wcell wstep (0, fun _ => 0) e i))) ∈ EE J (2^j) x} ⊆
      ⋃ p ∈ Finset.range (j+1) ×ˢ Finset.range (2*J^5), Bd p := by
    rintro e ⟨h1, T, hT, h2⟩
    obtain ⟨m, hm, hxm, hP⟩ := fav_walk e T x J (by linarith) (fun i hi => h1 i (by omega)) h2
    have hmbig : 4 * J^5 ≤ m := by
      by_contra hcon
      have h3 : m + 1 ≤ 4 * J^5 := by omega
      have h4 : (m:ℝ) + 1 ≤ 4 * (J:ℝ)^5 := by exact_mod_cast h3
      have h5 : 3 * (J:ℝ)^2 * (m+1) ≤ 3 * (J:ℝ)^2 * (4 * (J:ℝ)^5) := by gcongr
      have h6 : 3 * (J:ℝ)^2 * (4 * (J:ℝ)^5) = 12 * (J:ℝ)^7 := by ring
      linarith
    have hm0 : m ≠ 0 := by omega
    set h := Nat.log 2 m with hh
    have hlog1 : 2^h ≤ m := Nat.pow_log_le_self 2 hm0
    have hlog2 : m < 2 * 2^h := by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) m
      rw [Nat.succ_eq_add_one, pow_succ, ← hh] at this; omega
    have hhj : h < j + 1 := by
      have : 2^h ≤ 2^j := by omega
      have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
      omega
    set H := 2^h with hH
    have hHJ : 2 * J^5 ≤ H := by omega
    set d := H / J^5 with hd
    have hd2 : 2 ≤ d := by rw [hd, Nat.le_div_iff_mul_le hJ5]; exact hHJ
    have hHd : H < J^5 * (d+1) := by rw [hd]; exact Nat.lt_mul_div_succ _ hJ5
    set i := (m - H) / d with hi
    have hdm : d * i + (m - H) % d = m - H := Nat.div_add_mod _ _
    have hmod : (m-H) % d < d := Nat.mod_lt _ (by omega)
    have hiJ : i < 2 * J^5 := by
      rw [hi, Nat.div_lt_iff_lt_mul (by omega)]
      have : J^5 * (d+1) ≤ 2 * J^5 * d := by nlinarith
      omega
    simp only [Set.mem_iUnion]
    refine ⟨(h, i), by simp only [Finset.mem_product, Finset.mem_range]; exact ⟨hhj, hiJ⟩, ?_, hHJ, ?_, ?_, (m-H) % d, hmod, ?_⟩
    · have h4 : (m:ℝ) + 1 ≤ 2 * 2^h := by exact_mod_cast (by omega : m + 1 ≤ 2 * 2^h)
      have h5 : 3 * (J:ℝ)^2 * (m+1) ≤ 3 * (J:ℝ)^2 * (2 * 2^h) := by gcongr
      show |(x:ℝ)| ≤ 6 * (J:ℝ)^2 * 2^h
      linarith
    · show H + d * i < 2 * H
      omega
    · show H + d * i ≤ 2^j
      omega
    · show ∀ σ, Prof (side e x σ) ((H + d*i) + (m-H)%d) ((H + d*i) + (m-H)%d + 1)
      have e1 : (H + d*i) + (m-H)%d = m := by omega
      rw [e1]; exact hP
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum ?_))
  rintro ⟨h, i⟩ _
  by_cases hc : |(x:ℝ)| ≤ 6 * (J:ℝ)^2 * 2^h ∧ 2*J^5 ≤ 2^h ∧ 2^h + (2^h/J^5)*i < 2 * 2^h ∧ 2^h + (2^h/J^5)*i ≤ 2^j
  · obtain ⟨c1, c2, c3, c4⟩ := hc
    simp only
    rw [if_pos c1]
    have hexp : ((2^h + (2^h/J^5)*i : ℕ):ℝ) ≤ Real.exp ((J:ℝ)/100) := by
      have h3 : ((2^h + (2^h/J^5)*i : ℕ):ℝ) ≤ 2^j := by exact_mod_cast c4
      have h4 : (2:ℝ)^j ≤ (Real.exp 1)^j := by
        gcongr; have := Real.add_one_le_exp 1; linarith
      have h5 : (Real.exp 1)^j ≤ Real.exp ((J:ℝ)/100) := by
        rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; rw [hJ]; push_cast; linarith
      linarith
    have := BLOCK J (2^h) (2^h + (2^h/J^5)*i) (2^h/J^5) x hJ1 hexp c2 (by omega) c3 rfl
    push_cast at this
    refine le_trans (measure_mono ?_) this
    rintro e ⟨_, _, _, _, h5⟩
    exact h5
  · have : Bd (h, i) = ∅ := by
      ext e
      simp only [Bd, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨c1, c2, c3, c4, _⟩
      exact hc ⟨c1, c2, c3, c4⟩
    rw [this]; simp


theorem SUMB (j J : ℕ) (hJ : J = 100 * (j+1)) (S : Finset ℤ) :
    ∑ x ∈ S, ∑ p ∈ Finset.range (j+1) ×ˢ Finset.range (2*J^5),
      (if |(x:ℝ)| ≤ 6 * (J:ℝ)^2 * 2^p.1 then 10^8 * (J:ℝ)^14 / 2^p.1 else 0) ≤ 2600000000 * (J:ℝ)^22 := by
  have hJ1 : 100 ≤ J := by omega
  have hJr : (100:ℝ) ≤ J := by exact_mod_cast hJ1
  have hjJ : (j:ℝ) + 1 ≤ J := by exact_mod_cast (by omega : j + 1 ≤ J)
  rw [Finset.sum_comm]
  have h1 : ∀ p ∈ Finset.range (j+1) ×ˢ Finset.range (2*J^5), ∑ x ∈ S,
      (if |(x:ℝ)| ≤ 6 * (J:ℝ)^2 * 2^p.1 then 10^8 * (J:ℝ)^14 / 2^p.1 else 0) ≤ 1300000000 * (J:ℝ)^16 := by
    intro p _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    set R := 6 * (J:ℝ)^2 * 2^p.1 with hR
    have h2p : (1:ℝ) ≤ 2^p.1 := one_le_pow₀ (by norm_num)
    have hR1 : 1 ≤ (J:ℝ)^2 * 2^p.1 := by
      have : 1 ≤ (J:ℝ)^2 := one_le_pow₀ (by linarith)
      nlinarith
    have hR0 : 0 ≤ R := by positivity
    have hc : ((S.filter (fun x : ℤ => |(x:ℝ)| ≤ R)).card : ℝ) ≤ 13 * ((J:ℝ)^2 * 2^p.1) := by
      have h3 : S.filter (fun x : ℤ => |(x:ℝ)| ≤ R) ⊆ Finset.Icc (-(⌊R⌋₊:ℤ)) (⌊R⌋₊:ℤ) := by
        intro y hy
        have h2 := (Finset.mem_filter.mp hy).2
        have h3 : y.natAbs ≤ ⌊R⌋₊ := by
          apply Nat.le_floor
          rw [Nat.cast_natAbs]; push_cast; exact h2
        rw [Finset.mem_Icc]; omega
      have h4 := Finset.card_le_card h3
      rw [Int.card_Icc] at h4
      have h5 : (S.filter (fun x : ℤ => |(x:ℝ)| ≤ R)).card ≤ 2 * ⌊R⌋₊ + 1 := by omega
      have h6 : ((S.filter (fun x : ℤ => |(x:ℝ)| ≤ R)).card : ℝ) ≤ 2 * (⌊R⌋₊:ℝ) + 1 := by exact_mod_cast h5
      have h7 := Nat.floor_le hR0
      linarith
    calc _ ≤ (13 * ((J:ℝ)^2 * 2^p.1)) * (10^8 * (J:ℝ)^14 / 2^p.1) := by gcongr
      _ = _ := by field_simp; norm_num
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul, Finset.card_product, Finset.card_range, Finset.card_range]
  push_cast
  calc ((j:ℝ)+1) * (2 * (J:ℝ)^5) * (1300000000 * (J:ℝ)^16) ≤ (J:ℝ) * (2 * (J:ℝ)^5) * (1300000000 * (J:ℝ)^16) := by gcongr
    _ = _ := by ring

theorem PERJ (j J : ℕ) (hJ : J = 100 * (j+1)) :
    fairBits {ω | 2 * J^27 < distinctCount ω (2^j)} ≤ ENNReal.ofReal (5 / ((j:ℝ)+1)^2) := by
  classical
  have hJ1 : 100 ≤ J := by omega
  have hJr : (100:ℝ) ≤ J := by exact_mod_cast hJ1
  let S : Finset ℤ := (Finset.Icc (-((J*2^j:ℕ):ℤ)) ((J*2^j:ℕ):ℤ)).filter (fun x => 12 * (J:ℝ)^7 < |(x:ℝ)|)
  have hsub : {ω | 2 * J^27 < distinctCount ω (2^j)} ⊆ {ω | ¬ Rg J (2^j) ω} ∪
      {ω | ((J^27:ℕ):ENNReal) ≤ ((S.filter (fun x => ω ∈ EE J (2^j) x)).card : ENNReal)} := by
    intro ω hω
    by_cases hR : Rg J (2^j) ω
    · right
      have h1 : (Finset.range (2^j+1)).biUnion (favourites ω) ⊆
          Finset.Icc (-((12*J^7:ℕ):ℤ)) ((12*J^7:ℕ):ℤ) ∪ S.filter (fun x => ω ∈ EE J (2^j) x) := by
        intro x hx
        obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp hx
        rw [Finset.mem_range] at hT
        have hxE : ω ∈ EE J (2^j) x := ⟨hR, T, by omega, hxT⟩
        rw [Finset.mem_union]
        by_cases hsm : 12 * (J:ℝ)^7 < |(x:ℝ)|
        · right
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hsm⟩, hxE⟩
          obtain ⟨k, hk, hk2⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hxT).1
          rw [Finset.mem_range] at hk
          have h2 := hR k (by omega)
          rw [hk2] at h2
          have h3 : √(k:ℝ) ≤ 2^j := by
            rw [Real.sqrt_le_left (by positivity)]
            have h4 : (k:ℝ) ≤ 2^j := by exact_mod_cast (by omega : k ≤ 2^j)
            have h5 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
            nlinarith
          have h6 : |(x:ℝ)| ≤ ((J*2^j:ℕ):ℝ) := by push_cast; exact h2.trans (by gcongr)
          rw [Finset.mem_Icc]
          exact abs_le.mp (by exact_mod_cast h6)
        · left
          push Not at hsm
          have h6 : |(x:ℝ)| ≤ ((12*J^7:ℕ):ℝ) := by push_cast; exact hsm
          rw [Finset.mem_Icc]
          exact abs_le.mp (by exact_mod_cast h6)
      have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
      rw [Int.card_Icc] at h2
      have h3 : 2 * J^27 < ((Finset.range (2^j+1)).biUnion (favourites ω)).card := hω
      have h4 : 24 * J^7 + 1 ≤ J^27 := by
        have h5 : J^27 = J^20 * J^7 := by ring
        have h6 : 100 ≤ J^20 := le_trans hJ1 (Nat.le_self_pow (by norm_num) J)
        have h7 : 1 ≤ J^7 := Nat.one_le_pow _ _ (by omega)
        rw [h5]; nlinarith
      show ((J^27:ℕ):ENNReal) ≤ _
      exact_mod_cast (by omega : J^27 ≤ (S.filter (fun x => ω ∈ EE J (2^j) x)).card)
    · left; exact hR
  have b1 := Rg_bd J (by linarith) (2^j)
  have hKpos : 0 < J^27 := by positivity
  have b2 := MK fairBits S (EE J (2^j)) ((J^27:ℕ):ENNReal) (by exact_mod_cast hKpos.ne') (ENNReal.natCast_ne_top _)
  have b3 : ∑ x ∈ S, fairBits (EE J (2^j) x) ≤ ENNReal.ofReal (2600000000 * (J:ℝ)^22) := by
    refine (Finset.sum_le_sum (fun x hx => EE_bd j J hJ x (Finset.mem_filter.mp hx).2)).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (by intro x _; apply Finset.sum_nonneg; intro p _; split_ifs <;> positivity)]
    exact ENNReal.ofReal_le_ofReal (SUMB j J hJ S)
  have b4 : (∑ x ∈ S, fairBits (EE J (2^j) x)) / ((J^27:ℕ):ENNReal) ≤ ENNReal.ofReal (2600000000 * (J:ℝ)^22 / (J:ℝ)^27) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    have : ENNReal.ofReal ((J:ℝ)^27) = ((J^27:ℕ):ENNReal) := by
      rw [← ENNReal.ofReal_natCast]; push_cast; rfl
    rw [this]
    gcongr
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add b1 (b2.trans b4)).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hjr : (J:ℝ) = 100 * ((j:ℝ)+1) := by rw [hJ]; push_cast; ring
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  set y := (j:ℝ)+1 with hy
  have hy1 : 1 ≤ y := by linarith
  have t1 : 2600000000 * (J:ℝ)^22 / (J:ℝ)^27 ≤ 1 / y^2 := by
    have e : 2600000000 * (J:ℝ)^22 / (J:ℝ)^27 = 2600000000 / (J:ℝ)^5 := by
      have : (J:ℝ) ≠ 0 := by linarith
      field_simp
    rw [e, hjr, div_le_div_iff₀ (by positivity) (by positivity)]
    have : y^2 ≤ y^5 := pow_le_pow_right₀ hy1 (by norm_num)
    have h0 : 0 ≤ y^5 := by positivity
    calc 2600000000 * y^2 ≤ 2600000000 * y^5 := by gcongr
      _ ≤ 10000000000 * y^5 := by gcongr; norm_num
      _ = 1 * (100*y)^5 := by ring
  have t2 : (((2^j:ℕ):ℝ)+1) * (2 * Real.exp (-((J:ℝ)^2/2))) ≤ 4 / y^2 := by
    have h1 : ((2^j:ℕ):ℝ) + 1 ≤ Real.exp y := by
      have h4 : (2:ℝ)^(j+1) ≤ (Real.exp 1)^(j+1) := by
        gcongr; have := Real.add_one_le_exp 1; linarith
      rw [← Real.exp_nat_mul] at h4
      have h5 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
      have e : Real.exp (((j+1:ℕ):ℝ) * 1) = Real.exp y := by congr 1; rw [hy]; push_cast; ring
      rw [e, pow_succ] at h4
      push_cast; linarith
    have h2 : Real.exp (-((J:ℝ)^2/2)) ≤ Real.exp (-(2*y)) := by
      apply Real.exp_le_exp.mpr; rw [hjr]; nlinarith
    have h3 : Real.exp (-y) ≤ 2 / y^2 := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ y by linarith)
      linarith
    calc _ ≤ Real.exp y * (2 * Real.exp (-(2*y))) := by gcongr
      _ = 2 * (Real.exp y * Real.exp (-(2*y))) := by ring
      _ = 2 * Real.exp (-y) := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ 2 * (2 / y^2) := by gcongr
      _ = _ := by ring
  have e : 5 / y^2 = 4/y^2 + 1/y^2 := by ring
  rw [e]; exact add_le_add t2 t1

theorem dc_mono (ω : ℕ → Bool) {n m : ℕ} (h : n ≤ m) : distinctCount ω n ≤ distinctCount ω m := by
  unfold distinctCount
  exact Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (by omega)))

theorem tail_ineq (D k l C : ℝ) (hC : C = 2 * 400^27) (h3 : D ≤ 2 * (100 * ((k+1)+1))^27) (h4 : k / 2 ≤ l) (hk : 2 ≤ k)
    (hl : C < l) : D < l^28 := by
  have h7 : 100 * ((k+1)+1) ≤ 400 * l := by linarith
  have hlpos : 0 < l := by linarith
  calc D ≤ 2 * (100 * ((k+1)+1))^27 := h3
    _ ≤ 2 * (400 * l)^27 := by gcongr
    _ = C * l^27 := by rw [mul_pow, hC, mul_assoc]
    _ < l * l^27 := mul_lt_mul_of_pos_right hl (by positivity)
    _ = l^28 := by rw [← pow_succ']

end Prove2MeErdosReveszFavourites.Proof_eventual_polylog_bound

open Prove2MeErdosReveszFavourites.Proof_eventual_polylog_bound

theorem Prove2MeErdosReveszFavourites.eventual_polylog_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ᵐ ω ∂fairBits, ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
        (distinctCount ω n : ℝ) < (Real.log (n : ℝ)) ^ c := by
  refine ⟨((28:ℕ):ℝ), by norm_num, ?_⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 * 400^27 := ⟨_, rfl⟩
  have hsum : ∑' j : ℕ, fairBits {ω | 2 * (100*(j+1))^27 < distinctCount ω (2^j)} ≠ ⊤ := by
    have hs : Summable (fun j : ℕ => 5 / ((j:ℝ)+1)^2) := by
      have h1 : Summable (fun j : ℕ => 1 / (j:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
      have h2 := ((summable_nat_add_iff 1).mpr h1).mul_left 5
      refine h2.congr ?_
      intro j; push_cast; ring
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (fun j => PERJ j _ rfl))
    rw [← ENNReal.ofReal_tsum_of_nonneg (by intro j; positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [MeasureTheory.ae_eventually_notMem hsum] with ω hω
  obtain ⟨j0, hj0⟩ := Filter.eventually_atTop.mp hω
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop C
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hlog
  have hpp : 0 < 2^(j0+2) := by positivity
  refine ⟨N0 + 2^(j0+2) + 3, by omega, ?_⟩
  intro n hn
  have hl := hN0 n (by omega)
  simp only [Function.comp] at hl
  set l := Real.log (n:ℝ) with hldef
  have hn0 : n ≠ 0 := by omega
  set k := Nat.log 2 n with hk
  have hk1 : 2^k ≤ n := Nat.pow_log_le_self 2 hn0
  have hk2 : n < 2^(k+1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hkj : j0 + 2 ≤ k := by
    rw [hk]; exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h1 : distinctCount ω (2^(k+1)) ≤ 2 * (100*((k+1)+1))^27 := not_lt.mp (hj0 (k+1) (by omega))
  have h2 := (dc_mono ω hk2.le).trans h1
  have h3 : (distinctCount ω n : ℝ) ≤ 2 * (100 * (((k:ℝ)+1)+1))^27 := by exact_mod_cast h2
  have h4 : (k:ℝ) / 2 ≤ l := by
    have h5 : Real.log ((2:ℝ)^k) ≤ l := by
      apply Real.log_le_log (by positivity); exact_mod_cast hk1
    rw [Real.log_pow] at h5
    have := Real.log_two_gt_d9
    have h6 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have h8 := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ Real.log 2 by linarith) h6
    linarith
  have hk2r : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  rw [Real.rpow_natCast]
  exact tail_ineq _ _ _ C hC h3 h4 hk2r hl
