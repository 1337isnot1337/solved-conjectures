-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosNeyRandomIntervals.Proof_crossings_at_zero.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosNeyRandomIntervals

open Filter MeasureTheory Prove2MeErdosNeyRandomIntervals
open scoped Topology

namespace Prove2MeErdosNeyRandomIntervals.Proof_crossings_at_zero

instance instProbDraw : IsProbabilityMeasure drawLaw := by unfold drawLaw; infer_instance

noncomputable def piece (S : Set (ℕ×ℕ)) (w w' : Draw) : Draw := by
  classical exact fun c => if c ∈ S then w' c else w c

lemma piece_mp (S : Set (ℕ×ℕ)) : MeasurePreserving (fun z : Draw × Draw => piece S z.1 z.2) (drawLaw.prod drawLaw) drawLaw := by
  classical
  have hm : Measurable (fun z : Draw × Draw => piece S z.1 z.2) := by
    refine measurable_pi_lambda _ fun c => ?_
    by_cases h : c ∈ S <;> simp only [piece, h, if_true, if_false] <;> fun_prop
  refine ⟨hm, ?_⟩
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (MeasurableSet.pi (Finset.countable_toSet s) (fun i _ => ht i))]
  have : (fun z : Draw × Draw => piece S z.1 z.2) ⁻¹' ((s:Set (ℕ×ℕ)).pi t) =
      (((s.filter (· ∉ S) : Finset (ℕ×ℕ)) : Set (ℕ×ℕ)).pi t) ×ˢ (((s.filter (· ∈ S) : Finset (ℕ×ℕ)) : Set (ℕ×ℕ)).pi t) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, piece, Finset.mem_filter, Finset.mem_coe]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have := h i hi.1; rwa [if_neg hi.2] at this
      · have := h i hi.1; rwa [if_pos hi.2] at this
    · intro h i hi
      by_cases hS : i ∈ S
      · rw [if_pos hS]; exact h.2 i ⟨hi, hS⟩
      · rw [if_neg hS]; exact h.1 i ⟨hi, hS⟩
  rw [this, Measure.prod_prod]
  unfold drawLaw
  rw [Measure.infinitePi_pi _ (fun i _ => ht i), Measure.infinitePi_pi _ (fun i _ => ht i), mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not s (· ∈ S) _

lemma piece_int (S : Set (ℕ×ℕ)) (F : Draw → ℝ) (hF : Integrable F drawLaw) :
    ∫ w, F w ∂drawLaw = ∫ w, ∫ w', F (piece S w w') ∂drawLaw ∂drawLaw := by
  have h1 : Integrable F ((drawLaw.prod drawLaw).map (fun z : Draw × Draw => piece S z.1 z.2)) := by
    rw [(piece_mp S).map_eq]; exact hF
  have h2 := (piece_mp S).integrable_comp_of_integrable hF
  rw [← integral_prod (fun z : Draw × Draw => F (piece S z.1 z.2)) h2]
  conv_lhs => rw [← (piece_mp S).map_eq]
  rw [integral_map (piece_mp S).measurable.aemeasurable h1.aestronglyMeasurable]

lemma white_meas (p q : ℝ) (u : ℕ → ℝ) (t : ℕ) : ∀ x, Measurable (fun w => white p q u w t x) := by
  induction t with
  | zero =>
    intro x
    simp only [white]
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const
  | succ t ih =>
    intro x
    simp only [white]
    refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (ih _) ?_
    refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) ?_ (ih _)
    exact (Measurable.of_discrete (f := fun z : Bool × Bool => (z.1 || z.2))).comp ((ih x).prodMk (ih (x+1)))

/-- dependency -/
lemma white_congr (p q : ℝ) (u : ℕ → ℝ) (m : ℕ) (hu : ∀ k < m, u k = 0) (w w' : Draw) (t : ℕ) :
    ∀ x, (∀ s k, s ≤ t → x ≤ k → m ≤ k + s → k + s ≤ x + t → w (s,k) = w' (s,k)) →
      white p q u w t x = white p q u w' t x ∧ (x + t < m → white p q u w t x = false) := by
  induction t with
  | zero =>
    intro x h
    simp only [white]
    by_cases hx : x < m
    · have h0 := (w (0,x)).2.1
      have h1 := (w' (0,x)).2.1
      rw [hu x hx, if_neg (not_lt.2 h0), if_neg (not_lt.2 h1)]; simp
    · rw [h 0 x le_rfl le_rfl (by omega) (by omega)]
      exact ⟨rfl, fun h => absurd h (by omega)⟩
  | succ t ih =>
    intro x h
    have a := ih x (fun s k h1 h2 h3 h4 => h s k (by omega) h2 h3 (by omega))
    have b := ih (x+1) (fun s k h1 h2 h3 h4 => h s k (by omega) (by omega) h3 (by omega))
    simp only [white]
    by_cases hx : x + (t+1) < m
    · rw [← a.1, ← b.1, a.2 (by omega), b.2 (by omega)]; simp
    · rw [← a.1, ← b.1, h (t+1) x le_rfl le_rfl (by omega) (by omega)]
      exact ⟨rfl, fun h => absurd h (by omega)⟩

lemma prob_lt (c : ℕ×ℕ) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    drawLaw.real {w | (w c : ℝ) < r} = r := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ×ℕ => (volume : Measure unitInterval)) c)
  have := h.measure_preimage (s := Set.Iio ⟨r, h0, h1⟩) measurableSet_Iio.nullMeasurableSet
  rw [unitInterval.volume_Iio] at this
  have e : {w : Draw | (w c : ℝ) < r} = Function.eval c ⁻¹' (Set.Iio (⟨r, h0, h1⟩ : unitInterval)) := by
    ext w; simp [← Subtype.coe_lt_coe]
  rw [Measure.real, e]
  unfold drawLaw
  rw [this]; simp [h0]

noncomputable def TT (p q : ℝ) (g : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ := fun x y =>
  (1-q)*((1-p)*g x y + p*g x (y+1)) + q*((1-p)*g (x+1) y + p*g (x+1) (y+1))

noncomputable def GG (p q : ℝ) (g : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => g
  | s+1 => TT p q (GG p q g s)

noncomputable def Bn (r : ℝ) (g : ℕ → ℝ) (s : ℕ) : ℝ := ∑ a ∈ Finset.range (s+1), binomMass r s a * g a

lemma binom_succ (r : ℝ) (s a : ℕ) : binomMass r (s+1) (a+1) = r * binomMass r s a + (1-r) * binomMass r s (a+1) := by
  unfold binomMass
  rw [Nat.choose_succ_succ]
  by_cases h : a + 1 ≤ s
  · have e : s + 1 - (a+1) = s - (a+1) + 1 := by omega
    have e2 : s - a = s - (a+1) + 1 := by omega
    rw [e, e2]; push_cast; ring
  · rw [Nat.choose_eq_zero_of_lt (show s < a+1 by omega)]
    have e : s + 1 - (a+1) = s - a := by omega
    rw [e]; push_cast; ring

lemma binom_zero (r : ℝ) (s : ℕ) : binomMass r (s+1) 0 = (1-r) * binomMass r s 0 := by
  unfold binomMass; simp [pow_succ]; ring

lemma binom_gt (r : ℝ) (s a : ℕ) (h : s < a) : binomMass r s a = 0 := by
  unfold binomMass; rw [Nat.choose_eq_zero_of_lt h]; simp

lemma binom_nonneg (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (s a : ℕ) : 0 ≤ binomMass r s a := by
  unfold binomMass
  have : 0 ≤ 1 - r := by linarith
  positivity

lemma Bn_succ (r : ℝ) (g : ℕ → ℝ) (s : ℕ) : Bn r g (s+1) = (1-r) * Bn r g s + r * Bn r (fun a => g (a+1)) s := by
  unfold Bn
  rw [Finset.sum_range_succ', binom_zero]
  simp only [binom_succ, add_mul, Finset.sum_add_distrib]
  have : ∑ a ∈ Finset.range (s+1), binomMass r s a * g a = ∑ a ∈ Finset.range (s+1), binomMass r s (a+1) * g (a+1) + binomMass r s 0 * g 0 := by
    rw [← Finset.sum_range_succ' (fun a => binomMass r s a * g a), Finset.sum_range_succ _ (s+1), binom_gt r s (s+1) (by omega)]; simp
  rw [this, mul_add, Finset.mul_sum, Finset.mul_sum]
  have e : ∀ a, (1-r) * binomMass r s (a+1) * g (a+1) = (1-r) * (binomMass r s (a+1) * g (a+1)) := fun a => by ring
  have e2 : ∀ a, r * binomMass r s a * g (a+1) = r * (binomMass r s a * g (a+1)) := fun a => by ring
  simp only [e, e2]; ring

lemma Bn_add (r : ℝ) (g h : ℕ → ℝ) (s : ℕ) : Bn r (fun a => g a + h a) s = Bn r g s + Bn r h s := by
  unfold Bn; simp [mul_add, Finset.sum_add_distrib]
lemma Bn_mul (r c : ℝ) (g : ℕ → ℝ) (s : ℕ) : Bn r (fun a => c * g a) s = c * Bn r g s := by
  unfold Bn; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring

lemma GG_eq (p q : ℝ) (g : ℕ → ℕ → ℝ) (s : ℕ) : ∀ x y, GG p q g s x y = Bn q (fun a => Bn p (fun b => g (x+a) (y+b)) s) s := by
  induction s with
  | zero => intro x y; simp [GG, Bn, binomMass]
  | succ s ih =>
    intro x y
    rw [Bn_succ]
    simp only [Bn_succ p, Bn_add, Bn_mul]
    simp only [GG, TT, ih]
    have e1 : ∀ b, y + 1 + b = y + (b+1) := fun b => by omega
    have e2 : ∀ a, x + 1 + a = x + (a+1) := fun a => by omega
    simp only [e1, e2]

/-- image method: a function that is one on the diagonal and satisfies the recursion above it -/
lemma image_method (p q th : ℝ) (hth : th * (p*(1-q)) = q*(1-p)) (Ph : ℕ → ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℝ)
    (h0 : ∀ x y, x ≤ y → 1 - Ph 0 x y = g x y) (hg : ∀ x y, y ≤ x → g x y = 0)
    (hd : ∀ s x, Ph s x x = 1) (hs : ∀ s x y, x < y → Ph (s+1) x y = TT p q (Ph s) x y) (s : ℕ) :
    ∀ x n, 1 - Ph s x (x+n) = GG p q g s x (x+n) - th^n * GG p q g s (x+n) x := by
  induction s with
  | zero =>
    intro x n
    rw [h0 x (x+n) (by omega)]; simp only [GG]; rw [hg (x+n) x (by omega)]; ring
  | succ s ih =>
    intro x n
    rcases n with _ | n
    · simp [hd]
    · rw [hs s x _ (by omega)]
      simp only [GG, TT]
      have a := ih x (n+1)
      have b := ih x (n+2)
      have c := ih (x+1) n
      have d := ih (x+1) (n+1)
      have e1 : x + 1 + n = x + (n+1) := by omega
      have e2 : x + 1 + (n+1) = x + (n+1) + 1 := by omega
      have e3 : x + (n+2) = x + (n+1) + 1 := by omega
      rw [e1] at c; rw [e2] at d; rw [e3] at b
      have a' : Ph s x (x+(n+1)) = 1 - (GG p q g s x (x+(n+1)) - th^(n+1) * GG p q g s (x+(n+1)) x) := by linarith
      have b' : Ph s x (x+(n+1)+1) = 1 - (GG p q g s x (x+(n+1)+1) - th^(n+2) * GG p q g s (x+(n+1)+1) x) := by linarith
      have c' : Ph s (x+1) (x+(n+1)) = 1 - (GG p q g s (x+1) (x+(n+1)) - th^n * GG p q g s (x+(n+1)) (x+1)) := by linarith
      have d' : Ph s (x+1) (x+(n+1)+1) = 1 - (GG p q g s (x+1) (x+(n+1)+1) - th^(n+1) * GG p q g s (x+(n+1)+1) (x+1)) := by linarith
      rw [a', b', c', d']
      linear_combination (-(th^(n+1)) * GG p q g s (x+(n+1)+1) x + th^n * GG p q g s (x+(n+1)) (x+1)) * hth


noncomputable def vv (th : ℝ) (b : Bool) : ℝ := if b then th else 1

lemma vv_nn {th : ℝ} (h : 0 ≤ th) (b : Bool) : 0 ≤ vv th b := by cases b <;> simp [vv, h]
lemma vv_le {th : ℝ} (h : th ≤ 1) (b : Bool) : vv th b ≤ 1 := by cases b <;> simp [vv, h]

noncomputable def fvv (p q th : ℝ) (x y : Bool) : ℝ := ((1-q) * vv th x + q) * (1 - p + p * vv th y)

lemma int_ind (c : ℕ×ℕ) (r A B : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∫ w : Draw, (if (w c : ℝ) < r then A else B) ∂drawLaw = r * A + (1-r) * B := by
  have hm : MeasurableSet {w : Draw | (w c : ℝ) < r} := measurableSet_lt (by fun_prop) measurable_const
  have e : (fun w : Draw => if (w c : ℝ) < r then A else B) = fun w => Set.indicator {w : Draw | (w c : ℝ) < r} (fun _ => A - B) w + B := by
    funext w; by_cases h : (w c : ℝ) < r <;> simp [h, Set.indicator]
  rw [e, integral_add ((integrable_const _).indicator hm) (integrable_const _), integral_indicator_const _ hm, prob_lt c r h0 h1]
  simp; ring

lemma one_site (p q th : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (hth : th * (p*(1-q)) = q*(1-p)) (c : ℕ×ℕ) (x y : Bool) :
    ∫ w : Draw, vv th (if (w c : ℝ) < q then y else if (w c : ℝ) < p then (x || y) else x) ∂drawLaw = fvv p q th x y := by
  cases x <;> cases y
  · simp [vv, fvv]
  · have e : ∀ w : Draw, vv th (if (w c : ℝ) < q then true else if (w c : ℝ) < p then (false || true) else false) = if (w c : ℝ) < p then th else 1 := by
      intro w
      by_cases h : (w c : ℝ) < q
      · simp [h, h.trans hqp, vv]
      · by_cases h2 : (w c : ℝ) < p <;> simp [h, h2, vv]
    simp only [e]; rw [int_ind c p _ _ (by linarith) hp]; simp [fvv, vv]; ring
  · have e : ∀ w : Draw, vv th (if (w c : ℝ) < q then false else if (w c : ℝ) < p then (true || false) else true) = if (w c : ℝ) < q then 1 else th := by
      intro w
      by_cases h : (w c : ℝ) < q
      · simp [h, vv]
      · simp [h, vv]
    simp only [e]; rw [int_ind c q _ _ (by linarith) (by linarith)]; simp [fvv, vv]; ring
  · simp [fvv, vv]; linear_combination (1 - th) * hth

lemma int4 (f1 f2 f3 f4 : Draw → ℝ) (h1 : Integrable f1 drawLaw) (h2 : Integrable f2 drawLaw) (h3 : Integrable f3 drawLaw)
    (h4 : Integrable f4 drawLaw) (c1 c2 c3 c4 : ℝ) :
    ∫ w, (c1*(c2*f1 w + c3*f2 w) + c4*(c2*f3 w + c3*f4 w)) ∂drawLaw =
     c1*(c2*∫ w, f1 w ∂drawLaw + c3*∫ w, f2 w ∂drawLaw) + c4*(c2*∫ w, f3 w ∂drawLaw + c3*∫ w, f4 w ∂drawLaw) := by
  have a : Integrable (fun w => c2*f1 w + c3*f2 w) drawLaw := (h1.const_mul _).add (h2.const_mul _)
  have b : Integrable (fun w => c2*f3 w + c3*f4 w) drawLaw := (h3.const_mul _).add (h4.const_mul _)
  rw [integral_add (a.const_mul _) (b.const_mul _), integral_const_mul, integral_const_mul,
    integral_add (h1.const_mul _) (h2.const_mul _), integral_add (h3.const_mul _) (h4.const_mul _)]
  simp only [integral_const_mul]

lemma white_piece_past (p q : ℝ) (u : ℕ → ℝ) (s x c : ℕ) (w w' : Draw) :
    white p q u (piece {(s+1,c)} w w') s x = white p q u w s x := by
  refine (white_congr p q u 0 (by simp) _ _ s x ?_).1
  intro s' k h1 _ _ _
  have : (s',k) ∉ ({(s+1,c)} : Set (ℕ×ℕ)) := by simp; omega
  simp only [piece, if_neg this]

lemma white_succ_piece_ne (p q : ℝ) (u : ℕ → ℝ) (s x c : ℕ) (h : x ≠ c) (w w' : Draw) :
    white p q u (piece {(s+1,c)} w w') (s+1) x = white p q u w (s+1) x := by
  have : (s+1,x) ∉ ({(s+1,c)} : Set (ℕ×ℕ)) := by simp [h]
  simp only [white, white_piece_past]
  simp only [piece, if_neg this]

lemma white_succ_piece_eq (p q : ℝ) (u : ℕ → ℝ) (s c : ℕ) (w w' : Draw) :
    white p q u (piece {(s+1,c)} w w') (s+1) c =
     (if (w' (s+1,c) : ℝ) < q then white p q u w s (c+1) else if (w' (s+1,c) : ℝ) < p then (white p q u w s c || white p q u w s (c+1)) else white p q u w s c) := by
  simp only [white, white_piece_past]
  simp only [piece, if_pos (Set.mem_singleton _)]

lemma fvv_bd (p q th : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (h0 : 0 ≤ th) (h1 : th ≤ 1) (x y : Bool) :
    0 ≤ fvv p q th x y ∧ fvv p q th x y ≤ 1 := by
  have a := vv_nn h0 x; have b := vv_le h1 x; have c := vv_nn h0 y; have d := vv_le h1 y
  have e1 : 0 ≤ (1-q) * vv th x + q := by nlinarith
  have e2 : (1-q) * vv th x + q ≤ 1 := by nlinarith
  have e3 : 0 ≤ 1 - p + p * vv th y := by nlinarith
  have e4 : 1 - p + p * vv th y ≤ 1 := by nlinarith
  exact ⟨mul_nonneg e1 e3, mul_le_one₀ e2 e3 e4⟩

lemma step_aux (p q th : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (h0 : 0 ≤ th) (h1 : th ≤ 1)
    (hth : th * (p*(1-q)) = q*(1-p)) (u : ℕ → ℝ) (s : ℕ) (H : Draw → ℝ) (Hm : Measurable H) (Hb : ∀ w, |H w| ≤ 1)
    (Hp : ∀ c w w', H (piece {(s+1,c)} w w') = H w) (S : Finset ℕ) :
    ∀ R : Finset ℕ, Disjoint S R →
    ∫ w, H w * ((∏ x ∈ S, vv th (white p q u w (s+1) x)) * ∏ x ∈ R, fvv p q th (white p q u w s x) (white p q u w s (x+1))) ∂drawLaw
     = ∫ w, H w * ∏ x ∈ S ∪ R, fvv p q th (white p q u w s x) (white p q u w s (x+1)) ∂drawLaw := by
  classical
  induction S using Finset.induction_on with
  | empty => intro R _; simp
  | insert c S hc ih =>
    intro R hR
    rw [Finset.disjoint_insert_left] at hR
    have hm : Measurable fun w : Draw => H w * ((∏ x ∈ insert c S, vv th (white p q u w (s+1) x)) * ∏ x ∈ R, fvv p q th (white p q u w s x) (white p q u w s (x+1))) := by
      refine Hm.mul (Measurable.mul (Finset.measurable_prod _ fun x _ => ?_) (Finset.measurable_prod _ fun x _ => ?_))
      · exact (Measurable.of_discrete (f := vv th)).comp (white_meas p q u (s+1) x)
      · exact (Measurable.of_discrete (f := fun z : Bool × Bool => fvv p q th z.1 z.2)).comp ((white_meas p q u s x).prodMk (white_meas p q u s (x+1)))
    have hi := Integrable.of_bound (μ := drawLaw) hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun w => by
      have a0 : 0 ≤ ∏ x ∈ insert c S, vv th (white p q u w (s+1) x) := Finset.prod_nonneg fun _ _ => vv_nn h0 _
      have a1 : ∏ x ∈ insert c S, vv th (white p q u w (s+1) x) ≤ 1 := Finset.prod_le_one (fun _ _ => vv_nn h0 _) fun _ _ => vv_le h1 _
      have b0 : 0 ≤ ∏ x ∈ R, fvv p q th (white p q u w s x) (white p q u w s (x+1)) := Finset.prod_nonneg fun _ _ => (fvv_bd p q th hq hqp hp h0 h1 _ _).1
      have b1 : ∏ x ∈ R, fvv p q th (white p q u w s x) (white p q u w s (x+1)) ≤ 1 := Finset.prod_le_one (fun _ _ => (fvv_bd p q th hq hqp hp h0 h1 _ _).1) fun _ _ => (fvv_bd p q th hq hqp hp h0 h1 _ _).2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg a0 b0)]
      exact mul_le_one₀ (Hb w) (mul_nonneg a0 b0) (mul_le_one₀ a1 b0 b1))
    rw [piece_int {(s+1,c)} _ hi]
    have key : ∀ w, ∫ w', H (piece {(s+1,c)} w w') * ((∏ x ∈ insert c S, vv th (white p q u (piece {(s+1,c)} w w') (s+1) x)) * ∏ x ∈ R, fvv p q th (white p q u (piece {(s+1,c)} w w') s x) (white p q u (piece {(s+1,c)} w w') s (x+1))) ∂drawLaw
       = H w * ((∏ x ∈ S, vv th (white p q u w (s+1) x)) * ∏ x ∈ insert c R, fvv p q th (white p q u w s x) (white p q u w s (x+1))) := by
      intro w
      simp only [Hp, white_piece_past]
      rw [Finset.prod_insert hR.1]
      have e : ∀ w', ∏ x ∈ insert c S, vv th (white p q u (piece {(s+1,c)} w w') (s+1) x) =
         vv th (if (w' (s+1,c) : ℝ) < q then white p q u w s (c+1) else if (w' (s+1,c) : ℝ) < p then (white p q u w s c || white p q u w s (c+1)) else white p q u w s c) * ∏ x ∈ S, vv th (white p q u w (s+1) x) := by
        intro w'
        rw [Finset.prod_insert hc, white_succ_piece_eq]
        congr 1
        exact Finset.prod_congr rfl fun x hx => by rw [white_succ_piece_ne _ _ _ _ _ _ (fun h => hc (by rw [← h]; exact hx))]
      simp only [e]
      rw [← one_site p q th hq hqp hp hth (s+1,c) (white p q u w s c) (white p q u w s (c+1))]
      rw [integral_const_mul]
      congr 1
      rw [mul_comm (∏ x ∈ S, _), mul_assoc, mul_comm (∏ x ∈ R, _), ← integral_mul_const]
      congr 1; funext w'; ring
    simp only [key]
    rw [ih (insert c R) (by rw [Finset.disjoint_insert_right]; exact ⟨hc, hR.2⟩)]
    rw [Finset.insert_union, Finset.union_insert]

noncomputable def Phi (p q th : ℝ) (u : ℕ → ℝ) (s a b : ℕ) : ℝ :=
  ∫ w, ∏ x ∈ Finset.Ico a b, vv th (white p q u w s x) ∂drawLaw

lemma gh_eq (p q th : ℝ) (hth : th * (p*(1-q)) = q*(1-p)) (x : Bool) :
    (1 - p + p * vv th x) * ((1-q) * vv th x + q) = vv th x := by
  cases x
  · simp [vv]
  · simp [vv]; linear_combination (th - 1) * hth

lemma prod_fvv (p q th : ℝ) (hth : th * (p*(1-q)) = q*(1-p)) (f : ℕ → Bool) (a n : ℕ) :
    ∏ x ∈ Finset.Ico a (a+n+1), fvv p q th (f x) (f (x+1)) =
      ((1-q) * vv th (f a) + q) * (∏ x ∈ Finset.Ico (a+1) (a+n+1), vv th (f x)) * (1 - p + p * vv th (f (a+n+1))) := by
  induction n with
  | zero => simp [fvv]
  | succ n ih =>
    rw [show a+(n+1)+1 = (a+n+1)+1 by omega, Finset.prod_Ico_succ_top (show a ≤ a+n+1 by omega), ih, Finset.prod_Ico_succ_top (show a+1 ≤ a+n+1 by omega)]
    unfold fvv
    have := gh_eq p q th hth (f (a+n+1))
    linear_combination (((1-q) * vv th (f a) + q) * (∏ x ∈ Finset.Ico (a+1) (a+n+1), vv th (f x)) * (1 - p + p * vv th (f (a+n+1+1)))) * this

lemma Phi_int (p q th : ℝ) (h0 : 0 ≤ th) (h1 : th ≤ 1) (u : ℕ → ℝ) (s a b : ℕ) :
    Integrable (fun w => ∏ x ∈ Finset.Ico a b, vv th (white p q u w s x)) drawLaw := by
  refine Integrable.of_bound (Finset.measurable_prod _ fun x _ => (Measurable.of_discrete (f := vv th)).comp (white_meas p q u s x)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => vv_nn h0 _)]
  exact Finset.prod_le_one (fun _ _ => vv_nn h0 _) fun _ _ => vv_le h1 _

lemma Phi_succ (p q th : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (h0 : 0 ≤ th) (h1 : th ≤ 1)
    (hth : th * (p*(1-q)) = q*(1-p)) (u : ℕ → ℝ) (s a b : ℕ) (hab : a < b) :
    Phi p q th u (s+1) a b = TT p q (Phi p q th u s) a b := by
  obtain ⟨n, rfl⟩ : ∃ n, b = a + n + 1 := ⟨b - a - 1, by omega⟩
  have := step_aux p q th hq hqp hp h0 h1 hth u s (fun _ => 1) measurable_const (by simp) (by simp) (Finset.Ico a (a+n+1)) ∅ (by simp)
  simp only [one_mul, Finset.prod_empty, mul_one, Finset.union_empty] at this
  unfold Phi TT
  rw [this]
  simp only [prod_fvv p q th hth (fun x => white p q u _ s x)]
  have i := Phi_int p q th h0 h1 u s
  have e : ∀ w, ((1-q) * vv th (white p q u w s a) + q) * (∏ x ∈ Finset.Ico (a+1) (a+n+1), vv th (white p q u w s x)) * (1 - p + p * vv th (white p q u w s (a+n+1)))
     = (1-q)*((1-p)*(∏ x ∈ Finset.Ico a (a+n+1), vv th (white p q u w s x)) + p*(∏ x ∈ Finset.Ico a (a+n+1+1), vv th (white p q u w s x)))
      + q*((1-p)*(∏ x ∈ Finset.Ico (a+1) (a+n+1), vv th (white p q u w s x)) + p*(∏ x ∈ Finset.Ico (a+1) (a+n+1+1), vv th (white p q u w s x))) := by
    intro w
    rw [Finset.prod_Ico_succ_top (show a ≤ a+n+1 by omega), Finset.prod_Ico_succ_top (show a+1 ≤ a+n+1 by omega), Finset.prod_eq_prod_Ico_succ_bot (show a < a+n+1 by omega)]
    ring
  simp only [e]
  exact int4 _ _ _ _ (i _ _) (i _ _) (i _ _) (i _ _) _ _ _ _

noncomputable def g0 (b : ℕ → ℝ) (x y : ℕ) : ℝ := if x < y then 1 - ∏ k ∈ Finset.Ico x y, (1 - b k) else 0

lemma Phi_zero (p q th : ℝ) (h0 : 0 ≤ th) (h1 : th ≤ 1) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (S : Finset ℕ) :
    ∫ w, ∏ x ∈ S, vv th (white p q u w 0 x) ∂drawLaw = ∏ x ∈ S, (1 - (1-th) * u x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert c S hc ih =>
    have hi : Integrable (fun w => ∏ x ∈ insert c S, vv th (white p q u w 0 x)) drawLaw := by
      refine Integrable.of_bound (Finset.measurable_prod _ fun x _ => (Measurable.of_discrete (f := vv th)).comp (white_meas p q u 0 x)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => vv_nn h0 _)]
      exact Finset.prod_le_one (fun _ _ => vv_nn h0 _) fun _ _ => vv_le h1 _
    rw [piece_int {(0,c)} _ hi, Finset.prod_insert hc, ← ih, ← integral_const_mul]
    congr 1; funext w
    have e : ∀ w', ∏ x ∈ insert c S, vv th (white p q u (piece {(0,c)} w w') 0 x) =
        (if (w' (0,c) : ℝ) < u c then th else 1) * ∏ x ∈ S, vv th (white p q u w 0 x) := by
      intro w'
      rw [Finset.prod_insert hc]
      congr 1
      · simp only [white, piece, if_pos (Set.mem_singleton _)]
        split_ifs <;> simp [vv]
      · refine Finset.prod_congr rfl fun x hx => ?_
        have : (0,x) ∉ ({(0,c)} : Set (ℕ×ℕ)) := by
          simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and]; intro h; exact hc (by rw [← h]; exact hx)
        simp only [white, piece, if_neg this]
    simp only [e]
    rw [integral_mul_const, int_ind _ _ _ _ (hu c).1 (hu c).2]; ring

lemma Phi_formula (p q th : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (h0 : 0 ≤ th) (h1 : th ≤ 1)
    (hth : th * (p*(1-q)) = q*(1-p)) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (s x n : ℕ) :
    1 - Phi p q th u s x (x+n) = GG p q (g0 (fun k => (1-th) * u k)) s x (x+n) - th^n * GG p q (g0 (fun k => (1-th) * u k)) s (x+n) x := by
  refine image_method p q th hth (Phi p q th u) _ ?_ ?_ ?_ ?_ s x n
  · intro x y h
    unfold Phi g0; rw [Phi_zero p q th h0 h1 u hu]
    split_ifs with h'
    · rfl
    · have : y = x := by omega
      simp [this]
  · intro x y h; simp [g0, not_lt.2 h]
  · intro s x; simp [Phi]
  · intro s x y h; exact Phi_succ p q th hq hqp hp h0 h1 hth u s x y h


lemma binom_sum (r : ℝ) (s n : ℕ) (h : s < n) : ∑ a ∈ Finset.range n, binomMass r s a = 1 := by
  induction s generalizing n with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun a _ => binom_gt r 0 (a+1) (by omega))]; simp [binomMass]
  | succ s ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    rw [Finset.sum_range_succ', binom_zero]
    simp only [binom_succ, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := ih m (by omega)
    have h2 := ih (m+1) (by omega)
    rw [Finset.sum_range_succ'] at h2
    rw [h1]; linear_combination (1-r) * h2

/-- energy -/
noncomputable def EE (r : ℝ) (s : ℕ) : ℝ := ∑ a ∈ Finset.range (s+1), (binomMass r s a)^2
noncomputable def DD (r : ℝ) (s : ℕ) : ℝ := ∑ a ∈ Finset.range (s+1), (binomMass r s (a+1) - binomMass r s a)^2 + (binomMass r s 0)^2

lemma EE_ext (r : ℝ) (s n : ℕ) (h : s < n) : ∑ a ∈ Finset.range n, (binomMass r s a)^2 = EE r s := by
  unfold EE
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun a _ h2 => ?_
  rw [binom_gt r s a (by simpa using h2)]; simp

lemma EE_succ (r : ℝ) (s : ℕ) : EE r (s+1) = EE r s - r*(1-r)*DD r s := by
  unfold DD
  have h1 : EE r (s+1) = ∑ a ∈ Finset.range (s+1), (r * binomMass r s a + (1-r) * binomMass r s (a+1))^2 + ((1-r) * binomMass r s 0)^2 := by
    unfold EE; rw [Finset.sum_range_succ', binom_zero]; simp only [binom_succ]
  have h2 : EE r s = ∑ a ∈ Finset.range (s+1), (binomMass r s (a+1))^2 + (binomMass r s 0)^2 := by
    rw [← EE_ext r s (s+2) (by omega), Finset.sum_range_succ']
  have h3 : EE r s = ∑ a ∈ Finset.range (s+1), (binomMass r s a)^2 := rfl
  have h4 : ∑ a ∈ Finset.range (s+1), (r * binomMass r s a + (1-r) * binomMass r s (a+1))^2 =
     r * ∑ a ∈ Finset.range (s+1), (binomMass r s a)^2 + (1-r) * ∑ a ∈ Finset.range (s+1), (binomMass r s (a+1))^2
      - r*(1-r) * ∑ a ∈ Finset.range (s+1), (binomMass r s (a+1) - binomMass r s a)^2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h1, h4]
  linear_combination (-(1-r)) * h2 - r * h3

lemma sq_le_EE (r : ℝ) (s a : ℕ) : (binomMass r s a)^2 ≤ EE r s := by
  by_cases h : a < s+1
  · exact Finset.single_le_sum (f := fun a => (binomMass r s a)^2) (fun _ _ => sq_nonneg _) (Finset.mem_range.2 h)
  · rw [binom_gt r s a (by omega)]; simp; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sup_key (r : ℝ) (s : ℕ) (l : ℝ) (hl : 0 < l) :
  ∀ n, (binomMass r s n)^2 ≤ ∑ a ∈ Finset.range n, (l * (binomMass r s (a+1) - binomMass r s a)^2 + ((binomMass r s (a+1))^2 + (binomMass r s a)^2)/l) + (binomMass r s 0)^2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have : (binomMass r s (n+1))^2 - (binomMass r s n)^2 ≤ l * (binomMass r s (n+1) - binomMass r s n)^2 + ((binomMass r s (n+1))^2 + (binomMass r s n)^2)/l := by
        set x := binomMass r s (n+1); set y := binomMass r s n
        have e : l * (x-y)^2 + (x^2+y^2)/l - (x^2-y^2) = ((l*(x-y) - (x+y)/2)^2 + (3*x^2+3*y^2-2*x*y)/4)/l := by
          field_simp; ring
        have : 0 ≤ ((l*(x-y) - (x+y)/2)^2 + (3*x^2+3*y^2-2*x*y)/4)/l := by
          apply div_nonneg _ hl.le
          nlinarith [sq_nonneg (l*(x-y) - (x+y)/2), sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]
        linarith
      linarith


lemma sup_bd (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (s a : ℕ) (l : ℝ) (hl : 0 < l) :
    (binomMass r s a)^2 ≤ l * DD r s + 2 * EE r s / l := by
  have hE : 0 ≤ EE r s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key := sup_key r s l hl
  have hD0 : 0 ≤ DD r s := by unfold DD; exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  by_cases h : a < s+1
  swap
  · rw [binom_gt r s a (by omega)]
    have : 0 ≤ l * DD r s + 2 * EE r s / l := by positivity
    simpa using this
  refine (key a).trans ?_
  have h5 : ∑ a ∈ Finset.range a, (l * (binomMass r s (a+1) - binomMass r s a)^2 + ((binomMass r s (a+1))^2 + (binomMass r s a)^2)/l) ≤
     ∑ a ∈ Finset.range (s+1), (l * (binomMass r s (a+1) - binomMass r s a)^2 + ((binomMass r s (a+1))^2 + (binomMass r s a)^2)/l) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity
  have h2 : EE r s = ∑ a ∈ Finset.range (s+1), (binomMass r s (a+1))^2 + (binomMass r s 0)^2 := by
    rw [← EE_ext r s (s+2) (by omega), Finset.sum_range_succ']
  have h3 : EE r s = ∑ a ∈ Finset.range (s+1), (binomMass r s a)^2 := rfl
  have h6 : ∑ a ∈ Finset.range (s+1), (l * (binomMass r s (a+1) - binomMass r s a)^2 + ((binomMass r s (a+1))^2 + (binomMass r s a)^2)/l)
     = l * (DD r s - (binomMass r s 0)^2) + (2 * EE r s - (binomMass r s 0)^2)/l := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, ← h3]
    have : ∑ a ∈ Finset.range (s+1), (binomMass r s (a+1))^2 = EE r s - (binomMass r s 0)^2 := by linarith
    rw [this]; unfold DD; ring
  rw [h6] at h5
  have h7 : (binomMass r s 0)^2 ≤ l * (binomMass r s 0)^2 + (binomMass r s 0)^2/l := by
    have : 1 ≤ l + 1/l := by
      rw [← sub_nonneg]; have : l + 1/l - 1 = ((l-1/2)^2+3/4)/l := by field_simp; ring
      rw [this]; positivity
    have := mul_le_mul_of_nonneg_left this (sq_nonneg (binomMass r s 0))
    calc _ = (binomMass r s 0)^2 * 1 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have h8 : (2 * EE r s - (binomMass r s 0)^2)/l = 2 * EE r s / l - (binomMass r s 0)^2/l := by ring
  rw [h8] at h5
  linarith

lemma nash (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (s : ℕ) : (EE r s)^3 ≤ 16 * DD r s := by
  have hD0 : 0 ≤ DD r s := by unfold DD; exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hE : 0 ≤ EE r s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hE.eq_or_lt with h | h
  · rw [← h]; simpa using hD0
  set B := (4/EE r s) * DD r s + 2 * EE r s / (4/EE r s) with hB
  have hB0 : 0 ≤ B := by positivity
  have h2 : EE r s ≤ √B := by
    have : EE r s ≤ ∑ a ∈ Finset.range (s+1), binomMass r s a * √B := by
      refine Finset.sum_le_sum fun a _ => ?_
      have a1 := binom_nonneg r h0 h1 s a
      have a2 : binomMass r s a ≤ √B := Real.le_sqrt_of_sq_le (sup_bd r h0 h1 s a _ (by positivity))
      rw [sq]; exact mul_le_mul_of_nonneg_left a2 a1
    rwa [← Finset.sum_mul, binom_sum r s (s+1) (by omega), one_mul] at this
  have h3 : (EE r s)^2 ≤ B := by
    have := pow_le_pow_left₀ hE h2 2
    rwa [Real.sq_sqrt hB0] at this
  have h4 : B * EE r s = 4 * DD r s + (EE r s)^3/2 := by rw [hB]; field_simp; ring
  have h5 := mul_le_mul_of_nonneg_right h3 hE
  rw [h4] at h5
  nlinarith

lemma EE_bd (r : ℝ) (h0 : 0 < r) (h1 : r < 1) (s : ℕ) : (EE r s)^2 * (1 + 2*(r*(1-r)/16) * s) ≤ 1 := by
  have h1' : 0 < 1 - r := by linarith
  have hc : 0 < r*(1-r)/16 := by positivity
  have hc1 : r*(1-r)/16 ≤ 1 := by nlinarith
  set c := r*(1-r)/16 with hcd
  induction s with
  | zero => simp [EE, binomMass]
  | succ s ih =>
    have hE : 0 ≤ EE r s := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hE' : 0 ≤ EE r (s+1) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hn := nash r h0.le h1.le s
    have h2 : EE r (s+1) ≤ EE r s * (1 - c * (EE r s)^2) := by
      rw [EE_succ]
      have : r*(1-r) = 16 * c := by rw [hcd]; ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hn hc.le]
    have hs : (0:ℝ) ≤ s := Nat.cast_nonneg s
    have hE1 : (EE r s)^2 ≤ 1 := by
      have : (EE r s)^2 * 1 ≤ (EE r s)^2 * (1 + 2*c*s) := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hc.le hs]) (sq_nonneg _)
      linarith
    set x := c * (EE r s)^2 with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by nlinarith
    have h3 : (EE r (s+1))^2 ≤ (EE r s)^2 * (1-x)^2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hE' h2 2
    push_cast
    calc (EE r (s+1))^2 * (1 + 2*c*(s+1)) ≤ ((EE r s)^2 * (1-x)^2) * (1 + 2*c*(s+1)) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (1-x)^2 * ((EE r s)^2 * (1+2*c*s) + 2 * x) := by rw [hx]; ring
      _ ≤ (1-x)^2 * (1 + 2*x) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ 1 := by nlinarith [sq_nonneg x, mul_nonneg hx0 hx0, mul_nonneg (mul_nonneg hx0 hx0) (sub_nonneg.2 hx1)]

lemma atom_bd (r : ℝ) (h0 : 0 < r) (h1 : r < 1) : ∃ K, 0 < K ∧ ∀ s a, binomMass r s a ≤ K * ((s:ℝ)+1)^(-(1/4:ℝ)) := by
  have h1' : 0 < 1 - r := by linarith
  have hc : 0 < r*(1-r)/8 := by positivity
  have hc1 : r*(1-r)/8 ≤ 1 := by nlinarith
  refine ⟨(r*(1-r)/8)^(-(1/4:ℝ)), by positivity, fun s a => ?_⟩
  have hE : 0 ≤ EE r s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 := EE_bd r h0 h1 s
  have hb := binom_nonneg r h0.le h1.le s a
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg s
  set c := r*(1-r)/8 with hcd
  have e : 2*(r*(1-r)/16) = c := by rw [hcd]; ring
  rw [e] at h2
  have h3 : (binomMass r s a)^4 ≤ (EE r s)^2 := by
    have := pow_le_pow_left₀ (sq_nonneg _) (sq_le_EE r s a) 2
    calc _ = ((binomMass r s a)^2)^2 := by ring
      _ ≤ _ := this
  have h4 : (binomMass r s a)^4 * (c * (s+1)) ≤ 1 := by
    calc _ ≤ (EE r s)^2 * (1 + c * s) := mul_le_mul h3 (by nlinarith) (by positivity) (sq_nonneg _)
      _ ≤ 1 := h2
  have h5 : (binomMass r s a)^4 ≤ (c*(s+1))⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]; exact h4
  rw [← Real.mul_rpow hc.le (by positivity), Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
  have h6 := Real.rpow_le_rpow (by positivity) h5 (show (0:ℝ) ≤ 1/4 by norm_num)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hb, show ((4:ℕ):ℝ) * (1/4) = 1 by norm_num, Real.rpow_one] at h6


noncomputable def cc (b : ℕ → ℝ) (x y : ℕ) : ℝ := if x < y then b x * b y * ∏ k ∈ Finset.Ioo x y, (1 - b k) else 0
noncomputable def dd (x y : ℕ) : ℝ := if y ≤ x then 1 else 0
noncomputable def ff (b : ℕ → ℝ) (x y : ℕ) : ℝ := if x < y then b x * ∏ k ∈ Finset.Ioo x y, (1 - b k) else 0

noncomputable def Sm (p q : ℝ) (g : ℕ → ℕ → ℝ) (t x y : ℕ) : ℝ := ∑ s ∈ Finset.range t, GG p q g s x y

lemma GG_mono (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (g h : ℕ → ℕ → ℝ) (H : ∀ x y, g x y ≤ h x y) (s : ℕ) :
    ∀ x y, GG p q g s x y ≤ GG p q h s x y := by
  induction s with
  | zero => exact H
  | succ s ih =>
    intro x y
    simp only [GG, TT]
    have a1 : 0 ≤ 1 - q := by linarith
    have a2 : 0 ≤ 1 - p := by linarith
    have a3 : 0 ≤ p := by linarith
    gcongr <;> apply ih

lemma GG_const (p q c : ℝ) (s : ℕ) : ∀ x y, GG p q (fun _ _ => c) s x y = c := by
  induction s with
  | zero => intro x y; rfl
  | succ s ih => intro x y; simp only [GG, TT, ih]; ring

lemma GG_lin (p q c d : ℝ) (g h : ℕ → ℕ → ℝ) (s : ℕ) : ∀ x y, GG p q (fun x y => c * g x y + d * h x y) s x y = c * GG p q g s x y + d * GG p q h s x y := by
  induction s with
  | zero => intro x y; rfl
  | succ s ih => intro x y; simp only [GG, TT, ih]; ring

lemma GG_shiftA (p q : ℝ) (g : ℕ → ℕ → ℝ) (s : ℕ) : ∀ x y, GG p q (fun x y => g (x+1) y) s x y = GG p q g s (x+1) y := by
  induction s with
  | zero => intro x y; rfl
  | succ s ih => intro x y; simp only [GG, TT, ih]
lemma GG_shiftB (p q : ℝ) (g : ℕ → ℕ → ℝ) (s : ℕ) : ∀ x y, GG p q (fun x y => g x (y+1)) s x y = GG p q g s x (y+1) := by
  induction s with
  | zero => intro x y; rfl
  | succ s ih => intro x y; simp only [GG, TT, ih]

lemma GG_abs (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (g : ℕ → ℕ → ℝ) (C : ℝ) (H : ∀ x y, |g x y| ≤ C) (s x y : ℕ) :
    |GG p q g s x y| ≤ C := by
  rw [abs_le]
  constructor
  · rw [← GG_const p q (-C) s x y]; exact GG_mono p q hq hqp hp _ _ (fun x y => (abs_le.1 (H x y)).1) s x y
  · rw [← GG_const p q C s x y]; exact GG_mono p q hq hqp hp _ _ (fun x y => (abs_le.1 (H x y)).2) s x y

/-- telescoping in time -/
lemma Sm_tel (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (g : ℕ → ℕ → ℝ) (H : ∀ x y, |g x y| ≤ 1) (t x y : ℕ) :
    |TT p q (Sm p q g t) x y - Sm p q g t x y| ≤ 2 := by
  have e : TT p q (Sm p q g t) x y - Sm p q g t x y = GG p q g t x y - GG p q g 0 x y := by
    rw [← Finset.sum_range_sub (fun s => GG p q g s x y)]
    unfold Sm TT
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [GG, TT]
  rw [e]
  have a := abs_le.1 (GG_abs p q hq hqp hp g 1 H t x y)
  have b := abs_le.1 (GG_abs p q hq hqp hp g 1 H 0 x y)
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

lemma prod_unit (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1) (S : Finset ℕ) : 0 ≤ ∏ k ∈ S, (1 - b k) ∧ ∏ k ∈ S, (1 - b k) ≤ 1 :=
  ⟨Finset.prod_nonneg fun k _ => by linarith [(hb k).2], Finset.prod_le_one (fun k _ => by linarith [(hb k).2]) fun k _ => by linarith [(hb k).1]⟩

lemma ff_bd (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1) (x y : ℕ) : 0 ≤ ff b x y ∧ ff b x y ≤ 1 := by
  unfold ff
  have := prod_unit b hb (Finset.Ioo x y)
  split_ifs
  · exact ⟨mul_nonneg (hb x).1 this.1, mul_le_one₀ (hb x).2 this.1 this.2⟩
  · simp

lemma g0_bd (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1) (x y : ℕ) : 0 ≤ g0 b x y ∧ g0 b x y ≤ 1 := by
  unfold g0
  have := prod_unit b hb (Finset.Ico x y)
  split_ifs
  · constructor <;> linarith [this.1, this.2]
  · simp

lemma ff_g0 (b : ℕ → ℝ) (x y : ℕ) : ff b x y = g0 b x y - g0 b (x+1) y := by
  unfold ff g0
  by_cases h : x < y
  · have e : Finset.Ioo x y = Finset.Ico (x+1) y := by ext k; simp [Nat.succ_le_iff]
    rw [if_pos h, if_pos h, Finset.prod_eq_prod_Ico_succ_bot h, e]
    split_ifs with h2
    · ring
    · have : y = x+1 := by omega
      simp [this]
  · rw [if_neg h, if_neg h, if_neg (by omega)]; ring

lemma ff_cc (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1) (x y : ℕ) : |ff b x y - ff b x (y+1)| ≤ cc b x y + dd x y := by
  unfold ff cc dd
  rcases lt_trichotomy x y with h | h | h
  · have e : Finset.Ioo x (y+1) = insert y (Finset.Ioo x y) := by ext k; simp; omega
    have hp := prod_unit b hb (Finset.Ioo x y)
    rw [if_pos h, if_pos (by omega), if_pos h, if_neg (by omega), e, Finset.prod_insert (by simp)]
    have : b x * ∏ k ∈ Finset.Ioo x y, (1 - b k) - b x * ((1 - b y) * ∏ k ∈ Finset.Ioo x y, (1 - b k)) = b x * b y * ∏ k ∈ Finset.Ioo x y, (1 - b k) := by ring
    rw [this, abs_of_nonneg (mul_nonneg (mul_nonneg (hb x).1 (hb y).1) hp.1)]; simp
  · subst h
    have e : Finset.Ioo x (x+1) = ∅ := by ext k; simp
    simp [e, abs_of_nonneg (hb x).1, (hb x).2]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp

lemma cc_nn (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1) (x y : ℕ) : 0 ≤ cc b x y := by
  unfold cc; split_ifs
  · exact mul_nonneg (mul_nonneg (hb x).1 (hb y).1) (prod_unit b hb _).1
  · exact le_rfl

/-- all statements about boundedness, from the key estimate. -/
def KeyBd (p q K : ℝ) (b : ℕ → ℝ) : Prop :=
  ∀ t x y, x ≤ 3 → y ≤ 3 → Sm p q (cc b) t x y ≤ K ∧ Sm p q dd t x y ≤ K

lemma SfB (p q K : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1) (hK : KeyBd p q K b)
    (t x y : ℕ) (hx : x ≤ 3) (hy : y ≤ 3) : |Sm p q (ff b) t x y - Sm p q (ff b) t x (y+1)| ≤ 2*K := by
  have h1 : ∀ s, |GG p q (ff b) s x y - GG p q (ff b) s x (y+1)| ≤ GG p q (cc b) s x y + GG p q dd s x y := by
    intro s
    have e1 := GG_lin p q 1 (-1) (ff b) (fun x y => ff b x (y+1)) s x y
    rw [GG_shiftB] at e1
    have e2 := GG_lin p q 1 1 (cc b) dd s x y
    have e3 := GG_lin p q (-1) (-1) (cc b) dd s x y
    have m1 := GG_mono p q hq hqp hp _ _ (fun x y => show 1 * ff b x y + (-1) * ff b x (y+1) ≤ 1 * cc b x y + 1 * dd x y by
      have := (abs_le.1 (ff_cc b hb x y)).2; linarith) s x y
    have m2 := GG_mono p q hq hqp hp _ _ (fun x y => show (-1) * cc b x y + (-1) * dd x y ≤ 1 * ff b x y + (-1) * ff b x (y+1) by
      have := (abs_le.1 (ff_cc b hb x y)).1; linarith) s x y
    rw [abs_le]; constructor <;> linarith
  unfold Sm
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => h1 s).trans ?_)
  rw [Finset.sum_add_distrib]
  have := hK t x y hx hy
  unfold Sm at this; linarith [this.1, this.2]

lemma SfA (p q K : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1) (hK : KeyBd p q K b)
    (t x y : ℕ) (hx : x ≤ 2) (hy : y ≤ 3) : q * |Sm p q (ff b) t x y - Sm p q (ff b) t (x+1) y| ≤ 2 + 4*K := by
  have h0 := Sm_tel p q hq hqp hp (ff b) (fun x y => by rw [abs_of_nonneg (ff_bd b hb x y).1]; exact (ff_bd b hb x y).2) t x y
  have h1 := SfB p q K hq hqp hp b hb hK t x y (by omega) hy
  have h2 := SfB p q K hq hqp hp b hb hK t (x+1) y (by omega) hy
  unfold TT at h0
  set A := Sm p q (ff b) t x y
  set B := Sm p q (ff b) t x (y+1)
  set C := Sm p q (ff b) t (x+1) y
  set D := Sm p q (ff b) t (x+1) (y+1)
  have hK0 : 0 ≤ K := by have := abs_nonneg (A - B); linarith
  have eab : q * |A - C| = |q * (A - C)| := by rw [abs_mul, abs_of_pos hq]
  rw [eab]
  have e : q * (A - C) = -((1-q)*((1-p)*A+p*B)+q*((1-p)*C+p*D) - A) - ((1-q)*p)*(A-B) - (q*p)*(C-D) := by ring
  rw [e]
  have b1 : |((1-q)*p)*(A-B)| ≤ 2*K := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)).trans h1
  have b2 : |(q*p)*(C-D)| ≤ 2*K := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)).trans h2
  have b0 := abs_le.1 h0; have b1 := abs_le.1 b1; have b2 := abs_le.1 b2
  rw [abs_le]; constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2]

/-- all starts equivalent -/
lemma SfAll (p q K : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1) (hK : KeyBd p q K b)
    (t x y : ℕ) (hx : x ≤ 3) (hy : y ≤ 3) : |Sm p q (ff b) t x y - Sm p q (ff b) t 0 0| ≤ 6*K + 3 * ((2+4*K)/q) := by
  have hK0 : 0 ≤ K := by have := SfB p q K hq hqp hp b hb hK t 0 0 (by omega) (by omega); have := (abs_nonneg _).trans this; linarith
  have B : ∀ y ≤ 3, |Sm p q (ff b) t 0 y - Sm p q (ff b) t 0 0| ≤ y * (2*K) := by
    intro y
    induction y with
    | zero => intro _; simp
    | succ y ih =>
      intro hy
      have a := abs_le.1 (ih (by omega)); have c := abs_le.1 (SfB p q K hq hqp hp b hb hK t 0 y (by omega) (by omega))
      push_cast; rw [abs_le]; constructor <;> linarith [a.1, a.2, c.1, c.2]
  have A : ∀ x ≤ 3, |Sm p q (ff b) t x y - Sm p q (ff b) t 0 y| ≤ x * ((2+4*K)/q) := by
    intro x
    induction x with
    | zero => intro _; simp
    | succ x ih =>
      intro hx
      have h := SfA p q K hq hqp hp b hb hK t x y (by omega) hy
      rw [mul_comm, ← le_div_iff₀ hq] at h
      have a := abs_le.1 (ih (by omega)); have c := abs_le.1 h
      push_cast; rw [abs_le]; constructor <;> linarith [a.1, a.2, c.1, c.2]
  have a := abs_le.1 (A x hx); have c := abs_le.1 (B y hy)
  have hx' : (x:ℝ) ≤ 3 := by exact_mod_cast hx
  have hy' : (y:ℝ) ≤ 3 := by exact_mod_cast hy
  have d1 : (x:ℝ) * ((2+4*K)/q) ≤ 3 * ((2+4*K)/q) := mul_le_mul_of_nonneg_right hx' (by positivity)
  have d2 : (y:ℝ) * (2*K) ≤ 3 * (2*K) := mul_le_mul_of_nonneg_right hy' (by positivity)
  rw [abs_le]; constructor <;> linarith [a.1, a.2, c.1, c.2]

/-- diagonal differences of g0-sums -/
lemma Sg_diag (p q K : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1) (hK : KeyBd p q K b)
    (t x y : ℕ) (hx : x ≤ 2) (hy : y ≤ 2) :
    |p * (Sm p q (g0 b) t x y - Sm p q (g0 b) t (x+1) (y+1)) - (p-q) * Sm p q (ff b) t 0 0| ≤ 2 + 2*(6*K + 3 * ((2+4*K)/q)) := by
  have hf : ∀ x y, Sm p q (ff b) t x y = Sm p q (g0 b) t x y - Sm p q (g0 b) t (x+1) y := by
    intro x y; unfold Sm; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := GG_lin p q 1 (-1) (g0 b) (fun x y => g0 b (x+1) y) s x y
    rw [GG_shiftA] at this
    have e : ff b = fun x y => 1 * g0 b x y + (-1) * g0 b (x+1) y := by funext x y; rw [ff_g0]; ring
    rw [e, this]; ring
  have h0 := Sm_tel p q hq hqp hp (g0 b) (fun x y => by rw [abs_of_nonneg (g0_bd b hb x y).1]; exact (g0_bd b hb x y).2) t (x+1) y
  -- use telescoping at (x, y)
  have h0' := Sm_tel p q hq hqp hp (g0 b) (fun x y => by rw [abs_of_nonneg (g0_bd b hb x y).1]; exact (g0_bd b hb x y).2) t x y
  have a1 := SfAll p q K hq hqp hp b hb hK t x y (by omega) (by omega)
  have a2 := SfAll p q K hq hqp hp b hb hK t x (y+1) (by omega) (by omega)
  set Z := 6*K + 3 * ((2+4*K)/q)
  unfold TT at h0'
  have f1 := hf x y; have f2 := hf x (y+1)
  set F := Sm p q (ff b) t 0 0
  set f00 := Sm p q (ff b) t x y
  set f01 := Sm p q (ff b) t x (y+1)
  set A := Sm p q (g0 b) t x y
  set B := Sm p q (g0 b) t x (y+1)
  set C := Sm p q (g0 b) t (x+1) y
  set D := Sm p q (g0 b) t (x+1) (y+1)
  have e : p*(A - D) - (p-q)*F = -((1-q)*((1-p)*A+p*B)+q*((1-p)*C+p*D) - A) - q*(1-p)*(f00 - F) + p*(1-q)*(f01 - F) := by
    rw [f1, f2]; ring
  have hZ : 0 ≤ Z := (abs_nonneg _).trans a1
  rw [e]
  have b1 : |q*(1-p)*(f00-F)| ≤ Z := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)).trans a1
  have b2 : |p*(1-q)*(f01-F)| ≤ Z := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)).trans a2
  have b0 := abs_le.1 h0'; have b1 := abs_le.1 b1; have b2 := abs_le.1 b2
  rw [abs_le]; constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2]


lemma lam_ex (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) : ∃ l κ : ℝ, 0 < l ∧ l < 1 ∧ 0 < κ ∧ κ < 1 ∧ (1-q+q*l⁻¹)*(1-p+p*l) = κ := by
  have hp0 : 0 < p := by linarith
  have h1 : q/p < 1 := by rw [div_lt_one hp0]; exact hqp
  have h2 : 0 < q/p := by positivity
  set l := (1+q/p)/2 with hl
  have l0 : 0 < l := by linarith
  have l1 : l < 1 := by linarith
  have h3 : q < p*l := by have : q = p*(q/p) := by field_simp
                          nlinarith
  refine ⟨l, _, l0, l1, ?_, ?_, rfl⟩
  · have : 0 < l⁻¹ := by positivity
    have : 0 < 1-q+q*l⁻¹ := by nlinarith
    have : 0 < 1-p+p*l := by nlinarith
    positivity
  · have : (1-q+q*l⁻¹)*(1-p+p*l) = 1 - (1-l)*(p*l-q)/l - p*q*(1-l)^2/l := by field_simp; ring
    rw [this]
    have a : 0 < (1-l)*(p*l-q)/l := by apply div_pos (mul_pos _ _) l0 <;> linarith
    have b : 0 ≤ p*q*(1-l)^2/l := by positivity
    linarith

lemma Bn_pow (r m : ℝ) (s : ℕ) : Bn r (fun a => m^a) s = (1-r+r*m)^s := by
  induction s with
  | zero => simp [Bn, binomMass]
  | succ s ih =>
    rw [Bn_succ]
    have : (fun a : ℕ => m^(a+1)) = fun a => m * m^a := by funext a; ring
    rw [this, Bn_mul, ih]; ring

lemma bm_pow (r m : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (hm : 0 ≤ m) (s a : ℕ) : binomMass r s a * m^a ≤ (1-r+r*m)^s := by
  rw [← Bn_pow]
  have nn : ∀ a, 0 ≤ binomMass r s a * m^a := fun a => mul_nonneg (binom_nonneg r h0 h1 s a) (by positivity)
  by_cases h : a < s+1
  · exact Finset.single_le_sum (f := fun a => binomMass r s a * m^a) (fun a _ => nn a) (Finset.mem_range.2 h)
  · rw [binom_gt r s a (by omega), zero_mul]; exact Finset.sum_nonneg fun a _ => nn a

lemma GG_pow (p q l κ : ℝ) (h : (1-q+q*l⁻¹)*(1-p+p*l) = κ) (s : ℕ) : ∀ x y, GG p q (fun x y => l⁻¹^x * l^y) s x y = κ^s * (l⁻¹^x * l^y) := by
  induction s with
  | zero => intro x y; simp [GG]
  | succ s ih => intro x y; simp only [GG, TT, ih]; rw [← h]; ring

lemma geomLe (κ : ℝ) (h0 : 0 ≤ κ) (h1 : κ < 1) (t : ℕ) : ∑ s ∈ Finset.range t, κ^s ≤ 1/(1-κ) := by
  rw [one_div, ← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ (fun _ _ => by positivity)

lemma dd_bd (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) : ∃ K, 0 ≤ K ∧ ∀ t x y, x ≤ 3 → Sm p q dd t x y ≤ K := by
  obtain ⟨l, κ, l0, l1, k0, k1, hk⟩ := lam_ex p q hq hqp hp
  have hl : 1 ≤ l⁻¹ := (one_le_inv₀ l0).2 l1.le
  refine ⟨l⁻¹^3 * (1/(1-κ)), mul_nonneg (by positivity) (by apply div_nonneg <;> linarith), fun t x y hx => ?_⟩
  have h : ∀ x y, dd x y ≤ l⁻¹^x * l^y := by
    intro x y; unfold dd; split_ifs with h
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      have : l⁻¹^(y+n) * l^y = l⁻¹^n := by rw [pow_add, mul_right_comm, ← mul_pow, inv_mul_cancel₀ l0.ne', one_pow, one_mul]
      rw [this]; exact one_le_pow₀ hl
    · positivity
  unfold Sm
  calc _ ≤ ∑ s ∈ Finset.range t, l⁻¹^3 * κ^s := by
        refine Finset.sum_le_sum fun s _ => (GG_mono p q hq hqp hp _ _ h s x y).trans ?_
        rw [GG_pow p q l κ hk]
        have a : l⁻¹^x ≤ l⁻¹^3 := pow_le_pow_right₀ hl hx
        have b : l^y ≤ 1 := pow_le_one₀ l0.le l1.le
        have : l⁻¹^x * l^y ≤ l⁻¹^3 := by calc _ ≤ l⁻¹^3 * 1 := mul_le_mul a b (by positivity) (by positivity)
                                            _ = _ := mul_one _
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right this (by positivity)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (geomLe κ k0.le k1 t) (by positivity)

lemma occ (p : ℝ) (hp0 : 0 < p) (hp : p ≤ 1) (B t : ℕ) : ∑ s ∈ Finset.range t, binomMass p s B ≤ 1/p := by
  induction B with
  | zero =>
    have : ∀ s, binomMass p s 0 = (1-p)^s := by intro s; simp [binomMass]
    simp only [this]
    have := geomLe (1-p) (by linarith) (by linarith) t
    simpa using this
  | succ B ih =>
    have h1 : ∑ s ∈ Finset.range (t+1), binomMass p s (B+1) = p * ∑ s ∈ Finset.range t, binomMass p s B + (1-p) * ∑ s ∈ Finset.range t, binomMass p s (B+1) := by
      rw [Finset.sum_range_succ', binom_gt p 0 (B+1) (by omega)]
      simp only [binom_succ, Finset.sum_add_distrib, Finset.mul_sum]; ring
    rw [Finset.sum_range_succ] at h1
    have := binom_nonneg p hp0.le hp t (B+1)
    refine le_trans ?_ ih
    nlinarith

lemma Tel1 (b : ℕ → ℝ) (a m : ℕ) (h : a < m) (N : ℕ) (hN : m ≤ N) :
    ∑ k ∈ Finset.Ico m N, b k * ∏ j ∈ Finset.Ioo a k, (1 - b j) = ∏ j ∈ Finset.Ioo a m, (1 - b j) - ∏ j ∈ Finset.Ioo a N, (1 - b j) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have e : Finset.Ioo a (N+1) = insert N (Finset.Ioo a N) := by ext k; simp; omega
    rw [Finset.sum_Ico_succ_top hN, ih, e, Finset.prod_insert (by simp)]; ring

lemma Tel2 (b : ℕ → ℝ) (m : ℕ) : ∑ a ∈ Finset.range m, b a * ∏ j ∈ Finset.Ioo a m, (1 - b j) = 1 - ∏ j ∈ Finset.range m, (1 - b j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have e0 : Finset.Ioo m (m+1) = ∅ := by ext k; simp
    have e : ∀ a ∈ Finset.range m, b a * ∏ j ∈ Finset.Ioo a (m+1), (1 - b j) = (1 - b m) * (b a * ∏ j ∈ Finset.Ioo a m, (1 - b j)) := by
      intro a ha
      have := Finset.mem_range.1 ha
      have e : Finset.Ioo a (m+1) = insert m (Finset.Ioo a m) := by ext k; simp; omega
      rw [e, Finset.prod_insert (by simp)]; ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ih, e0]; simp; ring

lemma straddle (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1) (m N : ℕ) : ∑ a ∈ Finset.range m, ∑ k ∈ Finset.Ico m N, cc b a k ≤ 1 := by
  by_cases hN : m ≤ N
  swap
  · rw [Finset.Ico_eq_empty (by omega)]; simp
  calc _ ≤ ∑ a ∈ Finset.range m, b a * ∏ j ∈ Finset.Ioo a m, (1 - b j) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha := Finset.mem_range.1 ha
        have : ∑ k ∈ Finset.Ico m N, cc b a k = b a * ∑ k ∈ Finset.Ico m N, b k * ∏ j ∈ Finset.Ioo a k, (1 - b j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
          have := (Finset.mem_Ico.1 hk).1
          unfold cc; rw [if_pos (by omega)]; ring
        rw [this, Tel1 b a m ha N hN]
        exact mul_le_mul_of_nonneg_left (by linarith [(prod_unit b hb (Finset.Ioo a N)).1]) (hb a).1
    _ ≤ 1 := by rw [Tel2]; linarith [(prod_unit b hb (Finset.range m)).1]

noncomputable def hh (m : ℕ) : ℝ := (m:ℝ)^(-(5/4:ℝ))
lemma hh_nn (m : ℕ) : 0 ≤ hh m := by unfold hh; positivity

lemma hh_sum : ∃ Z, 0 ≤ Z ∧ ∀ N, ∑ m ∈ Finset.range N, hh m ≤ Z := by
  have : Summable hh := by unfold hh; exact Real.summable_nat_rpow.2 (by norm_num)
  exact ⟨∑' m, hh m, tsum_nonneg hh_nn, fun N => this.sum_le_tsum _ fun m _ => hh_nn m⟩

lemma cc_sum (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1) (N : ℕ) :
    ∑ a ∈ Finset.range N, ∑ k ∈ Finset.range N, cc b a k * (((k:ℝ) - a) * hh k) ≤ ∑ m ∈ Finset.range N, hh m := by
  calc _ ≤ ∑ a ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range N, (if a < m ∧ m ≤ k then cc b a k * hh m else 0) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun k hk => ?_
        have hk := Finset.mem_range.1 hk
        by_cases h : a < k
        swap
        · have : cc b a k = 0 := by unfold cc; rw [if_neg h]
          simp [this]
        rw [← Finset.sum_filter]
        have e : (Finset.range N).filter (fun m => a < m ∧ m ≤ k) = Finset.Ioc a k := by ext m; simp; omega
        rw [e, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (cc_nn b hb a k)
        have : ∑ m ∈ Finset.Ioc a k, hh k ≤ ∑ m ∈ Finset.Ioc a k, hh m := by
          refine Finset.sum_le_sum fun m hm => ?_
          have := Finset.mem_Ioc.1 hm
          unfold hh
          exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast this.2) (by norm_num)
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub h.le] at this
        exact this
    _ = ∑ m ∈ Finset.range N, hh m * ∑ a ∈ Finset.range m, ∑ k ∈ Finset.Ico m N, cc b a k := by
        rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm := Finset.mem_range.1 hm
        rw [Finset.mul_sum]
        have e1 : (Finset.range m) = (Finset.range N).filter (fun a => a < m) := by ext a; simp; omega
        have e2 : (Finset.Ico m N) = (Finset.range N).filter (fun a => m ≤ a) := by ext a; simp; omega
        rw [e1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : a < m
        · simp only [h, true_and, if_true]
          rw [e2, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
        · simp [h]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun m _ => ?_
        exact mul_le_of_le_one_right (hh_nn m) (straddle b hb m N)



/-- joint occupation estimate -/
lemma Qbd (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) : ∃ K, 0 ≤ K ∧ ∀ t A B x y : ℕ, x ≤ 3 → y ≤ 3 → x + A < y + B →
    ∑ s ∈ Finset.range t, binomMass q s A * binomMass p s B ≤ K * ((((y+B:ℕ):ℝ) - (x+A:ℕ)) * hh (y+B)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨l, κ, l0, l1, k0, k1, hk⟩ := lam_ex p q hq hqp hp
  obtain ⟨K0, hK0, HA⟩ := atom_bd q hq (by linarith)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < l^2 by positivity) k1
  set τ := κ^(1/4:ℝ) with hτ
  have t0 : 0 < τ := by positivity
  have t1 : τ < 1 := Real.rpow_lt_one k0.le k1 (by norm_num)
  have t4 : τ^4 = κ := by rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul k0.le]; norm_num
  have hT := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (show |τ| < 1 by rw [abs_of_pos t0]; exact t1)).bddAbove_range
  obtain ⟨C, hC⟩ := hT
  have hC' : ∀ m : ℕ, (m:ℝ)^2 * τ^m ≤ C := fun m => hC ⟨m, rfl⟩
  have hC0 : 0 ≤ C := by have := hC' 0; simpa using this
  have h1t : 0 < 1 - τ := by linarith
  refine ⟨C/τ^3 * (1/(1-τ)) + K0*(4:ℝ)^(1/4:ℝ)*(1/p)*(16*n), by positivity, fun t A B x y hx hy hlt => ?_⟩
  have hd : (1:ℝ) ≤ ((y+B:ℕ):ℝ) - (x+A:ℕ) := by
    have : ((x+A:ℕ):ℝ) + 1 ≤ (y+B:ℕ) := by exact_mod_cast hlt
    linarith
  have hyB : 0 < y+B := by omega
  have hyB' : (1:ℝ) ≤ ((y+B:ℕ):ℝ) := by exact_mod_cast hyB
  have hh0 := hh_nn (y+B)
  have nnP : ∀ s, 0 ≤ binomMass q s A * binomMass p s B := fun s => mul_nonneg (binom_nonneg q hq.le (by linarith) _ _) (binom_nonneg p hp0.le hp _ _)
  have hli : 0 < l⁻¹ := by positivity
  by_cases hc : n*B ≤ B + n*A
  · -- exponential case
    have X : (l^A * l⁻¹^B) * τ^(2*B) ≤ 1 := by
      by_cases hAB : B ≤ A
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hAB
        have : l^(B+d) * l⁻¹^B = l^d := by rw [pow_add, mul_right_comm, ← mul_pow, mul_inv_cancel₀ l0.ne', one_pow, one_mul]
        rw [this]; exact mul_le_one₀ (pow_le_one₀ l0.le l1.le) (by positivity) (pow_le_one₀ t0.le t1.le)
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show A ≤ B by omega)
        have e : l^A * l⁻¹^(A+d) = l⁻¹^d := by rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ l0.ne', one_pow, one_mul]
        rw [e]
        have hnd : n*d ≤ A+d := by nlinarith
        have h2 : (l⁻¹^d * τ^(2*(A+d)))^2 ≤ 1 := by
          have : (l⁻¹^d * τ^(2*(A+d)))^2 = (l⁻¹^2)^d * κ^(A+d) := by rw [← t4]; ring
          rw [this]
          calc _ ≤ (l⁻¹^2)^d * (l^2)^d := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                calc κ^(A+d) ≤ κ^(n*d) := pow_le_pow_of_le_one k0.le k1.le hnd
                  _ = (κ^n)^d := by rw [pow_mul]
                  _ ≤ _ := pow_le_pow_left₀ (by positivity) hn.le d
            _ = 1 := by rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ l0.ne']; simp
        exact (abs_le_one_iff_mul_self_le_one.2 (by rw [← sq]; exact h2)) |> (le_abs_self _).trans
    have P1 : ∀ s, binomMass q s A * binomMass p s B ≤ τ^B * τ^s := by
      intro s
      by_cases hs : s < B
      · rw [binom_gt p s B hs, mul_zero]; positivity
      · have a := bm_pow q l⁻¹ hq.le (by linarith) hli.le s A
        have b := bm_pow p l hp0.le hp l0.le s B
        have c : (binomMass q s A * l⁻¹^A) * (binomMass p s B * l^B) ≤ κ^s := by
          rw [← hk, mul_pow]
          have : 0 ≤ binomMass p s B := binom_nonneg p hp0.le hp _ _
          have : 0 ≤ (1 - q + q*l⁻¹) := by nlinarith
          exact mul_le_mul a b (by positivity) (by positivity)
        have d : binomMass q s A * binomMass p s B = ((binomMass q s A * l⁻¹^A) * (binomMass p s B * l^B)) * (l^A * l⁻¹^B) := by
          have e1 : l⁻¹^A * l^A = 1 := by rw [← mul_pow, inv_mul_cancel₀ l0.ne', one_pow]
          have e2 : l⁻¹^B * l^B = 1 := by rw [← mul_pow, inv_mul_cancel₀ l0.ne', one_pow]
          linear_combination (-(binomMass q s A * binomMass p s B) * (l⁻¹^B * l^B)) * e1 - (binomMass q s A * binomMass p s B) * e2
        rw [d]
        have h5 : κ^s ≤ τ^(2*B) * (τ^B * τ^s) := by
          have : κ^s = τ^(2*s) * (τ^s * τ^s) := by rw [← t4]; ring
          rw [this]
          have m1 : τ^(2*s) ≤ τ^(2*B) := pow_le_pow_of_le_one t0.le t1.le (by omega)
          have m2 : τ^s ≤ τ^B := pow_le_pow_of_le_one t0.le t1.le (by omega)
          gcongr
        calc _ ≤ (τ^(2*B) * (τ^B * τ^s)) * (l^A * l⁻¹^B) := mul_le_mul_of_nonneg_right (c.trans h5) (by positivity)
          _ = ((l^A * l⁻¹^B) * τ^(2*B)) * (τ^B * τ^s) := by ring
          _ ≤ 1 * (τ^B * τ^s) := mul_le_mul_of_nonneg_right X (by positivity)
          _ = _ := one_mul _
    have S1 : ∑ s ∈ Finset.range t, binomMass q s A * binomMass p s B ≤ τ^B * (1/(1-τ)) := by
      refine (Finset.sum_le_sum fun s _ => P1 s).trans ?_
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (geomLe τ t0.le t1 t) (by positivity)
    have S2 : τ^B ≤ C/τ^3 * hh (y+B) := by
      have h6 := hC' (B+3)
      have h7 : (((y+B:ℕ):ℝ))^2 * τ^(B+3) ≤ C := by
        refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)) h6
        exact_mod_cast (by omega : y+B ≤ B+3)
      have h8 : ((y+B:ℕ):ℝ)^(-(2:ℝ)) ≤ hh (y+B) := Real.rpow_le_rpow_of_exponent_le hyB' (by norm_num)
      rw [Real.rpow_neg (by linarith), show ((2:ℝ)) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h8
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h8 (by positivity))
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc _ = _ := by ring
        _ ≤ C := h7
    calc _ ≤ (C/τ^3 * hh (y+B)) * (1/(1-τ)) := S1.trans (mul_le_mul_of_nonneg_right S2 (by positivity))
      _ = (C/τ^3 * (1/(1-τ))) * (1 * hh (y+B)) := by ring
      _ ≤ (C/τ^3 * (1/(1-τ))) * ((((y+B:ℕ):ℝ) - (x+A:ℕ)) * hh (y+B)) := by gcongr
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith) hh0)
        have : 0 ≤ K0*(4:ℝ)^(1/4:ℝ)*(1/p)*(16*n) := by positivity
        linarith
  · push Not at hc
    have hAB : A < B := by
      by_contra h
      have := Nat.mul_le_mul_left n (not_lt.1 h); omega
    have hB1 : 1 ≤ B := by omega
    have c1 : (B:ℝ) ≤ n * (B - A) := by
      have : ((B + n*A : ℕ):ℝ) ≤ (n*B:ℕ) := by exact_mod_cast hc.le
      push_cast at this; linarith
    have c2 : ((B:ℝ) - A) ≤ 4 * (((y+B:ℕ):ℝ) - (x+A:ℕ)) := by
      have : ((B + 4*(x+A):ℕ):ℝ) ≤ (A + 4*(y+B):ℕ) := by exact_mod_cast (by omega)
      push_cast at this ⊢; linarith
    have c3 : ((y+B:ℕ):ℝ) ≤ 4*B := by exact_mod_cast (by omega : y+B ≤ 4*B)
    have c4 : ((y+B:ℕ):ℝ) ≤ (16*n) * (((y+B:ℕ):ℝ) - (x+A:ℕ)) := by
      have : (n:ℝ) * (B-A) ≤ n * (4 * (((y+B:ℕ):ℝ) - (x+A:ℕ))) := mul_le_mul_of_nonneg_left c2 (by positivity)
      linarith
    have S1 : ∑ s ∈ Finset.range t, binomMass q s A * binomMass p s B ≤ K0*((B:ℝ)+1)^(-(1/4:ℝ)) * (1/p) := by
      refine le_trans (Finset.sum_le_sum fun s _ => ?_) (le_trans (le_of_eq (Finset.mul_sum _ (fun s => binomMass p s B) _).symm) (mul_le_mul_of_nonneg_left (occ p hp0 hp B t) (by positivity)))
      by_cases hs : s < B
      · rw [binom_gt p s B hs]; simp
      · refine mul_le_mul_of_nonneg_right ((HA s A).trans ?_) (binom_nonneg p hp0.le hp _ _)
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)) hK0.le
        have : (B:ℝ) ≤ s := by exact_mod_cast not_lt.1 hs
        linarith
    have S2 : ((B:ℝ)+1)^(-(1/4:ℝ)) ≤ (4:ℝ)^(1/4:ℝ) * (((y+B:ℕ):ℝ) * hh (y+B)) := by
      have e : ((y+B:ℕ):ℝ) * hh (y+B) = ((y+B:ℕ):ℝ)^(-(1/4:ℝ)) := by
        unfold hh
        nth_rewrite 1 [← Real.rpow_one ((y+B:ℕ):ℝ)]
        rw [← Real.rpow_add (by linarith)]; norm_num
      rw [e]
      have : (((y+B:ℕ):ℝ)/4)^(-(1/4:ℝ)) = (4:ℝ)^(1/4:ℝ) * ((y+B:ℕ):ℝ)^(-(1/4:ℝ)) := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (show (0:ℝ) ≤ 4 by norm_num)]; field_simp
      rw [← this]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    calc _ ≤ K0*((4:ℝ)^(1/4:ℝ) * (((16*n) * (((y+B:ℕ):ℝ) - (x+A:ℕ))) * hh (y+B))) * (1/p) := by
          refine S1.trans ?_
          have := S2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c4 hh0) (by positivity))
          gcongr
      _ = (K0*(4:ℝ)^(1/4:ℝ)*(1/p)*(16*n)) * ((((y+B:ℕ):ℝ) - (x+A:ℕ)) * hh (y+B)) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith) hh0)
        have : 0 ≤ C/τ^3 * (1/(1-τ)) := by positivity
        linarith


lemma key_bd (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) : ∃ K, 0 ≤ K ∧ ∀ b : ℕ → ℝ, (∀ k, 0 ≤ b k ∧ b k ≤ 1) → KeyBd p q K b := by
  obtain ⟨K1, hK1, H1⟩ := dd_bd p q hq hqp hp
  obtain ⟨K2, hK2, H2⟩ := Qbd p q hq hqp hp
  obtain ⟨Z, hZ, H3⟩ := hh_sum
  refine ⟨K1 + K2*Z, by positivity, fun b hb t x y hx hy => ⟨?_, (H1 t x y hx).trans (by nlinarith [mul_nonneg hK2 hZ])⟩⟩
  have e : Sm p q (cc b) t x y = ∑ A ∈ Finset.range t, ∑ B ∈ Finset.range t, cc b (x+A) (y+B) * ∑ s ∈ Finset.range t, binomMass q s A * binomMass p s B := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
    unfold Sm
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs := Finset.mem_range.1 hs
    rw [GG_eq]; unfold Bn
    simp only [Finset.mul_sum]
    rw [Finset.sum_subset (Finset.range_mono (show s+1 ≤ t by omega))]
    · refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_subset (Finset.range_mono (show s+1 ≤ t by omega))]
      · exact Finset.sum_congr rfl fun B _ => by ring
      · intro B _ hB; rw [binom_gt p s B (by simpa using hB)]; simp
    · intro A _ hA; refine Finset.sum_eq_zero fun B _ => ?_
      rw [binom_gt q s A (by simpa using hA)]; simp
  rw [e]
  have h1 : ∀ A B, cc b (x+A) (y+B) * ∑ s ∈ Finset.range t, binomMass q s A * binomMass p s B ≤ K2 * (cc b (x+A) (y+B) * ((((y+B:ℕ):ℝ) - (x+A:ℕ)) * hh (y+B))) := by
    intro A B
    by_cases h : x+A < y+B
    · calc _ ≤ cc b (x+A) (y+B) * (K2 * ((((y+B:ℕ):ℝ) - (x+A:ℕ)) * hh (y+B))) := mul_le_mul_of_nonneg_left (H2 t A B x y hx hy h) (cc_nn b hb _ _)
        _ = _ := by ring
    · have : cc b (x+A) (y+B) = 0 := by unfold cc; rw [if_neg h]
      simp [this]
  set F : ℕ → ℕ → ℝ := fun a k => cc b a k * (((k:ℝ) - a) * hh k) with hF
  have hFnn : ∀ a k, 0 ≤ F a k := by
    intro a k; by_cases h : a < k
    · have : (a:ℝ) < k := by exact_mod_cast h
      exact mul_nonneg (cc_nn b hb _ _) (mul_nonneg (by linarith) (hh_nn _))
    · simp [hF, cc, h]
  have sh : ∀ (G : ℕ → ℝ) (x : ℕ), (∀ n, 0 ≤ G n) → x ≤ 3 → ∑ A ∈ Finset.range t, G (x+A) ≤ ∑ A ∈ Finset.range (t+3), G A := by
    intro G x hG hx
    have := Finset.sum_Ico_eq_sum_range G x (x+t)
    rw [show x + t - x = t by omega] at this
    rw [← this]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => hG a
    simp at ha ⊢; omega
  calc _ ≤ ∑ A ∈ Finset.range t, ∑ B ∈ Finset.range t, K2 * F (x+A) (y+B) := Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => h1 A B
    _ = K2 * ∑ A ∈ Finset.range t, ∑ B ∈ Finset.range t, F (x+A) (y+B) := by simp only [Finset.mul_sum]
    _ ≤ K2 * ∑ a ∈ Finset.range (t+3), ∑ k ∈ Finset.range (t+3), F a k := by
        refine mul_le_mul_of_nonneg_left ?_ hK2
        refine (Finset.sum_le_sum fun A _ => sh (F (x+A)) y (hFnn _) hy).trans ?_
        exact sh (fun a => ∑ k ∈ Finset.range (t+3), F a k) x (fun a => Finset.sum_nonneg fun k _ => hFnn a k) hx
    _ ≤ K2 * Z := mul_le_mul_of_nonneg_left ((cc_sum b hb (t+3)).trans (H3 _)) hK2
    _ ≤ _ := by linarith


noncomputable def tht (p q : ℝ) : ℝ := 1 - retention p q

lemma tht_facts (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) :
    0 ≤ tht p q ∧ tht p q < 1 ∧ tht p q * (p*(1-q)) = q*(1-p) ∧ 0 < retention p q ∧ retention p q ≤ 1 ∧ 1 - tht p q = retention p q := by
  have h1 : 0 < p := by linarith
  have h2 : 0 < 1 - q := by linarith
  have a : 0 < retention p q := by unfold retention; apply div_pos (by linarith) (by positivity)
  have b : retention p q ≤ 1 := by unfold retention; rw [div_le_one (by positivity)]; nlinarith
  refine ⟨by unfold tht; linarith, by unfold tht; linarith, ?_, a, b, by unfold tht; ring⟩
  unfold tht retention; field_simp; ring

noncomputable def ind (b : Bool) : ℝ := if b then 1 else 0
lemma ind_bd (b : Bool) : 0 ≤ ind b ∧ ind b ≤ 1 := by cases b <;> simp [ind]
noncomputable def Pw (p q : ℝ) (u : ℕ → ℝ) (s x : ℕ) : ℝ := ∫ w, ind (white p q u w s x) ∂drawLaw
noncomputable def XX (p q : ℝ) (u : ℕ → ℝ) (s : ℕ) (w : Draw) : ℝ := ind (white p q u w s 0) * (1 - ind (white p q u w (s+1) 0))

lemma ind_meas (p q : ℝ) (u : ℕ → ℝ) (s x : ℕ) : Measurable fun w => ind (white p q u w s x) :=
  (Measurable.of_discrete (f := ind)).comp (white_meas p q u s x)

lemma bint (f : Draw → ℝ) (hf : Measurable f) (C : ℝ) (h : ∀ w, |f w| ≤ C) : Integrable f drawLaw :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall h)

lemma ind_int (p q : ℝ) (u : ℕ → ℝ) (s x : ℕ) : Integrable (fun w => ind (white p q u w s x)) drawLaw :=
  bint _ (ind_meas p q u s x) 1 fun w => by rw [abs_of_nonneg (ind_bd _).1]; exact (ind_bd _).2

lemma XX_meas (p q : ℝ) (u : ℕ → ℝ) (s : ℕ) : Measurable (XX p q u s) := by
  unfold XX; exact (ind_meas p q u s 0).mul (measurable_const.sub (ind_meas p q u (s+1) 0))
lemma XX_bd (p q : ℝ) (u : ℕ → ℝ) (s : ℕ) (w : Draw) : 0 ≤ XX p q u s w ∧ XX p q u s w ≤ 1 := by
  unfold XX; have a := ind_bd (white p q u w s 0); have b := ind_bd (white p q u w (s+1) 0)
  exact ⟨mul_nonneg a.1 (by linarith), mul_le_one₀ a.2 (by linarith) (by linarith)⟩
lemma XX_int (p q : ℝ) (u : ℕ → ℝ) (s : ℕ) : Integrable (XX p q u s) drawLaw :=
  bint _ (XX_meas p q u s) 1 fun w => by rw [abs_of_nonneg (XX_bd p q u s w).1]; exact (XX_bd p q u s w).2

lemma vv_ind (th : ℝ) (b : Bool) : vv th b = 1 - (1-th) * ind b := by cases b <;> simp [vv, ind]

lemma Pw_nn (p q : ℝ) (u : ℕ → ℝ) (s x : ℕ) : 0 ≤ Pw p q u s x ∧ Pw p q u s x ≤ 1 := by
  constructor
  · exact integral_nonneg fun w => (ind_bd _).1
  · have := integral_mono (ind_int p q u s x) (integrable_const (1:ℝ)) (fun w => (ind_bd (white p q u w s x)).2)
    simpa [Pw] using this

lemma Pw_formula (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (s x : ℕ) :
    retention p q * Pw p q u s x = GG p q (g0 (fun k => retention p q * u k)) s x (x+1) - tht p q * GG p q (g0 (fun k => retention p q * u k)) s (x+1) x := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := tht_facts p q hq hqp hp
  have := Phi_formula p q (tht p q) hq hqp hp h0 h1.le h2 u hu s x 1
  rw [h5, pow_one] at this
  rw [← this]
  unfold Phi Pw
  simp only [Nat.Ico_succ_singleton, Finset.prod_singleton, vv_ind, h5]
  rw [integral_sub (integrable_const _) ((ind_int p q u s x).const_mul _), integral_const_mul]; simp

lemma lin3 (f1 f2 f3 : Draw → ℝ) (h1 : Integrable f1 drawLaw) (h2 : Integrable f2 drawLaw) (h3 : Integrable f3 drawLaw) (c0 c1 c2 c3 : ℝ) :
    ∫ w, (c0 + c1 * f1 w + c2 * f2 w + c3 * f3 w) ∂drawLaw = c0 + c1 * ∫ w, f1 w ∂drawLaw + c2 * ∫ w, f2 w ∂drawLaw + c3 * ∫ w, f3 w ∂drawLaw := by
  have a1 : Integrable (fun w => c0 + c1 * f1 w) drawLaw := (integrable_const _).add (h1.const_mul _)
  have a2 : Integrable (fun w => c0 + c1 * f1 w + c2 * f2 w) drawLaw := a1.add (h2.const_mul _)
  rw [integral_add a2 (h3.const_mul _), integral_add a1 (h2.const_mul _), integral_add (integrable_const _) (h1.const_mul _)]
  simp only [integral_const_mul]; simp

lemma EX_eq (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (u : ℕ → ℝ) (s : ℕ) :
    ∫ w, XX p q u s w ∂drawLaw = q/(p-q) * (Pw p q u (s+1) 0 - Pw p q u s 0 + p * (Pw p q u s 0 - Pw p q u s 1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := tht_facts p q hq hqp hp
  set th := tht p q
  set r := retention p q
  have e1 := step_aux p q th hq hqp hp h0 h1.le h2 u s (fun w => ind (white p q u w s 0)) (ind_meas p q u s 0)
    (fun w => by rw [abs_of_nonneg (ind_bd _).1]; exact (ind_bd _).2) (fun c w w' => by simp only [white_piece_past]) {0} ∅ (by simp)
  have e2 := step_aux p q th hq hqp hp h0 h1.le h2 u s (fun w => 1) measurable_const (by simp) (by simp) {0} ∅ (by simp)
  simp only [Finset.prod_empty, mul_one, Finset.union_empty, Finset.prod_singleton, one_mul, zero_add, vv_ind, h5] at e1 e2
  have fm : Measurable fun w => fvv p q th (white p q u w s 0) (white p q u w s 1) :=
    (Measurable.of_discrete (f := fun z : Bool × Bool => fvv p q th z.1 z.2)).comp ((white_meas p q u s 0).prodMk (white_meas p q u s 1))
  have fi : Integrable (fun w => fvv p q th (white p q u w s 0) (white p q u w s 1)) drawLaw := bint _ fm 1 fun w => by
    have := fvv_bd p q th hq hqp hp h0 h1.le (white p q u w s 0) (white p q u w s 1)
    rw [abs_of_nonneg this.1]; exact this.2
  have pq : p - q ≠ 0 := by linarith
  have key : ∀ x y : Bool, ind x * fvv p q th x y = q/(p-q) * (1 - fvv p q th x y) + (th - r*q/(p-q) + r*q*p/(p-q)) * ind x + (-(r*q*p/(p-q))) * ind y := by
    intro x y
    have hr : r = 1 - th := h5.symm
    rw [hr]
    cases x <;> cases y <;> simp only [ind, fvv, vv, if_true, if_false, Bool.false_eq_true] <;> field_simp
    · ring
    · ring
    · linear_combination 0 * h2
    · linear_combination (-(1-th) * p) * h2
  have i0 := ind_int p q u s 0
  have i1 := ind_int p q u s 1
  have i2 := ind_int p q u (s+1) 0
  have iX := XX_int p q u s
  have a1 : ∫ w, ind (white p q u w s 0) * (1 - r * ind (white p q u w (s+1) 0)) ∂drawLaw = (1-r) * Pw p q u s 0 + r * ∫ w, XX p q u s w ∂drawLaw := by
    have := lin3 _ _ _ i0 iX i0 0 (1-r) r 0
    simp only [zero_mul, add_zero, zero_add] at this
    unfold Pw; rw [← this]; congr 1; funext w; unfold XX; ring
  have a2 : ∫ w, (1 - r * ind (white p q u w (s+1) 0)) ∂drawLaw = 1 - r * Pw p q u (s+1) 0 := by
    have := lin3 _ _ _ i2 i0 i0 1 (-r) 0 0
    simp only [zero_mul, add_zero] at this
    unfold Pw; rw [sub_eq_add_neg, ← neg_mul, ← this]; congr 1; funext w; ring
  have a3 := lin3 _ _ _ fi i0 i1 (q/(p-q)) (-(q/(p-q))) (th - r*q/(p-q) + r*q*p/(p-q)) (-(r*q*p/(p-q)))
  have a4 : ∫ w, ind (white p q u w s 0) * fvv p q th (white p q u w s 0) (white p q u w s 1) ∂drawLaw = ∫ w, (q/(p-q) + -(q/(p-q)) * fvv p q th (white p q u w s 0) (white p q u w s 1) + (th - r*q/(p-q) + r*q*p/(p-q)) * ind (white p q u w s 0) + (-(r*q*p/(p-q))) * ind (white p q u w s 1)) ∂drawLaw := by
    congr 1; funext w; rw [key]; ring
  rw [a1, a4, a3] at e1
  rw [a2] at e2
  rw [← e2] at e1
  have hth : th = 1 - r := by linarith
  have hr0 : r ≠ 0 := h3.ne'
  change (1-r) * Pw p q u s 0 + r * _ = q/(p-q) + -(q/(p-q)) * (1 - r * Pw p q u (s+1) 0) + (th - r*q/(p-q) + r*q*p/(p-q)) * Pw p q u s 0 + -(r*q*p/(p-q)) * Pw p q u s 1 at e1
  apply mul_left_cancel₀ hr0
  rw [hth] at e1
  have e6 := eq_sub_of_add_eq' e1
  rw [e6]; field_simp; ring


lemma EN_close (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) : ∃ K, 0 ≤ K ∧ ∀ u : ℕ → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) → ∀ t,
    |∑ s ∈ Finset.range t, ∫ w, XX p q u s w ∂drawLaw - q * Sm p q (ff (fun k => retention p q * u k)) t 0 0| ≤ K := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := tht_facts p q hq hqp hp
  obtain ⟨K, hK, H⟩ := key_bd p q hq hqp hp
  set Z := 2 + 2*(6*K + 3 * ((2+4*K)/q)) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hpq : 0 < p - q := by linarith
  refine ⟨q/(p-q) * (1 + 2*Z/retention p q), by positivity, fun u hu t => ?_⟩
  have hb : ∀ k, 0 ≤ retention p q * u k ∧ retention p q * u k ≤ 1 := fun k => ⟨mul_nonneg h3.le (hu k).1, mul_le_one₀ h4 (hu k).1 (hu k).2⟩
  set b := fun k => retention p q * u k with hbd
  have d1 := Sg_diag p q K hq hqp hp b hb (H b hb) t 0 1 (by omega) (by omega)
  have d2 := Sg_diag p q K hq hqp hp b hb (H b hb) t 1 0 (by omega) (by omega)
  rw [← hZ] at d1 d2
  set F := Sm p q (ff b) t 0 0
  have e1 : ∑ s ∈ Finset.range t, ∫ w, XX p q u s w ∂drawLaw = q/(p-q) * (Pw p q u t 0 - Pw p q u 0 0 + p * ∑ s ∈ Finset.range t, (Pw p q u s 0 - Pw p q u s 1)) := by
    simp only [EX_eq p q hq hqp hp u]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub (fun s => Pw p q u s 0), ← Finset.mul_sum]
  have e2 : retention p q * ∑ s ∈ Finset.range t, (Pw p q u s 0 - Pw p q u s 1) =
      (Sm p q (g0 b) t 0 1 - Sm p q (g0 b) t 1 2) - tht p q * (Sm p q (g0 b) t 1 0 - Sm p q (g0 b) t 2 1) := by
    unfold Sm
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have a := Pw_formula p q hq hqp hp u hu s 0
    have b := Pw_formula p q hq hqp hp u hu s 1
    simp only [zero_add] at a
    norm_num at b
    linear_combination a - b
  set S := ∑ s ∈ Finset.range t, (Pw p q u s 0 - Pw p q u s 1)
  norm_num at d1 d2
  set D1 := Sm p q (g0 b) t 0 1 - Sm p q (g0 b) t 1 2
  set D2 := Sm p q (g0 b) t 1 0 - Sm p q (g0 b) t 2 1
  have e3 : p * S - (p-q)*F = ((p*D1 - (p-q)*F) - tht p q * (p*D2 - (p-q)*F))/retention p q := by
    rw [eq_div_iff h3.ne']; linear_combination p * e2 + (p-q)*F * h5
  have e4 : |p * S - (p-q)*F| ≤ 2*Z/retention p q := by
    rw [e3, abs_div, abs_of_pos h3]
    refine div_le_div_of_nonneg_right ?_ h3.le
    have : |tht p q * (p*D2 - (p-q)*F)| ≤ Z := by
      rw [abs_mul, abs_of_nonneg h0]; exact (mul_le_of_le_one_left (abs_nonneg _) h1.le).trans d2
    have a := abs_le.1 this; have b := abs_le.1 d1
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have e5 : q/(p-q) * (Pw p q u t 0 - Pw p q u 0 0 + p * S) - q * F = q/(p-q) * ((Pw p q u t 0 - Pw p q u 0 0) + (p*S - (p-q)*F)) := by
    field_simp; ring
  rw [e1, e5, abs_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have a := Pw_nn p q u t 0; have b := Pw_nn p q u 0 0; have c := abs_le.1 e4
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

noncomputable def fp (b : ℕ → ℝ) (i m : ℕ) : ℝ := b i * ∏ k ∈ Finset.Ioo i m, (1 - b k)
noncomputable def HH (p q : ℝ) (b : ℕ → ℝ) (s i : ℕ) : ℝ := binomMass q s i * Bn p (fun k => fp b i (k+1)) (s+1)

lemma fp_bd (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1) (i m : ℕ) : 0 ≤ fp b i m ∧ fp b i m ≤ 1 := by
  have := prod_unit b hb (Finset.Ioo i m)
  exact ⟨mul_nonneg (hb i).1 this.1, mul_le_one₀ (hb i).2 this.1 this.2⟩

lemma fp_anti (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1) (i m n : ℕ) (h : m ≤ n) : fp b i n ≤ fp b i m := by
  unfold fp
  refine mul_le_mul_of_nonneg_left ?_ (hb i).1
  exact Finset.prod_le_prod_of_subset_of_le_one (Finset.Ioo_subset_Ioo_right h) (fun k _ => by linarith [(hb k).2]) (fun k _ _ => by linarith [(hb k).1])

lemma Bn_nn (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (g : ℕ → ℝ) (hg : ∀ a, 0 ≤ g a) (s : ℕ) : 0 ≤ Bn r g s :=
  Finset.sum_nonneg fun a _ => mul_nonneg (binom_nonneg r h0 h1 _ _) (hg a)
lemma Bn_mono (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (g h : ℕ → ℝ) (hg : ∀ a, g a ≤ h a) (s : ℕ) : Bn r g s ≤ Bn r h s :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hg a) (binom_nonneg r h0 h1 _ _)
lemma Bn_c (r c : ℝ) (s : ℕ) : Bn r (fun _ => c) s = c := by
  unfold Bn; rw [← Finset.sum_mul, binom_sum r s (s+1) (by omega), one_mul]

lemma fp_lim (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1) (i : ℕ) : ∃ L, 0 ≤ L ∧ (∀ m, L ≤ fp b i m) ∧ Tendsto (fp b i) atTop (𝓝 L) := by
  have h := tendsto_atTop_ciInf (f := fp b i) (fun m n h => fp_anti b hb i m n h) ⟨0, by rintro _ ⟨m, rfl⟩; exact (fp_bd b hb i m).1⟩
  exact ⟨_, le_ciInf fun m => (fp_bd b hb i m).1, fun m => ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact (fp_bd b hb i m).1⟩ m, h⟩

lemma tail_hasSum (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1) (i k : ℕ) (L : ℝ) (hL : Tendsto (fp b i) atTop (𝓝 L)) :
    HasSum (fun d => if k < i+d+1 then cc b i (i+d+1) else 0) (fp b i (k+1) - L) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun d => by split_ifs; exacts [cc_nn b hb _ _, le_rfl])]
  have h2 : Tendsto (fun D => fp b i (k+1) - fp b i (i+1+D)) atTop (𝓝 (fp b i (k+1) - L)) :=
    tendsto_const_nhds.sub (hL.comp (tendsto_add_atTop_nat (i+1) |>.congr fun D => by ring))
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (k+1)] with D hD
  have h3 : fp b i (k+1) = fp b i (max (i+1) (k+1)) := by
    unfold fp; congr 2; ext j; simp; omega
  have h4 := Tel1 b i (max (i+1) (k+1)) (by omega) (i+1+D) (by omega)
  have h5 := Finset.sum_Ico_eq_sum_range (fun j => if k < j then cc b i j else 0) (i+1) (i+1+D)
  rw [show i+1+D-(i+1) = D by omega] at h5
  have h6 : ∑ d ∈ Finset.range D, (if k < i+d+1 then cc b i (i+d+1) else 0) = ∑ j ∈ Finset.Ico (i+1) (i+1+D), (if k < j then cc b i j else 0) := by
    rw [h5]; refine Finset.sum_congr rfl fun d _ => by rw [show i+1+d = i+d+1 by omega]
  rw [h6, ← Finset.sum_filter]
  have h7 : (Finset.Ico (i+1) (i+1+D)).filter (fun j => k < j) = Finset.Ico (max (i+1) (k+1)) (i+1+D) := by ext j; simp; omega
  rw [h7, h3]
  unfold fp; rw [← mul_sub, ← h4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := (Finset.mem_Ico.1 hj).1
  unfold cc; rw [if_pos (by omega)]; ring

lemma geomq (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (i N : ℕ) : ∑ n ∈ Finset.range N, binomMass q (i+n) i ≤ 1/q := by
  have h5 := Finset.sum_Ico_eq_sum_range (fun s => binomMass q s i) i (i+N)
  rw [show i+N-i = N by omega] at h5
  rw [← h5]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => binom_nonneg q hq.le hq1 _ _) (occ q hq hq1 i (i+N))
  simp at ha ⊢; omega

/-- gapWeight, summed in the other order -/
lemma gw (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (i : ℕ) (L : ℝ)
    (hL : Tendsto (fp (fun k => retention p q * u k) i) atTop (𝓝 L)) :
    HasSum (fun n => q * (binomMass q (i+n) i * (Bn p (fun k => fp (fun k => retention p q * u k) i (k+1)) (i+n+1) - L))) (gapWeight p q u i) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := tht_facts p q hq hqp hp
  have hb : ∀ k, 0 ≤ retention p q * u k ∧ retention p q * u k ≤ 1 := fun k => ⟨mul_nonneg h3.le (hu k).1, mul_le_one₀ h4 (hu k).1 (hu k).2⟩
  set b := fun k => retention p q * u k with hbd
  have hq1 : q ≤ 1 := by linarith
  have hp0 : 0 ≤ p := by linarith
  let R : ℕ → ℕ → ℝ := fun n j => ∑ k ∈ Finset.range j, binomMass p (i+n+1) k
  have R0 : ∀ n j, 0 ≤ R n j := fun n j => Finset.sum_nonneg fun _ _ => binom_nonneg p hp0 hp _ _
  have R1 : ∀ n j, R n j ≤ 1 := fun n j => by
    rw [← binom_sum p (i+n+1) (j+i+n+2) (by omega)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => binom_nonneg p hp0 hp _ _
  let f : ℕ → ℕ → ℝ := fun d n => cc b i (i+d+1) * (binomMass q (i+n) i * q * R n (i+d+1))
  have s1 : Summable fun d => cc b i (i+d+1) := by
    have := (tail_hasSum b hb i 0 L hL).summable
    simpa using this
  have s2 : Summable fun n => binomMass q (i+n) i * q := by
    refine (summable_of_sum_range_le (c := 1/q) (fun n => binom_nonneg q hq.le hq1 _ _) (fun N => geomq q hq hq1 i N)).mul_right q
  have s3 : Summable (Function.uncurry f) := by
    refine Summable.of_nonneg_of_le (fun z => ?_) (fun z => ?_) (s1.mul_of_nonneg s2 (fun d => cc_nn b hb _ _) (fun n => mul_nonneg (binom_nonneg q hq.le hq1 _ _) hq.le))
    · exact mul_nonneg (cc_nn b hb _ _) (mul_nonneg (mul_nonneg (binom_nonneg q hq.le hq1 _ _) hq.le) (R0 _ _))
    · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mul_nonneg (binom_nonneg q hq.le hq1 _ _) hq.le) (R1 _ _)) (cc_nn b hb _ _)
  have e1 : gapWeight p q u i = ∑' d, ∑' n, f d n := by
    unfold gapWeight
    refine tsum_congr fun d => ?_
    simp only [f]
    rw [tsum_mul_left]
    unfold race cc
    rw [if_pos (by omega)]
  have e2 : ∀ n, HasSum (fun d => f d n) (q * (binomMass q (i+n) i * (Bn p (fun k => fp b i (k+1)) (i+n+1) - L))) := by
    intro n
    have a : HasSum (fun d => ∑ k ∈ Finset.range (i+n+2), binomMass p (i+n+1) k * (if k < i+d+1 then cc b i (i+d+1) else 0))
        (∑ k ∈ Finset.range (i+n+2), binomMass p (i+n+1) k * (fp b i (k+1) - L)) :=
      hasSum_sum fun k _ => (tail_hasSum b hb i k L hL).mul_left _
    have b1 : ∑ k ∈ Finset.range (i+n+2), binomMass p (i+n+1) k * (fp b i (k+1) - L) = Bn p (fun k => fp b i (k+1)) (i+n+1) - L := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, binom_sum p (i+n+1) (i+n+2) (by omega), one_mul]; rfl
    rw [b1] at a
    have c := a.mul_left (q * binomMass q (i+n) i)
    rw [mul_assoc] at c
    refine c.congr_fun fun d => ?_
    simp only [f, R]
    have : ∑ k ∈ Finset.range (i+n+2), binomMass p (i+n+1) k * (if k < i+d+1 then cc b i (i+d+1) else 0) = cc b i (i+d+1) * ∑ k ∈ Finset.range (i+d+1), binomMass p (i+n+1) k := by
      have e : ∀ k, binomMass p (i+n+1) k * (if k < i+d+1 then cc b i (i+d+1) else 0) = cc b i (i+d+1) * (if k < i+d+1 then binomMass p (i+n+1) k else 0) := by
        intro k; split_ifs <;> ring
      simp only [e]; rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_filter]
      by_cases h : d ≤ n+1
      · congr 1; ext k; simp; omega
      · rw [show (Finset.range (i+n+2)).filter (fun k => k < i+d+1) = Finset.range (i+n+2) by ext k; simp; omega]
        rw [binom_sum p _ _ (by omega), binom_sum p _ _ (by omega)]
    rw [this]; ring
  rw [e1, ← s3.tsum_comm]
  have e3 := (s3.prod_symm.prod_factor)
  have s4 : Summable fun n => ∑' d, f d n := s3.prod_symm.prod
  have := s4.hasSum
  simpa only [(e2 _).tsum_eq] using this


lemma bm_pow_sum (r m : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (hm : 0 ≤ m) (s : ℕ) (S : Finset ℕ) : ∑ a ∈ S, binomMass r s a * m^a ≤ (1-r+r*m)^s := by
  classical
  rw [← Bn_pow]
  have nn : ∀ a, 0 ≤ binomMass r s a * m^a := fun a => mul_nonneg (binom_nonneg r h0 h1 s a) (by positivity)
  unfold Bn
  rw [← Finset.sum_filter_add_sum_filter_not S (fun a => a < s+1), Finset.sum_eq_zero (s := S.filter (fun a => ¬ a < s+1)) (fun a ha => by rw [binom_gt r s a (by have := (Finset.mem_filter.1 ha).2; omega), zero_mul]), add_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => Finset.mem_range.2 (Finset.mem_filter.1 ha).2) fun a _ _ => nn a

lemma HH_nn (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1) (s i : ℕ) : 0 ≤ HH p q b s i :=
  mul_nonneg (binom_nonneg q hq.le (by linarith) _ _) (Bn_nn p (by linarith) hp _ (fun _ => (fp_bd b hb _ _).1) _)

lemma HH_tail (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) : ∃ K, 0 ≤ K ∧ ∀ b : ℕ → ℝ, (∀ k, 0 ≤ b k ∧ b k ≤ 1) → ∀ t N : ℕ,
    ∑ s ∈ Finset.Ico t (t+N), ∑ i ∈ Finset.Icc 1 t, HH p q b s i ≤ K := by
  obtain ⟨l, κ, l0, l1, k0, k1, hk⟩ := lam_ex p q hq hqp hp
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one l0 k1
  have hp0 : 0 ≤ p := by linarith
  have hq1 : q ≤ 1 := by linarith
  set n := n0 + 1 with hnn
  have hn : κ^n < l := lt_of_le_of_lt (pow_le_pow_of_le_one k0.le k1.le (by omega)) hn0
  set η := l^(1/(n:ℝ)) with hη
  have e0 : 0 < η := by positivity
  have en : η^n = l := by rw [hη, ← Real.rpow_natCast, ← Real.rpow_mul l0.le]; field_simp; simp
  have hκη : κ < η := by
    by_contra h
    have := pow_le_pow_left₀ e0.le (not_lt.1 h) n; linarith
  have e1 : η ≤ 1 := Real.rpow_le_one l0.le l1.le (by positivity)
  set β := κ * η⁻¹ with hβ
  have b0 : 0 ≤ β := by positivity
  have b1 : β < 1 := by rw [hβ, ← div_eq_mul_inv, div_lt_one e0]; exact hκη
  refine ⟨1/(1-β) + 2*n*(1/q), by have : 0 < 1-β := by linarith
                                  positivity, fun b hb t N => ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have : 0 < 1-β := by linarith
    simp; positivity
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hli : 0 < l⁻¹ := by positivity
  set g : ℕ → ℝ := fun i => ∑ m ∈ Finset.Ioc i (2*t), ff b i m with hg
  have g0' : ∀ i, 0 ≤ g i := fun i => Finset.sum_nonneg fun m _ => (ff_bd b hb _ _).1
  -- pointwise
  have pt : ∀ s i k, t ≤ s → i ≤ t → fp b i (k+1) ≤ η⁻¹^s * (l⁻¹^i * l^k) + (n/t)*g i := by
    intro s i k hs hi
    by_cases h : n*k < n*i + s
    · have : 1 ≤ η⁻¹^s * (l⁻¹^i * l^k) := by
        have a : η^s ≤ l⁻¹^i * l^k := by
          by_cases hik : k ≤ i
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
            have : l⁻¹^(k+d) * l^k = l⁻¹^d := by rw [pow_add, mul_right_comm, ← mul_pow, inv_mul_cancel₀ l0.ne', one_pow, one_mul]
            rw [this]; exact (pow_le_one₀ e0.le e1).trans (one_le_pow₀ ((one_le_inv₀ l0).2 l1.le))
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ k by omega)
            have : l⁻¹^i * l^(i+d) = l^d := by rw [pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ l0.ne', one_pow, one_mul]
            rw [this, ← en, ← pow_mul]
            exact pow_le_pow_of_le_one e0.le e1 (by nlinarith)
        calc (1:ℝ) = η⁻¹^s * η^s := by rw [← mul_pow, inv_mul_cancel₀ e0.ne', one_pow]
          _ ≤ _ := mul_le_mul_of_nonneg_left a (by positivity)
      have := (fp_bd b hb i (k+1)).2
      have : 0 ≤ (n/t:ℝ)*g i := mul_nonneg (by positivity) (g0' i)
      linarith
    · push Not at h
      have hik : i < k := by
        by_contra h'
        have := Nat.mul_le_mul_left n (not_lt.1 h'); omega
      set r := min (k-i) t with hr
      have hnr : t ≤ n * r := by
        rw [hr]; rcases min_cases (k-i) t with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
        · rw [Nat.mul_sub]; omega
        · nlinarith
      have h2 : (r:ℝ) * fp b i (k+1) ≤ g i := by
        calc _ = ∑ m ∈ Finset.Ioc i (i+r), fp b i (k+1) := by simp
          _ ≤ ∑ m ∈ Finset.Ioc i (i+r), ff b i m := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm := Finset.mem_Ioc.1 hm
            have : ff b i m = fp b i m := by unfold ff fp; rw [if_pos hm.1]
            rw [this]; exact fp_anti b hb i m (k+1) (by omega)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (by omega)) fun m _ _ => (ff_bd b hb _ _).1
      have h3 : (t:ℝ) ≤ n * r := by exact_mod_cast hnr
      have h4 : fp b i (k+1) ≤ (n/t)*g i := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ht']
        have := (fp_bd b hb i (k+1)).1
        nlinarith [mul_le_mul_of_nonneg_left h3 this, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]
      have : 0 ≤ η⁻¹^s * (l⁻¹^i * l^k) := by positivity
      linarith
  have hB : ∀ s i, t ≤ s → i ≤ t → HH p q b s i ≤ (η⁻¹^s * (1-p+p*l)^s) * (binomMass q s i * l⁻¹^i) + binomMass q s i * ((n/t)*g i) := by
    intro s i hs hi
    have nq := binom_nonneg q hq.le hq1 s i
    have h1 := Bn_mono p hp0 hp _ _ (fun k => pt s i k hs hi) (s+1)
    rw [Bn_add, Bn_c, Bn_mul, Bn_mul, Bn_pow] at h1
    have h2 : (1-p+p*l)^(s+1) ≤ (1-p+p*l)^s := pow_le_pow_of_le_one (by nlinarith) (by nlinarith) (by omega)
    unfold HH
    calc _ ≤ binomMass q s i * (η⁻¹^s * (l⁻¹^i * (1-p+p*l)^s) + (n/t)*g i) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) nq
          gcongr
      _ = _ := by ring
  have hG : ∑ i ∈ Finset.Icc 1 t, g i ≤ 2*t := by
    calc _ ≤ ∑ i ∈ Finset.range (t+1), ∑ m ∈ Finset.range (2*t+1), ff b i m := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (t+1)) (fun i hi => by simp at hi ⊢; omega) fun i _ _ => g0' i).trans (Finset.sum_le_sum fun i _ => ?_)
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by simp at hi ⊢; omega) fun m _ _ => (ff_bd b hb _ _).1
      _ = ∑ m ∈ Finset.range (2*t+1), ∑ i ∈ Finset.range (t+1), ff b i m := Finset.sum_comm
      _ = ∑ m ∈ Finset.range (2*t), ∑ i ∈ Finset.range (t+1), ff b i (m+1) := by
          rw [Finset.sum_range_succ']; simp [ff]
      _ ≤ ∑ m ∈ Finset.range (2*t), (1:ℝ) := by
          refine Finset.sum_le_sum fun m _ => ?_
          calc _ ≤ ∑ i ∈ Finset.range (max (t+1) (m+1)), ff b i (m+1) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _)) fun _ _ _ => (ff_bd b hb _ _).1
            _ = ∑ i ∈ Finset.range (m+1), ff b i (m+1) := by
              symm; refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi => ?_
              unfold ff; rw [if_neg (by simpa using hi)]
            _ = 1 - ∏ j ∈ Finset.range (m+1), (1 - b j) := by
              rw [← Tel2]; refine Finset.sum_congr rfl fun i hi => ?_
              unfold ff; rw [if_pos (Finset.mem_range.1 hi)]
            _ ≤ 1 := by linarith [(prod_unit b hb (Finset.range (m+1))).1]
      _ = _ := by simp
  have S1 : ∀ s, ∑ i ∈ Finset.Icc 1 t, (η⁻¹^s * (1-p+p*l)^s) * (binomMass q s i * l⁻¹^i) ≤ β^s := by
    intro s
    rw [← Finset.mul_sum]
    have h1 := bm_pow_sum q l⁻¹ hq.le hq1 hli.le s (Finset.Icc 1 t)
    have : 0 ≤ 1-p+p*l := by nlinarith
    calc _ ≤ (η⁻¹^s * (1-p+p*l)^s) * (1-q+q*l⁻¹)^s := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by rw [hβ, ← hk, mul_pow, mul_pow]; ring
  have sub : Finset.Ico t (t+N) ⊆ Finset.range (t+N) := fun s hs => by simp at hs ⊢; omega
  calc _ ≤ ∑ s ∈ Finset.Ico t (t+N), (β^s + ∑ i ∈ Finset.Icc 1 t, binomMass q s i * ((n/t)*g i)) := by
        refine Finset.sum_le_sum fun s hs => ?_
        refine (Finset.sum_le_sum fun i hi => hB s i (Finset.mem_Ico.1 hs).1 (Finset.mem_Icc.1 hi).2).trans ?_
        rw [Finset.sum_add_distrib]; linarith [S1 s]
    _ ≤ 1/(1-β) + ∑ i ∈ Finset.Icc 1 t, (1/q) * ((n/t)*g i) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        refine add_le_add ((Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity).trans (geomLe β b0 b1 _)) (Finset.sum_le_sum fun i _ => ?_)
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (g0' i))
        exact (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => binom_nonneg q hq.le hq1 _ _).trans (occ q hq hq1 i _)
    _ ≤ _ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        have : (1/q) * ((n/t) * ∑ i ∈ Finset.Icc 1 t, g i) ≤ (1/q) * ((n/t) * (2*t)) := by gcongr
        have e : (1/q) * ((n/t:ℝ) * (2*t)) = 2*n*(1/q) := by field_simp
        linarith

lemma W_close (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) : ∃ K, 0 ≤ K ∧ ∀ u : ℕ → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) → ∀ t,
    |gapSum p q u t - q * Sm p q (ff (fun k => retention p q * u k)) t 0 0| ≤ K := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := tht_facts p q hq hqp hp
  obtain ⟨K, hK, H⟩ := key_bd p q hq hqp hp
  obtain ⟨K2, hK2, HT⟩ := HH_tail p q hq hqp hp
  have hp0 : 0 ≤ p := by linarith
  have hq1 : q ≤ 1 := by linarith
  set Z := 6*K + 3 * ((2+4*K)/q) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  refine ⟨q*(Z+K) + q*K2 + 2, by positivity, fun u hu t => ?_⟩
  have hb : ∀ k, 0 ≤ retention p q * u k ∧ retention p q * u k ≤ 1 := fun k => ⟨mul_nonneg h3.le (hu k).1, mul_le_one₀ h4 (hu k).1 (hu k).2⟩
  have hgw := gw p q hq hqp hp u hu
  set b := fun k => retention p q * u k with hbd
  choose L hL0 hLm hL using fp_lim b hb
  set F := Sm p q (ff b) t 0 0
  set M := ∑ s ∈ Finset.range t, ∑ i ∈ Finset.Icc 1 t, HH p q b s i with hM
  have HH0 : ∀ s i, s < i → HH p q b s i = 0 := fun s i h => by unfold HH; rw [binom_gt q s i h, zero_mul]
  -- M versus F
  have m1 : M + ∑ s ∈ Finset.range t, HH p q b s 0 = (1-p) * Sm p q (fp b) t 0 1 + p * Sm p q (fp b) t 0 2 := by
    rw [hM, ← Finset.sum_add_distrib]; unfold Sm
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs := Finset.mem_range.1 hs
    have a : ∑ i ∈ Finset.Icc 1 t, HH p q b s i + HH p q b s 0 = ∑ i ∈ Finset.range (s+1), HH p q b s i := by
      have : ∑ i ∈ Finset.range (s+1), HH p q b s i = ∑ i ∈ Finset.range (t+1), HH p q b s i :=
        Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => HH0 s i (by simpa using hi)
      rw [this, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), add_comm]; rfl
    rw [a, GG_eq, GG_eq]
    unfold HH
    rw [← Bn_mul, ← Bn_mul, ← Bn_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Bn_succ]
    have e1 : ∀ k, 1 + k = k + 1 := fun k => by omega
    have e2 : ∀ k, 2 + k = k + 1 + 1 := fun k => by omega
    simp only [zero_add, e1, e2]
  have m2 : 0 ≤ ∑ s ∈ Finset.range t, HH p q b s 0 ∧ ∑ s ∈ Finset.range t, HH p q b s 0 ≤ 1/q := by
    refine ⟨Finset.sum_nonneg fun s _ => HH_nn p q hq hqp hp b hb s 0, (Finset.sum_le_sum fun s _ => ?_).trans (occ q hq hq1 0 t)⟩
    unfold HH
    refine mul_le_of_le_one_right (binom_nonneg q hq.le hq1 _ _) ?_
    rw [← Bn_c p 1 (s+1)]; exact Bn_mono p hp0 hp _ _ (fun k => (fp_bd b hb _ _).2) _
  have m3 : ∀ y ≤ 3, F - Z ≤ Sm p q (fp b) t 0 y ∧ Sm p q (fp b) t 0 y ≤ F + Z + K := by
    intro y hy
    have a := abs_le.1 (SfAll p q K hq hqp hp b hb (H b hb) t 0 y (by omega) hy)
    have c := (H b hb t 0 y (by omega) hy).2
    have l1 : Sm p q (ff b) t 0 y ≤ Sm p q (fp b) t 0 y := Finset.sum_le_sum fun s _ => GG_mono p q hq hqp hp _ _ (fun x y => by
      unfold ff; split_ifs; exacts [le_rfl, (fp_bd b hb x y).1]) s 0 y
    have l2 : Sm p q (fp b) t 0 y ≤ Sm p q (ff b) t 0 y + Sm p q dd t 0 y := by
      unfold Sm; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have := GG_lin p q 1 1 (ff b) dd s 0 y
      rw [one_mul, one_mul] at this; rw [← this]
      refine GG_mono p q hq hqp hp _ _ (fun x y => ?_) s 0 y
      unfold ff dd; split_ifs with h1 h2 h2
      · omega
      · rw [one_mul, mul_zero, add_zero]; exact le_rfl
      · rw [mul_zero, zero_add, one_mul]; exact (fp_bd b hb x y).2
      · omega
    constructor <;> linarith [a.1, a.2]
  have m4 : q*M ≤ q*F + q*(Z+K) ∧ q*F - q*Z - 1 ≤ q*M := by
    have a := m3 1 (by omega); have c := m3 2 (by omega)
    have u1 : M ≤ F + Z + K := by nlinarith [a.2, c.2, m2.1]
    have u2 : F - Z - 1/q ≤ M := by nlinarith [a.1, c.1, m2.2]
    refine ⟨by nlinarith, ?_⟩
    have := mul_le_mul_of_nonneg_left u2 hq.le
    have e : q * (F - Z - 1/q) = q*F - q*Z - 1 := by field_simp
    linarith
  have BL : ∀ i s, 0 ≤ Bn p (fun k => fp b i (k+1)) s - L i := fun i s => by
    have := Bn_mono p hp0 hp _ _ (fun k => hLm i (k+1)) s
    rw [Bn_c] at this; linarith
  have re : ∀ i N, ∑ s ∈ Finset.range (i+N), HH p q b s i = ∑ n ∈ Finset.range N, HH p q b (i+n) i := by
    intro i N
    rw [Finset.sum_range_add, Finset.sum_eq_zero (fun s hs => HH0 s i (Finset.mem_range.1 hs)), zero_add]
  -- lower
  have low : q*M - 1 ≤ gapSum p q u t := by
    have : ∀ i ∈ Finset.Icc 1 t, q * ∑ s ∈ Finset.range t, HH p q b s i - L i ≤ gapWeight p q u i := by
      intro i hi
      have hi := Finset.mem_Icc.1 hi
      have h := sum_le_hasSum (Finset.range (t-i)) (fun n _ => mul_nonneg hq.le (mul_nonneg (binom_nonneg q hq.le hq1 (i+n) i) (BL i (i+n+1)))) (hgw i (L i) (hL i))
      refine le_trans ?_ h
      have r := re i (t-i)
      rw [show i+(t-i) = t by omega] at r
      rw [r, Finset.mul_sum]
      have g := geomq q hq hq1 i (t-i)
      have e : ∑ n ∈ Finset.range (t-i), q * (binomMass q (i+n) i * (Bn p (fun k => fp b i (k+1)) (i+n+1) - L i)) = ∑ n ∈ Finset.range (t-i), q * HH p q b (i+n) i - (q * L i) * ∑ n ∈ Finset.range (t-i), binomMass q (i+n) i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ => ?_
        unfold HH; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left g (mul_nonneg hq.le (hL0 i))
      have e2 : q * L i * (1/q) = L i := by field_simp
      linarith
    have h2 := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm] at h2
    have h3 : ∑ i ∈ Finset.Icc 1 t, L i ≤ 1 := by
      calc _ ≤ ∑ i ∈ Finset.range (t+1), fp b i (t+1) := by
            refine (Finset.sum_le_sum fun i _ => hLm i (t+1)).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by simp at hi ⊢; omega) fun i _ _ => (fp_bd b hb _ _).1)
        _ = 1 - ∏ j ∈ Finset.range (t+1), (1 - b j) := Tel2 b (t+1)
        _ ≤ 1 := by linarith [(prod_unit b hb (Finset.range (t+1))).1]
    unfold gapSum; linarith
  have up : gapSum p q u t ≤ q*M + q*K2 := by
    have hs : HasSum (fun n => ∑ i ∈ Finset.Icc 1 t, q * (binomMass q (i+n) i * (Bn p (fun k => fp b i (k+1)) (i+n+1) - L i))) (gapSum p q u t) :=
      hasSum_sum fun i _ => hgw i (L i) (hL i)
    refine le_of_tendsto' hs.tendsto_sum_nat fun N => ?_
    rw [Finset.sum_comm]
    calc _ ≤ ∑ i ∈ Finset.Icc 1 t, q * ∑ s ∈ Finset.range (t+N), HH p q b s i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi := Finset.mem_Icc.1 hi
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hq.le
          calc _ ≤ ∑ n ∈ Finset.range N, HH p q b (i+n) i := Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (by linarith [hL0 i]) (binom_nonneg q hq.le hq1 _ _)
            _ = _ := (re i N).symm
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun s _ _ => HH_nn p q hq hqp hp b hb s i
      _ = q * ∑ s ∈ Finset.range (t+N), ∑ i ∈ Finset.Icc 1 t, HH p q b s i := by rw [← Finset.mul_sum, Finset.sum_comm]
      _ = q * (M + ∑ s ∈ Finset.Ico t (t+N), ∑ i ∈ Finset.Icc 1 t, HH p q b s i) := by rw [hM, Finset.sum_range_add_sum_Ico _ (by omega)]
      _ ≤ _ := by have := mul_le_mul_of_nonneg_left (HT b hb t N) hq.le; linarith
  have : 0 ≤ q*K2 := by positivity
  have : 0 ≤ q*K := by positivity
  rw [abs_le]; constructor <;> linarith [m4.1, m4.2]


noncomputable def upd (p q : ℝ) (z : unitInterval) (a b : Bool) : Bool := if (z:ℝ) < q then b else if (z:ℝ) < p then (a || b) else a

noncomputable def sing (p q : ℝ) (j : ℕ) (w : Draw) : ℕ → ℕ → Bool
  | 0, i => decide (i = j)
  | t+1, i => upd p q (w (t+1,i)) (sing p q j w t i) (sing p q j w t (i+1))

lemma white_upd (p q : ℝ) (u : ℕ → ℝ) (w : Draw) (t i : ℕ) :
    white p q u w (t+1) i = upd p q (w (t+1,i)) (white p q u w t i) (white p q u w t (i+1)) := rfl

lemma upd_mono (p q : ℝ) (z : unitInterval) (a b a' b' : Bool) (h1 : a = true → a' = true) (h2 : b = true → b' = true) :
    upd p q z a b = true → upd p q z a' b' = true := by
  unfold upd; split_ifs <;> cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all

lemma white_sing (p q : ℝ) (u : ℕ → ℝ) (w : Draw) (t : ℕ) : ∀ x, white p q u w t x = true →
    ∃ j ≤ x+t, sing p q j w t x = true ∧ ∀ y, sing p q j w t y = true → white p q u w t y = true := by
  induction t with
  | zero =>
    intro x h
    refine ⟨x, le_rfl, by simp [sing], fun y hy => ?_⟩
    have : y = x := by simpa [sing] using hy
    rw [this]; exact h
  | succ t ih =>
    intro x h
    rw [white_upd] at h
    have fin : ∀ j, (∀ y, sing p q j w t y = true → white p q u w t y = true) → ∀ y, sing p q j w (t+1) y = true → white p q u w (t+1) y = true := by
      intro j hj y hy
      rw [white_upd]; exact upd_mono p q _ _ _ _ _ (hj y) (hj (y+1)) hy
    have A : white p q u w t x = true → (∀ b, upd p q (w (t+1,x)) true b = true) → ∃ j ≤ x+(t+1), sing p q j w (t+1) x = true ∧ ∀ y, sing p q j w (t+1) y = true → white p q u w (t+1) y = true := by
      intro hx hb
      obtain ⟨j, hj, h1, h2⟩ := ih x hx
      exact ⟨j, by omega, by simp only [sing]; rw [h1]; exact hb _, fin j h2⟩
    have B : white p q u w t (x+1) = true → (∀ b, upd p q (w (t+1,x)) b true = true) → ∃ j ≤ x+(t+1), sing p q j w (t+1) x = true ∧ ∀ y, sing p q j w (t+1) y = true → white p q u w (t+1) y = true := by
      intro hx hb
      obtain ⟨j, hj, h1, h2⟩ := ih (x+1) hx
      exact ⟨j, by omega, by simp only [sing]; rw [h1]; exact hb _, fin j h2⟩
    unfold upd at h A B
    by_cases c1 : (w (t+1,x) : ℝ) < q
    · simp only [c1, if_true] at h A B
      exact B h (by simp)
    · by_cases c2 : (w (t+1,x) : ℝ) < p
      · simp only [c1, c2, if_true, if_false] at h A B
        rcases (by simpa using h : white p q u w t x = true ∨ white p q u w t (x+1) = true) with h | h
        · exact A h (by simp)
        · exact B h (by simp)
      · simp only [c1, c2, if_false] at h A B
        exact A h (by simp)

noncomputable def ZZ (p q : ℝ) (j : ℕ) (w : Draw) : ℕ → ℕ × ℕ
  | 0 => (j, j+1)
  | t+1 => let z := ZZ p q j w t
    if 1 ≤ z.1 ∧ z.1 < z.2 then (if (w (t+1,z.1-1) : ℝ) < p then z.1-1 else z.1, if (w (t+1,z.2-1) : ℝ) < q then z.2-1 else z.2) else (0,0)

lemma shape (p q : ℝ) (hqp : q < p) (j : ℕ) (w : Draw) (t : ℕ) :
    ((1 ≤ (ZZ p q j w t).1 ∧ (ZZ p q j w t).1 < (ZZ p q j w t).2) ∧ ∀ y, sing p q j w t y = true ↔ (ZZ p q j w t).1 ≤ y ∧ y < (ZZ p q j w t).2) ∨
    ∃ R, ∀ y, sing p q j w t y = true ↔ y < R := by
  induction t with
  | zero =>
    rcases Nat.eq_zero_or_pos j with h | h
    · right; exact ⟨1, fun y => by simp [sing, h]⟩
    · left; exact ⟨⟨h, by simp [ZZ]⟩, fun y => by simp [sing, ZZ]; omega⟩
  | succ t ih =>
    rcases ih with ⟨h1, h2⟩ | ⟨R, h2⟩
    · set L := (ZZ p q j w t).1 with hL
      set R := (ZZ p q j w t).2 with hR
      have e : ZZ p q j w (t+1) = (if (w (t+1,L-1) : ℝ) < p then L-1 else L, if (w (t+1,R-1) : ℝ) < q then R-1 else R) := by
        simp only [ZZ]; rw [if_pos h1]
      have e' : ∀ y, sing p q j w (t+1) y = true ↔ (if (w (t+1,L-1) : ℝ) < p then L-1 else L) ≤ y ∧ y < (if (w (t+1,R-1) : ℝ) < q then R-1 else R) := by
        intro y
        simp only [sing]
        have a := h2 y; have b := h2 (y+1)
        by_cases y1 : y = L-1
        · have a' : sing p q j w t y = false := by rw [Bool.eq_false_iff]; intro h; have := a.1 h; omega
          have b' : sing p q j w t (y+1) = true := b.2 (by omega)
          rw [a', b', ← y1]; unfold upd
          by_cases c1 : (w (t+1,y) : ℝ) < p
          · have : (if (w (t+1,y) : ℝ) < q then true else if (w (t+1,y) : ℝ) < p then (false || true) else false) = true := by simp [c1]
            rw [this, if_pos c1]; split_ifs <;> simp <;> omega
          · have : ¬ (w (t+1,y) : ℝ) < q := fun h => c1 (h.trans hqp)
            simp only [this, c1, if_false]; split_ifs <;> simp <;> omega
        · by_cases y2 : y = R-1
          · have a' : sing p q j w t y = true := a.2 (by omega)
            have b' : sing p q j w t (y+1) = false := by rw [Bool.eq_false_iff]; intro h; have := b.1 h; omega
            rw [a', b', ← y2]; unfold upd
            by_cases c1 : (w (t+1,y) : ℝ) < q
            · simp only [c1, if_true]; split_ifs <;> simp <;> omega
            · simp only [c1, if_false]; split_ifs <;> simp <;> omega
          · by_cases y3 : L ≤ y ∧ y < R
            · have a' : sing p q j w t y = true := a.2 y3
              have b' : sing p q j w t (y+1) = true := b.2 (by omega)
              rw [a', b']; unfold upd; split_ifs <;> simp <;> omega
            · have a' : sing p q j w t y = false := by rw [Bool.eq_false_iff]; intro h; exact y3 (a.1 h)
              have b' : sing p q j w t (y+1) = false := by rw [Bool.eq_false_iff]; intro h; have := b.1 h; omega
              rw [a', b']; unfold upd; split_ifs <;> simp <;> omega
      set L' := (if (w (t+1,L-1) : ℝ) < p then L-1 else L) with hL'
      set R' := (if (w (t+1,R-1) : ℝ) < q then R-1 else R) with hR'
      by_cases c : 1 ≤ L' ∧ L' < R'
      · left; rw [e]; exact ⟨c, e'⟩
      · right
        by_cases c' : L' < R'
        · exact ⟨R', fun y => by rw [e' y]; omega⟩
        · exact ⟨0, fun y => by rw [e' y]; omega⟩
    · right
      refine ⟨if (w (t+1,R-1) : ℝ) < q then R-1 else R, fun y => ?_⟩
      simp only [sing]
      have a := h2 y; have b := h2 (y+1)
      by_cases y2 : y + 1 = R
      · have a' : sing p q j w t y = true := a.2 (by omega)
        have b' : sing p q j w t (y+1) = false := by rw [Bool.eq_false_iff]; intro h; have := b.1 h; omega
        rw [a', b', show R-1 = y by omega]; unfold upd
        by_cases c1 : (w (t+1,y) : ℝ) < q
        · simp [c1]
        · simp only [c1, if_false]; split_ifs <;> simp <;> omega
      · by_cases y3 : y < R
        · have a' : sing p q j w t y = true := a.2 y3
          have b' : sing p q j w t (y+1) = true := b.2 (by omega)
          rw [a', b']; unfold upd; split_ifs <;> simp <;> omega
        · have a' : sing p q j w t y = false := by rw [Bool.eq_false_iff]; intro h; exact y3 (a.1 h)
          have b' : sing p q j w t (y+1) = false := by rw [Bool.eq_false_iff]; intro h; have := b.1 h; omega
          rw [a', b']; unfold upd; split_ifs <;> simp <;> omega

noncomputable def VV (l : ℝ) (z : ℕ × ℕ) : ℝ := if 1 ≤ z.1 ∧ z.1 < z.2 then l^(z.2-z.1) else 0

lemma ZZ_meas (p q : ℝ) (j t : ℕ) : Measurable (fun w => ZZ p q j w t) := by
  induction t with
  | zero => simp only [ZZ]; exact measurable_const
  | succ t ih =>
    have ev : ∀ g : ℕ × ℕ → ℕ, Measurable fun w : Draw => ((w (t+1, g (ZZ p q j w t)) : unitInterval) : ℝ) := by
      intro g
      have h1 : Measurable (fun z : Draw × ℕ => ((z.1 (t+1, z.2) : unitInterval) : ℝ)) :=
        measurable_from_prod_countable_left (fun n => measurable_subtype_coe.comp (measurable_pi_apply (t+1,n)))
      exact h1.comp (measurable_id.prodMk ((Measurable.of_discrete (f := g)).comp ih))
    simp only [ZZ]
    refine Measurable.ite ?_ (Measurable.prodMk ?_ ?_) measurable_const
    · exact ih (MeasurableSet.of_discrete (s := {z : ℕ × ℕ | 1 ≤ z.1 ∧ z.1 < z.2}))
    · exact Measurable.ite (measurableSet_lt (ev fun z => z.1-1) measurable_const) ((Measurable.of_discrete (f := fun z : ℕ × ℕ => z.1-1)).comp ih) ((Measurable.of_discrete (f := fun z : ℕ × ℕ => z.1)).comp ih)
    · exact Measurable.ite (measurableSet_lt (ev fun z => z.2-1) measurable_const) ((Measurable.of_discrete (f := fun z : ℕ × ℕ => z.2-1)).comp ih) ((Measurable.of_discrete (f := fun z : ℕ × ℕ => z.2)).comp ih)

lemma VV_bd (l : ℝ) (h0 : 0 < l) (h1 : l < 1) (z : ℕ × ℕ) : 0 ≤ VV l z ∧ VV l z ≤ 1 := by
  unfold VV; split_ifs
  · exact ⟨by positivity, pow_le_one₀ h0.le h1.le⟩
  · simp

lemma VV_int (p q l : ℝ) (h0 : 0 < l) (h1 : l < 1) (j t : ℕ) : Integrable (fun w => VV l (ZZ p q j w t)) drawLaw :=
  bint _ ((Measurable.of_discrete (f := VV l)).comp (ZZ_meas p q j t)) 1 fun w => by
    rw [abs_of_nonneg (VV_bd l h0 h1 _).1]; exact (VV_bd l h0 h1 _).2

lemma ZZ_piece (p q : ℝ) (j t : ℕ) (w w' : Draw) : ∀ s ≤ t, ZZ p q j (piece {c | c.1 = t+1} w w') s = ZZ p q j w s := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    have : ∀ i, piece {c | c.1 = t+1} w w' (s+1,i) = w (s+1,i) := fun i => by
      have : (s+1,i) ∉ ({c | c.1 = t+1} : Set (ℕ×ℕ)) := by
        intro h; have : s+1 = t+1 := h; omega
      simp only [piece, if_neg this]
    simp only [ZZ, ih (by omega), this]

lemma two_coord (c d : ℕ×ℕ) (hcd : c ≠ d) (r1 r2 A B C D : ℝ) (h0 : 0 ≤ r1) (h1 : r1 ≤ 1) (h0' : 0 ≤ r2) (h1' : r2 ≤ 1) :
    ∫ w : Draw, (if (w c : ℝ) < r1 then A else B) * (if (w d : ℝ) < r2 then C else D) ∂drawLaw = (r1*A+(1-r1)*B) * (r2*C+(1-r2)*D) := by
  have m : ∀ (c : ℕ×ℕ) (r A B : ℝ), Measurable fun w : Draw => (if (w c : ℝ) < r then A else B) := fun c r A B =>
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const
  have bd : ∀ (P : Prop) [Decidable P] (A B : ℝ), |if P then A else B| ≤ |A| + |B| := by
    intro P _ A B; split_ifs <;> linarith [abs_nonneg A, abs_nonneg B]
  have hi : Integrable (fun w : Draw => (if (w c : ℝ) < r1 then A else B) * (if (w d : ℝ) < r2 then C else D)) drawLaw :=
    bint _ ((m c r1 A B).mul (m d r2 C D)) ((|A|+|B|)*(|C|+|D|)) fun w => by
      rw [abs_mul]; exact mul_le_mul (bd _ _ _) (bd _ _ _) (abs_nonneg _) (by positivity)
  rw [piece_int {d} _ hi]
  have : c ∉ ({d} : Set (ℕ×ℕ)) := by simpa using hcd
  simp only [piece, if_neg this, if_pos (Set.mem_singleton _)]
  simp only [integral_const_mul, int_ind d r2 C D h0' h1', integral_mul_const, int_ind c r1 A B h0 h1]

lemma EVV (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (l κ : ℝ) (l0 : 0 < l) (l1 : l < 1) (k0 : 0 < κ)
    (hk : (1-q+q*l⁻¹)*(1-p+p*l) = κ) (j t : ℕ) : ∫ w, VV l (ZZ p q j w t) ∂drawLaw ≤ κ^t := by
  induction t with
  | zero =>
    have := integral_mono (VV_int p q l l0 l1 j 0) (integrable_const (1:ℝ)) fun w => (VV_bd l l0 l1 (ZZ p q j w 0)).2
    simpa using this
  | succ t ih =>
    rw [piece_int {c | c.1 = t+1} _ (VV_int p q l l0 l1 j (t+1))]
    have key : ∀ w, ∫ w', VV l (ZZ p q j (piece {c | c.1 = t+1} w w') (t+1)) ∂drawLaw ≤ κ * VV l (ZZ p q j w t) := by
      intro w
      have ev : ∀ w' i, piece {c | c.1 = t+1} w w' (t+1,i) = w' (t+1,i) := fun w' i => by
        have : (t+1,i) ∈ ({c | c.1 = t+1} : Set (ℕ×ℕ)) := rfl
        simp only [piece, if_pos this]
      simp only [ZZ, ZZ_piece p q j t w _ t le_rfl, ev]
      set z := ZZ p q j w t
      by_cases h : 1 ≤ z.1 ∧ z.1 < z.2
      swap
      · simp only [if_neg h]; simp [VV, h]
      simp only [if_pos h]
      have tc := two_coord (t+1,z.1-1) (t+1,z.2-1) (by simp; omega) p q l 1 l⁻¹ 1 (by linarith) hp hq.le (by linarith)
      have e : κ * VV l z = ∫ w' : Draw, l^(z.2-z.1) * ((if (w' (t+1,z.1-1) : ℝ) < p then l else 1) * (if (w' (t+1,z.2-1) : ℝ) < q then l⁻¹ else 1)) ∂drawLaw := by
        rw [integral_const_mul, tc, ← hk]; unfold VV; rw [if_pos h]; ring
      rw [e]
      have li : 0 < l⁻¹ := by positivity
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w' => (VV_bd l l0 l1 _).1) ?_ (Filter.Eventually.of_forall fun w' => ?_)
      · refine Integrable.const_mul (bint _ (Measurable.mul (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const) (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const)) (1*(l⁻¹+1)) fun w' => ?_) _
        simp only [Pi.mul_apply]; rw [abs_mul]
        refine mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num)
        · split_ifs
          · rw [abs_of_pos l0]; exact l1.le
          · simp
        · split_ifs
          · rw [abs_of_pos li]; linarith
          · simp; exact l0.le
      · obtain ⟨d, hd⟩ : ∃ d, z.2 = z.1 + d + 1 := ⟨z.2-z.1-1, by omega⟩
        have e1 : z.2 - z.1 = d+1 := by omega
        simp only [VV, e1]
        split_ifs with c1 c2 c3 c4 c5 c6 c7 <;> (try positivity)
        · rw [show z.2 - 1 - (z.1 - 1) = d+1 by omega]; apply le_of_eq; field_simp
        · rw [show z.2 - (z.1 - 1) = d+2 by omega]; apply le_of_eq; ring
        · rw [show z.2 - 1 - z.1 = d by omega]; apply le_of_eq; field_simp; ring
        · rw [show z.2 - z.1 = d+1 by omega]; simp
    calc _ ≤ ∫ w, κ * VV l (ZZ p q j w t) ∂drawLaw := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => integral_nonneg fun w' => (VV_bd l l0 l1 _).1) ((VV_int p q l l0 l1 j t).const_mul _) (Filter.Eventually.of_forall key)
      _ = κ * ∫ w, VV l (ZZ p q j w t) ∂drawLaw := integral_const_mul _ _
      _ ≤ κ^(t+1) := by rw [pow_succ']; exact mul_le_mul_of_nonneg_left ih k0.le


lemma upd_tt (p q : ℝ) (z : unitInterval) : upd p q z true true = true := by unfold upd; split_ifs <;> simp
lemma upd_ff (p q : ℝ) (z : unitInterval) : upd p q z false false = false := by unfold upd; split_ifs <;> simp

lemma trace (p q : ℝ) (u : ℕ → ℝ) (w : Draw) (s d : ℕ) : ∀ y, white p q u w (s+d) y = true → white p q u w (s+d) (y+1) = false →
    ∃ z, y ≤ z ∧ z ≤ y+d ∧ white p q u w s z = true ∧ white p q u w s (z+1) = false := by
  induction d with
  | zero => intro y h1 h2; exact ⟨y, le_rfl, le_rfl, h1, h2⟩
  | succ d ih =>
    intro y h1 h2
    rw [show s+(d+1) = (s+d)+1 by omega, white_upd] at h1 h2
    cases b : white p q u w (s+d) (y+1)
    · have a : white p q u w (s+d) y = true := by
        by_contra a; rw [Bool.not_eq_true] at a; rw [a, b, upd_ff] at h1; exact absurd h1 (by simp)
      obtain ⟨z, e1, e2, e3, e4⟩ := ih y a b
      exact ⟨z, by omega, by omega, e3, e4⟩
    · have c : white p q u w (s+d) (y+1+1) = false := by
        by_contra c; rw [Bool.not_eq_false] at c; rw [b, c, upd_tt] at h2; exact absurd h2 (by simp)
      obtain ⟨z, e1, e2, e3, e4⟩ := ih (y+1) b c
      exact ⟨z, by omega, by omega, e3, e4⟩

lemma int_sub4 (f1 f2 f3 f4 : Draw → ℝ) (h1 : Integrable f1 drawLaw) (h2 : Integrable f2 drawLaw) (h3 : Integrable f3 drawLaw) (h4 : Integrable f4 drawLaw) :
    ∫ w, ((f1 w - f2 w) + (f3 w - f4 w)) ∂drawLaw = (∫ w, f1 w ∂drawLaw - ∫ w, f2 w ∂drawLaw) + (∫ w, f3 w ∂drawLaw - ∫ w, f4 w ∂drawLaw) := by
  have a : Integrable (fun w => f1 w - f2 w) drawLaw := h1.sub h2
  have b : Integrable (fun w => f3 w - f4 w) drawLaw := h3.sub h4
  rw [integral_add a b, integral_sub h1 h2, integral_sub h3 h4]

lemma XX_cases (p q : ℝ) (u : ℕ → ℝ) (s : ℕ) (w : Draw) :
    XX p q u s w = 0 ∨ (XX p q u s w = 1 ∧ white p q u w s 0 = true ∧ white p q u w (s+1) 0 = false ∧ white p q u w s 1 = false) := by
  unfold XX
  cases a : white p q u w s 0 <;> cases b : white p q u w (s+1) 0 <;> simp [ind]
  cases c : white p q u w s 1
  · rfl
  · rw [white_upd, a, c, upd_tt] at b; exact absurd b (by simp)

lemma near_pt (p q : ℝ) (hqp : q < p) (u : ℕ → ℝ) (l : ℝ) (l0 : 0 < l) (l1 : l < 1) (s r m : ℕ) (h1 : s < r) (h2 : r ≤ s+m) (w : Draw) :
    XX p q u s w * XX p q u r w ≤ l⁻¹^m * ∑ j ∈ Finset.range (m+s+1), VV l (ZZ p q j w s) := by
  have nn : 0 ≤ l⁻¹^m * ∑ j ∈ Finset.range (m+s+1), VV l (ZZ p q j w s) := mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (VV_bd l l0 l1 _).1)
  rcases XX_cases p q u s w with a | ⟨a, a1, a2, a3⟩
  · rw [a, zero_mul]; exact nn
  rcases XX_cases p q u r w with b | ⟨b, b1, b2, b3⟩
  · rw [b, mul_zero]; exact nn
  rw [a, b, one_mul]
  obtain ⟨d, rfl⟩ : ∃ d, r = (s+1)+d := ⟨r-(s+1), by omega⟩
  obtain ⟨z1, c1, c2, c3, c4⟩ := trace p q u w (s+1) d 0 b1 b3
  have z10 : z1 ≠ 0 := fun h => by rw [h, a2] at c3; exact absurd c3 (by simp)
  obtain ⟨z, d1, d2, d3, d4⟩ := trace p q u w s 1 z1 c3 c4
  have z11 : z ≠ 1 := fun h => by rw [h, a3] at d3; exact absurd d3 (by simp)
  obtain ⟨j, hj, e1, e2⟩ := white_sing p q u w s z d3
  have n1 : sing p q j w s 1 ≠ true := fun h => by have := e2 _ h; rw [a3] at this; exact absurd this (by simp)
  have n2 : sing p q j w s (z+1) ≠ true := fun h => by have := e2 _ h; rw [d4] at this; exact absurd this (by simp)
  rcases shape p q hqp j w s with ⟨f1, f2⟩ | ⟨R, f2⟩
  · have g1 := (f2 z).1 e1
    have g2 : ¬ _ := fun h => n1 ((f2 1).2 h)
    have g3 : ¬ _ := fun h => n2 ((f2 (z+1)).2 h)
    have h3 : VV l (ZZ p q j w s) ≤ ∑ j ∈ Finset.range (m+s+1), VV l (ZZ p q j w s) :=
      Finset.single_le_sum (f := fun j => VV l (ZZ p q j w s)) (fun j _ => (VV_bd l l0 l1 _).1) (Finset.mem_range.2 (by omega))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity))
    unfold VV; rw [if_pos f1]
    calc (1:ℝ) = l⁻¹^m * l^m := by rw [← mul_pow, inv_mul_cancel₀ l0.ne', one_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one l0.le l1.le (by omega)) (by positivity)
  · exact absurd ((f2 1).2 (by have := (f2 z).1 e1; omega)) n1

/-- generic: if `A^n <= c^2`-type absorption -/
lemma absorb (c κ : ℝ) (c0 : 0 < c) (k0 : 0 < κ) (k1 : κ < 1) (n m s : ℕ) (hn : κ^n ≤ (c⁻¹)^2) (h : n*m ≤ s) : c^m * κ^s ≤ (√κ)^s := by
  have e : (√κ)^s * (√κ)^s = κ^s := by rw [← mul_pow, Real.mul_self_sqrt k0.le]
  have h1 : (c^m * (√κ)^s)^2 ≤ 1 := by
    calc _ = (c^2)^m * κ^s := by rw [← e]; ring
      _ ≤ (c^2)^m * ((c⁻¹)^2)^m := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc κ^s ≤ κ^(n*m) := pow_le_pow_of_le_one k0.le k1.le h
            _ = (κ^n)^m := by rw [pow_mul]
            _ ≤ _ := pow_le_pow_left₀ (by positivity) hn m
      _ = 1 := by rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ c0.ne']; simp
  have h2 : c^m * (√κ)^s ≤ 1 := by
    have : 0 ≤ c^m * (√κ)^s := by positivity
    nlinarith
  calc _ = (c^m * (√κ)^s) * (√κ)^s := by rw [← e]; ring
    _ ≤ 1 * (√κ)^s := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := one_mul _

lemma XXm_int (p q : ℝ) (u u' : ℕ → ℝ) (s r : ℕ) : Integrable (fun w => XX p q u s w * XX p q u' r w) drawLaw :=
  bint _ ((XX_meas p q u s).mul (XX_meas p q u' r)) 1 fun w => by
    have a := XX_bd p q u s w; have b := XX_bd p q u' r w
    rw [abs_of_nonneg (mul_nonneg a.1 b.1)]; exact mul_le_one₀ a.2 b.1 b.2

lemma near (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) : ∃ (n : ℕ) (σ : ℝ), 1 ≤ n ∧ 0 < σ ∧ σ < 1 ∧ ∀ (u : ℕ → ℝ) (s r : ℕ), s < r → n*(r-s) ≤ s →
    ∫ w, XX p q u s w * XX p q u r w ∂drawLaw ≤ (2*s+1) * σ^s := by
  obtain ⟨l, κ, l0, l1, k0, k1, hk⟩ := lam_ex p q hq hqp hp
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one (show 0 < l^2 by positivity) k1
  refine ⟨n0+1, √κ, by omega, by positivity, by rw [Real.sqrt_lt' one_pos]; simpa using k1, fun u s r h1 h2 => ?_⟩
  set m := r - s with hm
  have hms : m ≤ s := by nlinarith
  have hi : ∀ j ∈ Finset.range (m+s+1), Integrable (fun w => VV l (ZZ p q j w s)) drawLaw := fun j _ => VV_int p q l l0 l1 j s
  have hκ : κ^(n0+1) ≤ (l⁻¹⁻¹)^2 := by rw [inv_inv]; exact (pow_le_pow_of_le_one k0.le k1.le (by omega)).trans hn0.le
  calc _ ≤ ∫ w, l⁻¹^m * ∑ j ∈ Finset.range (m+s+1), VV l (ZZ p q j w s) ∂drawLaw :=
        integral_mono (XXm_int p q u u s r) ((integrable_finsetSum _ hi).const_mul _) fun w => near_pt p q hqp u l l0 l1 s r m h1 (by omega) w
    _ = l⁻¹^m * ∑ j ∈ Finset.range (m+s+1), ∫ w, VV l (ZZ p q j w s) ∂drawLaw := by rw [integral_const_mul, integral_finsetSum _ hi]
    _ ≤ l⁻¹^m * ∑ j ∈ Finset.range (m+s+1), κ^s := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => EVV p q hq hqp hp l κ l0 l1 k0 hk j s) (by positivity)
    _ = (m+s+1:ℕ) * (l⁻¹^m * κ^s) := by simp; ring
    _ ≤ (2*s+1) * (√κ)^s := by
        refine mul_le_mul ?_ (absorb l⁻¹ κ (by positivity) k0 k1 (n0+1) m s hκ h2) (by positivity) (by positivity)
        exact_mod_cast (by omega : m+s+1 ≤ 2*s+1)

noncomputable def cut (m : ℕ) (u : ℕ → ℝ) : ℕ → ℝ := fun k => if k < m then 0 else u k

lemma white_mono (p q : ℝ) (u u' : ℕ → ℝ) (h : ∀ k, u' k ≤ u k) (w : Draw) (t : ℕ) : ∀ x, white p q u' w t x = true → white p q u w t x = true := by
  induction t with
  | zero =>
    intro x hx
    simp only [white] at hx ⊢
    split_ifs at hx with h1
    rw [if_pos (lt_of_lt_of_le h1 (h x))]
  | succ t ih => intro x; rw [white_upd, white_upd]; exact upd_mono p q _ _ _ _ _ (ih x) (ih (x+1))

lemma ind_mono {a b : Bool} (h : a = true → b = true) : ind a ≤ ind b := by
  cases a <;> cases b <;> simp_all [ind]

/-- effect of removing whites below m -/
lemma cut_err (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (m r : ℕ) :
    retention p q * (Pw p q u r 0 - Pw p q (cut m u) r 0) ≤ 2 * (2^m * (1-q/2)^r) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := tht_facts p q hq hqp hp
  have hu' : ∀ i, 0 ≤ cut m u i ∧ cut m u i ≤ 1 := fun i => by unfold cut; split_ifs; exacts [by simp, hu i]
  have a := Pw_formula p q hq hqp hp u hu r 0
  have a' := Pw_formula p q hq hqp hp (cut m u) hu' r 0
  set b := fun k => retention p q * u k
  set b' := fun k => retention p q * cut m u k
  have hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1 := fun k => ⟨mul_nonneg h3.le (hu k).1, mul_le_one₀ h4 (hu k).1 (hu k).2⟩
  have hb' : ∀ k, 0 ≤ b' k ∧ b' k ≤ 1 := fun k => ⟨mul_nonneg h3.le (hu' k).1, mul_le_one₀ h4 (hu' k).1 (hu' k).2⟩
  have pt : ∀ x y, |g0 b x y - g0 b' x y| ≤ 2^m * (1/2:ℝ)^x := by
    intro x y
    by_cases hx : x < m
    · have c1 := g0_bd b hb x y; have c2 := g0_bd b' hb' x y
      have : (1:ℝ) ≤ 2^m * (1/2:ℝ)^x := by
        calc (1:ℝ) = 2^m * (1/2:ℝ)^m := by rw [← mul_pow]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hx.le) (by positivity)
      rw [abs_le]; constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]
    · have : g0 b x y = g0 b' x y := by
        unfold g0; split_ifs
        · congr 1; refine Finset.prod_congr rfl fun k hk => ?_
          have := (Finset.mem_Ico.1 hk).1
          simp only [b, b', cut]; rw [if_neg (by omega)]
        · rfl
      rw [this, sub_self, abs_zero]; positivity
  have GP : ∀ s x y, GG p q (fun x _ => 2^m * (1/2:ℝ)^x) s x y = (1-q/2)^s * (2^m * (1/2:ℝ)^x) := by
    intro s; induction s with
    | zero => intro x y; simp [GG]
    | succ s ih => intro x y; simp only [GG, TT, ih]; ring
  have D : ∀ x y, |GG p q (g0 b) r x y - GG p q (g0 b') r x y| ≤ 2^m * (1-q/2)^r := by
    intro x y
    have e1 := GG_lin p q 1 (-1) (g0 b) (g0 b') r x y
    have e2 := GG_lin p q (-1) 0 (fun x _ => 2^m * (1/2:ℝ)^x) (g0 b') r x y
    have m1 := GG_mono p q hq hqp hp _ _ (fun x y => show 1 * g0 b x y + (-1) * g0 b' x y ≤ (fun x _ => 2^m * (1/2:ℝ)^x) x y by
      have := (abs_le.1 (pt x y)).2; simp only; linarith) r x y
    have m2 := GG_mono p q hq hqp hp _ _ (fun x y => show (-1) * (fun x (_:ℕ) => 2^m * (1/2:ℝ)^x) x y + 0 * g0 b' x y ≤ 1 * g0 b x y + (-1) * g0 b' x y by
      have := (abs_le.1 (pt x y)).1; simp only; linarith) r x y
    rw [GP] at m1 e2
    have hx : (1/2:ℝ)^x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hn : 0 ≤ (1-q/2)^r := pow_nonneg (by linarith) _
    have hz : (1-q/2)^r * (2^m * (1/2:ℝ)^x) ≤ 2^m * (1-q/2)^r := by
      calc _ = (2^m * (1-q/2)^r) * (1/2:ℝ)^x := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hx
    rw [abs_le]; constructor <;> linarith
  have d1 := (abs_le.1 (D 0 (0+1))).2
  have d2 := (abs_le.1 (D (0+1) 0)).1
  have hz : 0 ≤ 2^m * (1-q/2)^r := mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  nlinarith

lemma far (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) : ∃ (n : ℕ) (σ C : ℝ), 1 ≤ n ∧ 0 < σ ∧ σ < 1 ∧ 0 ≤ C ∧ ∀ (u : ℕ → ℝ), (∀ i, 0 ≤ u i ∧ u i ≤ 1) → ∀ (s r : ℕ), n*(s+2) ≤ r →
    ∫ w, XX p q u s w * XX p q u r w ∂drawLaw ≤ (∫ w, XX p q u s w ∂drawLaw) * (∫ w, XX p q u r w ∂drawLaw) + C * σ^r := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := tht_facts p q hq hqp hp
  have k0 : 0 < 1 - q/2 := by linarith
  have k1 : 1 - q/2 < 1 := by linarith
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < (2⁻¹)^2 by positivity) k1
  set κ := 1 - q/2
  refine ⟨n0+1, √κ, 8/retention p q, by omega, by positivity, by rw [Real.sqrt_lt' one_pos]; simpa using k1, by positivity, fun u hu s r h => ?_⟩
  set m := s+2 with hm
  have hκ : κ^(n0+1) ≤ ((2:ℝ)⁻¹)^2 := (pow_le_pow_of_le_one k0.le k1.le (by omega)).trans hn0.le
  have ab := absorb 2 κ (by norm_num) k0 k1 (n0+1) m r hκ h
  have err : ∀ r' ≥ r, Pw p q u r' 0 - Pw p q (cut m u) r' 0 ≤ 2/retention p q * (√κ)^r := by
    intro r' hr'
    have a := cut_err p q hq hqp hp u hu m r'
    have : (2:ℝ)^m * κ^r' ≤ 2^m * κ^r := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one k0.le k1.le hr') (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ h3]; change retention p q * _ ≤ 2 * (2^m * κ^r') at a
    linarith
  have hcut : ∀ k, cut m u k ≤ u k := fun k => by unfold cut; split_ifs; exacts [(hu k).1, le_rfl]
  let δ : Draw → ℝ := fun w => (ind (white p q u w r 0) - ind (white p q (cut m u) w r 0)) + (ind (white p q u w (r+1) 0) - ind (white p q (cut m u) w (r+1) 0))
  have δi : Integrable δ drawLaw := ((ind_int _ _ _ _ _).sub (ind_int _ _ _ _ _)).add ((ind_int _ _ _ _ _).sub (ind_int _ _ _ _ _))
  have δE : ∫ w, δ w ∂drawLaw ≤ 4/retention p q * (√κ)^r := by
    have : ∫ w, δ w ∂drawLaw = (Pw p q u r 0 - Pw p q (cut m u) r 0) + (Pw p q u (r+1) 0 - Pw p q (cut m u) (r+1) 0) := by
      exact int_sub4 _ _ _ _ (ind_int _ _ _ _ _) (ind_int _ _ _ _ _) (ind_int _ _ _ _ _) (ind_int _ _ _ _ _)
    have a := err r le_rfl; have b := err (r+1) (by omega)
    rw [this]; have : 4/retention p q * (√κ)^r = 2/retention p q * (√κ)^r + 2/retention p q * (√κ)^r := by ring
    linarith
  have dX : ∀ w, |XX p q u r w - XX p q (cut m u) r w| ≤ δ w := by
    intro w
    have a := ind_mono (white_mono p q u (cut m u) hcut w r 0)
    have b := ind_mono (white_mono p q u (cut m u) hcut w (r+1) 0)
    have a0 := ind_bd (white p q (cut m u) w r 0); have a1 := ind_bd (white p q u w r 0)
    have b0 := ind_bd (white p q (cut m u) w (r+1) 0); have b1 := ind_bd (white p q u w (r+1) 0)
    simp only [δ, XX]
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b1.2), mul_nonneg a0.1 (sub_nonneg.2 b), mul_nonneg (sub_nonneg.2 a) b1.1, mul_nonneg (sub_nonneg.2 a0.2) (sub_nonneg.2 b), mul_nonneg (sub_nonneg.2 a) b0.1, mul_nonneg (sub_nonneg.2 a1.2) (sub_nonneg.2 b)]
  have ind' : ∫ w, XX p q u s w * XX p q (cut m u) r w ∂drawLaw = (∫ w, XX p q u s w ∂drawLaw) * ∫ w, XX p q (cut m u) r w ∂drawLaw := by
    rw [piece_int {c | m ≤ c.1 + c.2} _ (XXm_int p q u (cut m u) s r)]
    have e1 : ∀ w w', XX p q u s (piece {c | m ≤ c.1 + c.2} w w') = XX p q u s w := by
      intro w w'
      have : ∀ t ≤ s+1, white p q u (piece {c | m ≤ c.1 + c.2} w w') t 0 = white p q u w t 0 := fun t ht =>
        (white_congr p q u 0 (by simp) _ _ t 0 fun s' k _ _ _ hk => by
          have : (s',k) ∉ ({c | m ≤ c.1 + c.2} : Set (ℕ×ℕ)) := fun h => by have : m ≤ s'+k := h; omega
          simp only [piece, if_neg this]).1
      unfold XX; rw [this s (by omega), this (s+1) le_rfl]
    have e2 : ∀ w w', XX p q (cut m u) r (piece {c | m ≤ c.1 + c.2} w w') = XX p q (cut m u) r w' := by
      intro w w'
      have : ∀ t, white p q (cut m u) (piece {c | m ≤ c.1 + c.2} w w') t 0 = white p q (cut m u) w' t 0 := fun t =>
        (white_congr p q (cut m u) m (fun k hk => by unfold cut; rw [if_pos hk]) _ _ t 0 fun s' k _ _ hk _ => by
          have : (s',k) ∈ ({c | m ≤ c.1 + c.2} : Set (ℕ×ℕ)) := show m ≤ s'+k by omega
          simp only [piece, if_pos this]).1
      unfold XX; rw [this r, this (r+1)]
    simp only [e1, e2, integral_const_mul, integral_mul_const]
  have s1 : ∫ w, XX p q u s w * XX p q u r w ∂drawLaw ≤ ∫ w, XX p q u s w * XX p q (cut m u) r w ∂drawLaw + ∫ w, δ w ∂drawLaw := by
    rw [← integral_add (XXm_int _ _ _ _ _ _) δi]
    refine integral_mono (XXm_int _ _ _ _ _ _) ((XXm_int _ _ _ _ _ _).add δi) fun w => ?_
    have a := XX_bd p q u s w; have b := (abs_le.1 (dX w)).2
    have : 0 ≤ δ w := (abs_nonneg _).trans (dX w)
    show XX p q u s w * XX p q u r w ≤ XX p q u s w * XX p q (cut m u) r w + δ w
    nlinarith
  have s2 : ∫ w, XX p q (cut m u) r w ∂drawLaw ≤ ∫ w, XX p q u r w ∂drawLaw + ∫ w, δ w ∂drawLaw := by
    rw [← integral_add (XX_int _ _ _ _) δi]
    exact integral_mono (XX_int _ _ _ _) ((XX_int _ _ _ _).add δi) fun w => by
      have b := (abs_le.1 (dX w)).1
      show XX p q (cut m u) r w ≤ XX p q u r w + δ w
      linarith
  have s3 : 0 ≤ ∫ w, XX p q u s w ∂drawLaw := integral_nonneg fun w => (XX_bd _ _ _ _ _).1
  have s4 : ∫ w, XX p q u s w ∂drawLaw ≤ 1 := by
    have := integral_mono (XX_int p q u s) (integrable_const (1:ℝ)) (fun w => (XX_bd p q u s w).2); simpa using this
  have s5 : 0 ≤ ∫ w, δ w ∂drawLaw := integral_nonneg fun w => (abs_nonneg _).trans (dX w)
  rw [ind'] at s1
  have e8 : 8/retention p q * (√κ)^r = 4/retention p q * (√κ)^r + 4/retention p q * (√κ)^r := by ring
  nlinarith [mul_le_mul_of_nonneg_left s2 s3, mul_le_of_le_one_left s5 s4]


lemma cell1 (f : ℕ → ℝ) (hf : ∀ r, f r = 0 ∨ f r = 1) (S : Finset ℕ) :
    ∑ r ∈ S, f r ≤ 1 + ∑ r ∈ S, ∑ r' ∈ S.filter (fun r' => r < r'), f r * f r' := by
  have f0 : ∀ r, 0 ≤ f r := fun r => by rcases hf r with h | h <;> rw [h]; norm_num
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hn : a ∉ S := fun h => lt_irrefl _ (ha a h)
    rw [Finset.sum_insert hn, Finset.sum_insert hn]
    have e1 : (insert a S).filter (fun r' => a < r') = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
      rintro (h | h)
      · omega
      · have := ha x h; omega
    have e2 : ∀ r ∈ S, ∑ r' ∈ (insert a S).filter (fun r' => r < r'), f r * f r' = f r * f a + ∑ r' ∈ S.filter (fun r' => r < r'), f r * f r' := by
      intro r hr
      rw [Finset.filter_insert, if_pos (ha r hr), Finset.sum_insert (by simp [hn])]
    rw [e1, Finset.sum_empty, Finset.sum_congr rfl e2, Finset.sum_add_distrib, ← Finset.sum_mul]
    have : 0 ≤ ∑ r ∈ S, ∑ r' ∈ S.filter (fun r' => r < r'), f r * f r' := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun r' _ => mul_nonneg (f0 r) (f0 r')
    rcases hf a with h | h <;> rw [h] <;> linarith

lemma cells (f : ℕ → ℝ) (hf : ∀ r, f r = 0 ∨ f r = 1) (a h D : ℕ) :
    ∑ r ∈ Finset.Ico a (a+D*h), f r ≤ D + ∑ r ∈ Finset.Ico a (a+D*h), ∑ r' ∈ Finset.Ioc r (r+h), f r * f r' := by
  have f0 : ∀ r, 0 ≤ f r := fun r => by rcases hf r with h | h <;> rw [h]; norm_num
  induction D with
  | zero => simp
  | succ D ih =>
    have e : a + (D+1)*h = (a+D*h)+h := by ring
    rw [e, ← Finset.sum_Ico_consecutive _ (show a ≤ a+D*h by omega) (show a+D*h ≤ a+D*h+h by omega), ← Finset.sum_Ico_consecutive _ (show a ≤ a+D*h by omega) (show a+D*h ≤ a+D*h+h by omega)]
    have c := cell1 f hf (Finset.Ico (a+D*h) (a+D*h+h))
    have c2 : ∑ r ∈ Finset.Ico (a+D*h) (a+D*h+h), ∑ r' ∈ (Finset.Ico (a+D*h) (a+D*h+h)).filter (fun r' => r < r'), f r * f r' ≤ ∑ r ∈ Finset.Ico (a+D*h) (a+D*h+h), ∑ r' ∈ Finset.Ioc r (r+h), f r * f r' := by
      refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun r' _ _ => mul_nonneg (f0 r) (f0 r')
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc] at hx hr ⊢; omega
    push_cast; linarith

lemma poly_geom (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) : ∃ C, 0 ≤ C ∧ ∀ r : ℕ, (r:ℝ) * ((2*r+1) * σ^r) ≤ C * (√σ)^r := by
  have s0 : 0 < √σ := Real.sqrt_pos.2 h0
  have s1 : √σ < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h1
  obtain ⟨C, hC⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (show |√σ| < 1 by rw [abs_of_pos s0]; exact s1)).bddAbove_range
  have hC' : ∀ m : ℕ, (m:ℝ)^2 * (√σ)^m ≤ C := fun m => hC ⟨m, rfl⟩
  have hC0 : 0 ≤ C := by have := hC' 0; simpa using this
  refine ⟨3*C, by positivity, fun r => ?_⟩
  have e : σ^r = (√σ)^r * (√σ)^r := by rw [← mul_pow, Real.mul_self_sqrt h0.le]
  have h2 : (r:ℝ) * (2*r+1) ≤ 3 * r^2 := by
    have : (r:ℝ) ≤ r^2 := by exact_mod_cast Nat.le_self_pow (by norm_num) r
    nlinarith
  calc _ = ((r:ℝ) * (2*r+1)) * (√σ)^r * (√σ)^r := by rw [e]; ring
    _ ≤ (3 * r^2) * (√σ)^r * (√σ)^r := by gcongr
    _ = 3 * ((r:ℝ)^2 * (√σ)^r) * (√σ)^r := by ring
    _ ≤ _ := by have := hC' r; gcongr

lemma geomIco (κ : ℝ) (h0 : 0 < κ) (h1 : κ < 1) (a b : ℕ) : ∑ s ∈ Finset.Ico a b, κ^s ≤ κ^a * (1/(1-κ)) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [pow_add, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (geomLe κ h0.le h1 _) (by positivity)

noncomputable def EXs (p q : ℝ) (u : ℕ → ℝ) (s : ℕ) : ℝ := ∫ w, XX p q u s w ∂drawLaw
noncomputable def NN (p q : ℝ) (u : ℕ → ℝ) (t : ℕ) (w : Draw) : ℝ := ∑ s ∈ Finset.range t, XX p q u s w

lemma EXs_bd (p q : ℝ) (u : ℕ → ℝ) (s : ℕ) : 0 ≤ EXs p q u s ∧ EXs p q u s ≤ 1 := by
  refine ⟨integral_nonneg fun w => (XX_bd _ _ _ _ _).1, ?_⟩
  have := integral_mono (XX_int p q u s) (integrable_const (1:ℝ)) (fun w => (XX_bd p q u s w).2); unfold EXs; simpa using this

lemma cov_s (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) : ∃ (D C : ℝ), 0 ≤ D ∧ 0 ≤ C ∧ ∃ c : ℕ → ℝ, (∀ s, 0 ≤ c s) ∧ (∀ t, ∑ s ∈ Finset.range t, c s ≤ C) ∧
    ∀ (u : ℕ → ℝ), (∀ i, 0 ≤ u i ∧ u i ≤ 1) → ∀ s t : ℕ,
    ∑ r ∈ Finset.Ico (s+1) t, ∫ w, XX p q u s w * XX p q u r w ∂drawLaw ≤ EXs p q u s * ∑ r ∈ Finset.Ico (s+1) t, EXs p q u r + D * EXs p q u s + c s := by
  obtain ⟨n1, σ, hn1, s0, s1, H1⟩ := near p q hq hqp hp
  obtain ⟨n2, τ, C2, hn2, t0, t1, hC2, H2⟩ := far p q hq hqp hp
  obtain ⟨C1, hC1, H3⟩ := poly_geom σ s0 s1
  have g0 : 0 < √σ := Real.sqrt_pos.2 s0
  have g1 : √σ < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using s1
  have q1 : 0 < 1 - √σ := by linarith
  have q2 : 0 < 1 - τ := by linarith
  let K1 := C1 * (1/(1-√σ))
  let K2 := C2 * (1/(1-τ))
  let K3 : ℝ := (n2*(n1+2):ℕ)
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  have hK3 : 0 ≤ K3 := by positivity
  refine ⟨(6*n1*n2:ℕ), K1*(1/(1-√σ)) + K2*(1/(1-τ)) + n1*K3, by positivity, by positivity, fun s => K1*(√σ)^s + K2*τ^s + (if s < n1 then K3 else 0), fun s => by dsimp only; split_ifs <;> positivity, fun t => ?_, fun u hu s t => ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have a := mul_le_mul_of_nonneg_left (geomLe (√σ) g0.le g1 t) hK1
    have b := mul_le_mul_of_nonneg_left (geomLe τ t0.le t1 t) hK2
    have c : ∑ s ∈ Finset.range t, (if s < n1 then K3 else 0) ≤ n1*K3 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hK3
      have : ((Finset.range t).filter (fun s => s < n1)).card ≤ (Finset.range n1).card := Finset.card_le_card fun x hx => by simp at hx ⊢; omega
      rw [Finset.card_range] at this; exact_mod_cast this
    linarith
  -- main
  set M := n2*(s+2) with hM
  have Es := EXs_bd p q u s
  have nnI : ∀ a b, 0 ≤ ∫ w, XX p q u a w * XX p q u b w ∂drawLaw := fun a b => integral_nonneg fun w => mul_nonneg (XX_bd _ _ _ _ _).1 (XX_bd _ _ _ _ _).1
  have split1 : ∑ r ∈ Finset.Ico (s+1) t, ∫ w, XX p q u s w * XX p q u r w ∂drawLaw ≤ ∑ r ∈ Finset.Ico (s+1) t, (EXs p q u s * EXs p q u r + C2 * τ^r) + ∑ r ∈ Finset.Ico (s+1) M, ∫ w, XX p q u s w * XX p q u r w ∂drawLaw := by
    have : ∑ r ∈ Finset.Ico (s+1) t, ∫ w, XX p q u s w * XX p q u r w ∂drawLaw ≤ ∑ r ∈ Finset.Ico (s+1) t, ((EXs p q u s * EXs p q u r + C2 * τ^r) + if r < M then ∫ w, XX p q u s w * XX p q u r w ∂drawLaw else 0) := by
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases h : r < M
      · rw [if_pos h]
        have := mul_nonneg Es.1 (EXs_bd p q u r).1
        have : 0 ≤ C2 * τ^r := by positivity
        linarith
      · rw [if_neg h, add_zero]; exact H2 u hu s r (not_lt.1 h)
    refine this.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter]
    refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun r _ _ => nnI _ _)
    simp at hx ⊢; omega
  have far1 : ∑ r ∈ Finset.Ico (s+1) t, (EXs p q u s * EXs p q u r + C2 * τ^r) ≤ EXs p q u s * ∑ r ∈ Finset.Ico (s+1) t, EXs p q u r + K2*τ^s := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have a := mul_le_mul_of_nonneg_left (geomIco τ t0 t1 (s+1) t) hC2
    have b : τ^(s+1) ≤ τ^s := pow_le_pow_of_le_one t0.le t1.le (by omega)
    have : C2 * (τ^(s+1) * (1/(1-τ))) ≤ K2*τ^s := by
      calc _ ≤ C2 * (τ^s * (1/(1-τ))) := by gcongr
        _ = _ := by simp only [K2]; ring
    linarith
  have mid : ∑ r ∈ Finset.Ico (s+1) M, ∫ w, XX p q u s w * XX p q u r w ∂drawLaw ≤ (6*n1*n2:ℕ) * EXs p q u s + K1*(√σ)^s + (if s < n1 then K3 else 0) := by
    by_cases hs : s < n1
    · rw [if_pos hs]
      have : ∑ r ∈ Finset.Ico (s+1) M, ∫ w, XX p q u s w * XX p q u r w ∂drawLaw ≤ ∑ r ∈ Finset.Ico (s+1) M, (1:ℝ) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have := integral_mono (XXm_int p q u u s r) (integrable_const (1:ℝ)) (fun w => mul_le_one₀ (XX_bd p q u s w).2 (XX_bd p q u r w).1 (XX_bd p q u r w).2)
        simpa using this
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico] at this
      have h2 : ((M-(s+1):ℕ):ℝ) ≤ K3 := by
        have : M ≤ n2*(n1+2) := Nat.mul_le_mul_left _ (by omega)
        simp only [K3]; exact_mod_cast (by omega : M-(s+1) ≤ n2*(n1+2))
      have : 0 ≤ ((6*n1*n2:ℕ):ℝ) * EXs p q u s := mul_nonneg (by positivity) Es.1
      have : 0 ≤ K1*(√σ)^s := by positivity
      linarith
    · rw [if_neg hs, add_zero]
      set h := s / n1 with hh
      have hh1 : n1*h ≤ s := Nat.mul_div_le s n1
      have hh2 : s < n1*(h+1) := Nat.lt_mul_div_succ s (by omega)
      have hh3 : 1 ≤ h := (Nat.one_le_div_iff (by omega)).2 (by omega)
      set D := 6*n1*n2 with hD
      have hMD : M ≤ (s+1) + D*h := by
        have a1 : s ≤ 2*(n1*h) := by nlinarith
        have a2 : s + 2 ≤ 3*s := by omega
        have a3 : M ≤ n2*(3*(2*(n1*h))) := Nat.mul_le_mul_left _ (by omega)
        have : n2*(3*(2*(n1*h))) = D*h := by rw [hD]; ring
        omega
      have hhs : h ≤ s := Nat.div_le_self _ _
      let P : Draw → ℝ := fun w => ∑ r ∈ Finset.Ico (s+1) (s+1+D*h), ∑ r' ∈ Finset.Ioc r (r+h), XX p q u r w * XX p q u r' w
      have Pi : Integrable P drawLaw := integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun r' _ => XXm_int p q u u r r'
      have PE : ∫ w, P w ∂drawLaw ≤ K1*(√σ)^s := by
        simp only [P]
        rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun r' _ => XXm_int p q u u r r']
        calc _ ≤ ∑ r ∈ Finset.Ico (s+1) (s+1+D*h), C1 * (√σ)^r := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hr := (Finset.mem_Ico.1 hr).1
              rw [integral_finsetSum _ fun r' _ => XXm_int p q u u r r']
              refine le_trans ?_ (H3 r)
              calc _ ≤ ∑ r' ∈ Finset.Ioc r (r+h), (2*(r:ℝ)+1)*σ^r := by
                    refine Finset.sum_le_sum fun r' hr' => ?_
                    have hr' := Finset.mem_Ioc.1 hr'
                    refine H1 u r r' hr'.1 ?_
                    have := Nat.mul_le_mul_left n1 (show r'-r ≤ h by omega); omega
                _ = (h:ℝ) * ((2*(r:ℝ)+1)*σ^r) := by simp
                _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : h ≤ r)) (by positivity)
          _ = C1 * ∑ r ∈ Finset.Ico (s+1) (s+1+D*h), (√σ)^r := by rw [Finset.mul_sum]
          _ ≤ C1 * ((√σ)^(s+1) * (1/(1-√σ))) := mul_le_mul_of_nonneg_left (geomIco _ g0 g1 _ _) hC1
          _ ≤ C1 * ((√σ)^s * (1/(1-√σ))) := by
              have : (√σ)^(s+1) ≤ (√σ)^s := pow_le_pow_of_le_one g0.le g1.le (by omega)
              gcongr
          _ = _ := by simp only [K1]; ring
      calc _ ≤ ∑ r ∈ Finset.Ico (s+1) (s+1+D*h), ∫ w, XX p q u s w * XX p q u r w ∂drawLaw :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hMD) fun r _ _ => nnI _ _
        _ = ∫ w, ∑ r ∈ Finset.Ico (s+1) (s+1+D*h), XX p q u s w * XX p q u r w ∂drawLaw := (integral_finsetSum _ fun r _ => XXm_int p q u u s r).symm
        _ ≤ ∫ w, ((D:ℝ) * XX p q u s w + P w) ∂drawLaw := by
            refine integral_mono (integrable_finsetSum _ fun r _ => XXm_int p q u u s r) (((XX_int p q u s).const_mul _).add Pi) fun w => ?_
            show ∑ r ∈ Finset.Ico (s+1) (s+1+D*h), XX p q u s w * XX p q u r w ≤ (D:ℝ) * XX p q u s w + P w
            rw [← Finset.mul_sum]
            have c := cells (fun r => XX p q u r w) (fun r => (XX_cases p q u r w).imp id And.left) (s+1) h D
            have P0 : 0 ≤ P w := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun r' _ => mul_nonneg (XX_bd _ _ _ _ _).1 (XX_bd _ _ _ _ _).1
            rcases XX_cases p q u s w with h | ⟨h, -⟩
            · rw [h]; simpa using P0
            · rw [h, one_mul, mul_one]; exact c
        _ = (D:ℝ) * EXs p q u s + ∫ w, P w ∂drawLaw := by rw [integral_add ((XX_int p q u s).const_mul _) Pi, integral_const_mul]; rfl
        _ ≤ _ := by linarith
  linarith

lemma sq_sum (x : ℕ → ℝ) (t : ℕ) : (∑ s ∈ Finset.range t, x s)^2 = ∑ s ∈ Finset.range t, x s^2 + 2 * ∑ s ∈ Finset.range t, ∑ r ∈ Finset.Ico (s+1) t, x s * x r := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e : ∑ s ∈ Finset.range (t+1), ∑ r ∈ Finset.Ico (s+1) (t+1), x s * x r = ∑ s ∈ Finset.range t, ∑ r ∈ Finset.Ico (s+1) t, x s * x r + (∑ s ∈ Finset.range t, x s) * x t := by
      rw [Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.sum_Ico_succ_top (by have := Finset.mem_range.1 hs; omega)]
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, add_sq, ih]; ring

lemma NN_int (p q : ℝ) (u : ℕ → ℝ) (t : ℕ) : Integrable (NN p q u t) drawLaw := integrable_finsetSum _ fun s _ => XX_int p q u s
lemma ENN (p q : ℝ) (u : ℕ → ℝ) (t : ℕ) : ∫ w, NN p q u t w ∂drawLaw = ∑ s ∈ Finset.range t, EXs p q u s := integral_finsetSum _ fun s _ => XX_int p q u s

lemma var_bd (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) : ∃ K, 0 ≤ K ∧ ∀ (u : ℕ → ℝ), (∀ i, 0 ≤ u i ∧ u i ≤ 1) → ∀ t : ℕ,
    Integrable (fun w => (NN p q u t w - ∑ s ∈ Finset.range t, EXs p q u s)^2) drawLaw ∧
    ∫ w, (NN p q u t w - ∑ s ∈ Finset.range t, EXs p q u s)^2 ∂drawLaw ≤ K * (∑ s ∈ Finset.range t, EXs p q u s + 1) := by
  obtain ⟨D, C, hD, hC, c, c0, cS, H⟩ := cov_s p q hq hqp hp
  refine ⟨1 + 2*D + 2*C, by positivity, fun u hu t => ?_⟩
  set e := ∑ s ∈ Finset.range t, EXs p q u s with he
  have e0 : 0 ≤ e := Finset.sum_nonneg fun s _ => (EXs_bd p q u s).1
  have i1 : Integrable (fun w => ∑ s ∈ Finset.range t, XX p q u s w * XX p q u s w) drawLaw := integrable_finsetSum _ fun s _ => XXm_int p q u u s s
  have i2 : Integrable (fun w => ∑ s ∈ Finset.range t, ∑ r ∈ Finset.Ico (s+1) t, XX p q u s w * XX p q u r w) drawLaw := integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun r _ => XXm_int p q u u s r
  have ex : (fun w => (NN p q u t w - e)^2) = fun w => e^2 + 1 * (∑ s ∈ Finset.range t, XX p q u s w * XX p q u s w) + 2 * (∑ s ∈ Finset.range t, ∑ r ∈ Finset.Ico (s+1) t, XX p q u s w * XX p q u r w) + (-(2*e)) * NN p q u t w := by
    funext w
    have := sq_sum (fun s => XX p q u s w) t
    have h2 : NN p q u t w = ∑ s ∈ Finset.range t, XX p q u s w := rfl
    rw [← h2] at this
    simp only [sq] at this ⊢
    linear_combination this
  rw [ex]
  refine ⟨(((integrable_const _).add (i1.const_mul _)).add (i2.const_mul _)).add ((NN_int p q u t).const_mul _), ?_⟩
  rw [lin3 _ _ _ i1 i2 (NN_int p q u t), ENN, ← he]
  have a1 : ∫ w, ∑ s ∈ Finset.range t, XX p q u s w * XX p q u s w ∂drawLaw = e := by
    rw [integral_finsetSum _ fun s _ => XXm_int p q u u s s, he]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold EXs; congr 1; funext w
    rcases XX_cases p q u s w with h | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have a2 : ∫ w, ∑ s ∈ Finset.range t, ∑ r ∈ Finset.Ico (s+1) t, XX p q u s w * XX p q u r w ∂drawLaw ≤ ∑ s ∈ Finset.range t, ∑ r ∈ Finset.Ico (s+1) t, EXs p q u s * EXs p q u r + D * e + C := by
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun r _ => XXm_int p q u u s r]
    refine (Finset.sum_le_sum fun s _ => (le_of_eq (integral_finsetSum _ fun r _ => XXm_int p q u u s r)).trans (H u hu s t)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have e9 : ∑ s ∈ Finset.range t, EXs p q u s * ∑ r ∈ Finset.Ico (s+1) t, EXs p q u r = ∑ s ∈ Finset.range t, ∑ r ∈ Finset.Ico (s+1) t, EXs p q u s * EXs p q u r := Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
    rw [e9, ← he]
    have := cS t
    linarith
  have a3 := sq_sum (EXs p q u) t
  rw [← he] at a3
  have a4 : 0 ≤ ∑ s ∈ Finset.range t, EXs p q u s^2 := Finset.sum_nonneg fun s _ => sq_nonneg _
  rw [a1]
  nlinarith [mul_nonneg hC e0]


lemma bc_real (A : ℕ → Set Draw) (g : ℕ → ℝ) (hg : Summable g) (h : ∀ j, drawLaw.real (A j) ≤ g j) : ∀ᵐ w ∂drawLaw, ∀ᶠ j in atTop, w ∉ A j := by
  refine ae_eventually_notMem (ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) hg.tsum_ofReal_lt_top))
  rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (h j)

lemma NN_mono (p q : ℝ) (u : ℕ → ℝ) (w : Draw) {a b : ℕ} (h : a ≤ b) : NN p q u a w ≤ NN p q u b w :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => (XX_bd _ _ _ _ _).1

lemma lln (p q : ℝ) (u : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (E : ℕ → ℝ) (hE : E = fun t => ∑ s ∈ Finset.range t, EXs p q u s)
    (hi : ∀ t, Integrable (fun w => (NN p q u t w - E t)^2) drawLaw) (hv : ∀ t, ∫ w, (NN p q u t w - E t)^2 ∂drawLaw ≤ K * (E t + 1))
    (hT : Tendsto E atTop atTop) : ∀ᵐ w ∂drawLaw, Tendsto (fun t => NN p q u t w / E t) atTop (𝓝 1) := by
  classical
  have Em : Monotone E := fun a b h => by rw [hE]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun s _ _ => (EXs_bd p q u s).1
  have ex : ∀ j : ℕ, ∃ t, (j:ℝ)^2 ≤ E t := fun j => (hT.eventually_ge_atTop _).exists
  let T : ℕ → ℕ := fun j => Nat.find (ex j)
  have T1 : ∀ j : ℕ, (j:ℝ)^2 ≤ E (T j) := fun j => Nat.find_spec (ex j)
  have T2 : ∀ j : ℕ, E (T j) ≤ (j:ℝ)^2 + 1 := by
    intro j
    rcases Nat.eq_zero_or_pos (T j) with h | h
    · rw [h, hE]; simp; positivity
    · obtain ⟨m, hm⟩ : ∃ m, T j = m+1 := ⟨T j - 1, by omega⟩
      have : ¬ (j:ℝ)^2 ≤ E m := Nat.find_min (ex j) (show m < T j by omega)
      have e : E (m+1) = E m + EXs p q u m := by rw [hE]; exact Finset.sum_range_succ _ _
      rw [hm, e]; linarith [(EXs_bd p q u m).2]
  have main : ∀ k : ℕ, ∀ᵐ w ∂drawLaw, ∀ᶠ j : ℕ in atTop, w ∉ {w | ((1/((k:ℝ)+1)) * ((j:ℝ)+1)^2)^2 ≤ (NN p q u (T (j+1)) w - E (T (j+1)))^2} := by
    intro k
    set ε : ℝ := 1/((k:ℝ)+1) with hε
    have e0 : 0 < ε := by positivity
    have sm : Summable fun j : ℕ => (3*K/ε^2) * (1/((j:ℝ)+1)^2) := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (show 1 < 2 by norm_num))
      refine Summable.mul_left _ ?_
      simpa using this
    refine bc_real _ _ sm fun j => ?_
    have a := mul_meas_ge_le_integral_of_nonneg (μ := drawLaw) (Filter.Eventually.of_forall fun w => sq_nonneg (NN p q u (T (j+1)) w - E (T (j+1)))) (hi (T (j+1))) ((ε * ((j:ℝ)+1)^2)^2)
    have b := a.trans (hv (T (j+1)))
    have c := T2 (j+1)
    push_cast at c
    have x0 : (1:ℝ) ≤ ((j:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have d : K * (E (T (j+1)) + 1) ≤ K * (3 * ((j:ℝ)+1)^2) := mul_le_mul_of_nonneg_left (by linarith) hK
    have f : 0 < (ε * ((j:ℝ)+1)^2)^2 := by positivity
    have g := (le_div_iff₀' f).2 (b.trans d)
    refine g.trans (le_of_eq ?_)
    field_simp
  filter_upwards [ae_all_iff.2 main] with w hw
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < δ/6 by positivity)
  set ε : ℝ := 1/((k:ℝ)+1) with hε
  have e0 : 0 < ε := by positivity
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hw k)
  obtain ⟨J2, hJ2⟩ := exists_nat_gt (4/ε)
  obtain ⟨t0, ht0⟩ := eventually_atTop.1 (hT.eventually_ge_atTop (((J+J2+2:ℕ):ℝ)^2))
  refine ⟨t0, fun t ht => ?_⟩
  have h1 := ht0 t ht
  have E0 : 0 ≤ E t := (sq_nonneg _).trans h1
  set j := ⌊√(E t)⌋₊ with hj
  have j1 : (j:ℝ)^2 ≤ E t := by
    have := Nat.floor_le (Real.sqrt_nonneg (E t))
    calc _ ≤ (√(E t))^2 := pow_le_pow_left₀ (by positivity) this 2
      _ = _ := Real.sq_sqrt E0
  have j2 : E t < ((j:ℝ)+1)^2 := by
    have := Nat.lt_floor_add_one (√(E t))
    calc E t = (√(E t))^2 := (Real.sq_sqrt E0).symm
      _ < _ := pow_lt_pow_left₀ this (Real.sqrt_nonneg _) (by norm_num)
  have j3 : J+J2+2 ≤ j := Nat.le_floor (Real.le_sqrt_of_sq_le h1)
  have t1 : T j ≤ t := Nat.find_min' (ex j) j1
  have t2 : t ≤ T (j+1) := by
    by_contra h
    have := (T1 (j+1)).trans (Em (not_le.1 h).le)
    push_cast at this; linarith
  have b1 := hJ j (by omega)
  have b2 := hJ (j-1) (by omega)
  have ej : ((j-1:ℕ):ℝ) + 1 = j := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [show j-1+1 = j by omega, ej] at b2
  simp only [Set.mem_setOf_eq, not_le] at b1 b2
  have jpos : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have c1 := abs_lt.1 (abs_lt_of_sq_lt_sq b1 (by positivity))
  have c2 := abs_lt.1 (abs_lt_of_sq_lt_sq b2 (by positivity))
  have n1 := NN_mono p q u w t2
  have n2 := NN_mono p q u w t1
  have T3 := T2 (j+1)
  have T4 := T1 j
  push_cast at T3
  have jb : 4 ≤ ε * j := by
    have : (J2:ℝ) ≤ j := by exact_mod_cast (by omega : J2 ≤ j)
    have := (div_lt_iff₀ e0).1 (hJ2.trans_le this)
    linarith
  have j1' : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have jq : 4 * (j:ℝ) ≤ ε * (j:ℝ)^2 := by nlinarith
  have jr : ε * ((j:ℝ)+1)^2 ≤ 4 * (ε * (j:ℝ)^2) := by
    have : ((j:ℝ)+1)^2 ≤ 4 * (j:ℝ)^2 := by nlinarith
    nlinarith
  have Ep : 0 < E t := lt_of_lt_of_le (by positivity) j1
  have fin : |NN p q u t w - E t| ≤ 5 * ε * E t := by
    have : ε * (j:ℝ)^2 ≤ ε * E t := mul_le_mul_of_nonneg_left j1 e0.le
    have ex2 : ((j:ℝ)+1)^2 = (j:ℝ)^2 + 2*j + 1 := by ring
    rw [ex2] at T3 jr c1 b1
    have c11 := c1.1; have c12 := c1.2; have c21 := c2.1; have c22 := c2.2
    rw [ex2] at j2
    rw [abs_le]; constructor <;> linarith
  rw [Real.dist_eq, show NN p q u t w / E t - 1 = (NN p q u t w - E t)/E t by field_simp, abs_div, abs_of_pos Ep, div_lt_iff₀ Ep]
  refine lt_of_le_of_lt fin (mul_lt_mul_of_pos_right ?_ Ep)
  linarith

lemma C_eq (p q : ℝ) (u : ℕ → ℝ) (w : Draw) (t : ℕ) : (changeCount p q u w t : ℝ) = 2 * NN p q u t w + ind (white p q u w t 0) - ind (white p q u w 0 0) := by
  induction t with
  | zero => simp [changeCount, NN]
  | succ t ih =>
    have e : (changeCount p q u w (t+1) : ℝ) = changeCount p q u w t + if white p q u w (t+1) 0 ≠ white p q u w t 0 then 1 else 0 := by
      unfold changeCount
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]; push_cast; ring
      · simp
    have e2 : NN p q u (t+1) w = NN p q u t w + XX p q u t w := Finset.sum_range_succ _ _
    rw [e, e2, ih]; unfold XX
    cases white p q u w (t+1) 0 <;> cases white p q u w t 0 <;> simp [ind] <;> ring

lemma ev_const (f : ℕ → Bool) (h : ∀ᶠ t in atTop, f t = true → f (t+1) = true) : (∀ᶠ t in atTop, f t = true) ∨ (∀ᶠ t in atTop, f t = false) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 h
  by_cases c : ∃ t ≥ T, f t = true
  · obtain ⟨t, ht, h1⟩ := c
    left; refine eventually_atTop.2 ⟨t, fun s hs => ?_⟩
    induction s, hs using Nat.le_induction with
    | base => exact h1
    | succ s hs ih => exact hT s (by omega) ih
  · right; push Not at c
    exact eventually_atTop.2 ⟨T, fun t ht => by simpa using c t ht⟩

lemma fin_case (p q : ℝ) (u : ℕ → ℝ) (h : Summable (EXs p q u)) : ∀ᵐ w ∂drawLaw, ∀ᶠ s in atTop, XX p q u s w = 0 := by
  have := bc_real (fun s => {w | (1:ℝ) ≤ XX p q u s w}) _ h fun s => by
    have := mul_meas_ge_le_integral_of_nonneg (μ := drawLaw) (Filter.Eventually.of_forall fun w => (XX_bd p q u s w).1) (XX_int p q u s) 1
    rwa [one_mul] at this
  filter_upwards [this] with w hw
  filter_upwards [hw] with s hs
  rcases XX_cases p q u s w with h | ⟨h, -⟩
  · exact h
  · exact absurd (show (1:ℝ) ≤ XX p q u s w by rw [h]) hs

lemma one_sub_prod_le (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1) (S : Finset ℕ) : 1 - ∏ k ∈ S, (1 - b k) ≤ ∑ k ∈ S, b k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := prod_unit b hb S
    nlinarith [(hb a).1, mul_le_of_le_one_right (hb a).1 this.2]

lemma GG_nn (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (g : ℕ → ℕ → ℝ) (h : ∀ x y, 0 ≤ g x y) (s x y : ℕ) : 0 ≤ GG p q g s x y := by
  rw [← GG_const p q 0 s x y]; exact GG_mono p q hq hqp hp _ _ h s x y

lemma Pw_zero (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hs : Summable u) (x : ℕ) :
    Tendsto (fun s => Pw p q u s x) atTop (𝓝 0) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := tht_facts p q hq hqp hp
  have hb : ∀ k, 0 ≤ retention p q * u k ∧ retention p q * u k ≤ 1 := fun k => ⟨mul_nonneg h3.le (hu k).1, mul_le_one₀ h4 (hu k).1 (hu k).2⟩
  have hsb : Summable fun k => retention p q * u k := hs.mul_left _
  have PF := fun s => Pw_formula p q hq hqp hp u hu s x
  set b := fun k => retention p q * u k with hbd
  have key : ∀ δ > 0, ∃ m : ℕ, ∀ s, retention p q * Pw p q u s x ≤ δ + 2^m * (1-q/2)^s := by
    intro δ hδ
    obtain ⟨S, hS⟩ := (summable_iff_vanishing_norm.1 hsb) δ hδ
    obtain ⟨m, hm⟩ : ∃ m, ∀ k ∈ S, k < m := ⟨S.sup id + 1, fun k hk => Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩
    refine ⟨m, fun s => ?_⟩
    have pt : ∀ x y, g0 b x y ≤ δ + 2^m * (1/2:ℝ)^x := by
      intro x y
      by_cases hx : x < m
      · have : (1:ℝ) ≤ 2^m * (1/2:ℝ)^x := by
          calc (1:ℝ) = 2^m * (1/2:ℝ)^m := by rw [← mul_pow]; norm_num
            _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hx.le) (by positivity)
        linarith [(g0_bd b hb x y).2]
      · have h7 : (0:ℝ) ≤ 2^m * (1/2:ℝ)^x := by positivity
        unfold g0; split_ifs
        · have a := one_sub_prod_le b hb (Finset.Ico x y)
          have c := hS (Finset.Ico x y) (Finset.disjoint_left.2 fun k hk hk' => by have := hm k hk'; have := (Finset.mem_Ico.1 hk).1; omega)
          have := le_abs_self (∑ k ∈ Finset.Ico x y, b k)
          rw [Real.norm_eq_abs] at c; linarith
        · linarith
    have GP : ∀ s x y, GG p q (fun x _ => δ + 2^m * (1/2:ℝ)^x) s x y = δ + (1-q/2)^s * (2^m * (1/2:ℝ)^x) := by
      intro s; induction s with
      | zero => intro x y; simp [GG]
      | succ s ih => intro x y; simp only [GG, TT, ih]; ring
    have a := GG_mono p q hq hqp hp _ _ pt s x (x+1)
    rw [GP] at a
    have c := mul_nonneg h0 (GG_nn p q hq hqp hp (g0 b) (fun x y => (g0_bd b hb x y).1) s (x+1) x)
    have hx : (1/2:ℝ)^x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hn : 0 ≤ 2^m * (1-q/2)^s := mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
    have : (1-q/2)^s * (2^m * (1/2:ℝ)^x) ≤ 2^m * (1-q/2)^s := by
      calc _ = (2^m * (1-q/2)^s) * (1/2:ℝ)^x := by ring
        _ ≤ _ := mul_le_of_le_one_right hn hx
    rw [PF s]; linarith
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨m, hm⟩ := key (retention p q * δ/2) (by positivity)
  have lim : Tendsto (fun s : ℕ => (2:ℝ)^m * (1-q/2)^s) atTop (𝓝 (2^m * 0)) := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).const_mul _
  rw [mul_zero] at lim
  obtain ⟨T, hT⟩ := eventually_atTop.1 (lim.eventually_lt_const (show 0 < retention p q * δ/2 by positivity))
  refine ⟨T, fun s hs => ?_⟩
  have a := hm s; have b := hT s hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Pw_nn p q u s x).1]
  have : retention p q * Pw p q u s x < retention p q * δ := by linarith
  exact lt_of_mul_lt_mul_left this h3.le

lemma white_beyond (p q : ℝ) (u : ℕ → ℝ) (n : ℕ) (h : ∀ k ≥ n, u k = 0) (w : Draw) (t : ℕ) : ∀ x ≥ n, white p q u w t x = false := by
  induction t with
  | zero => intro x hx; simp only [white]; rw [h x hx, if_neg (not_lt.2 (w (0,x)).2.1)]
  | succ t ih => intro x hx; rw [white_upd, ih x hx, ih (x+1) (by omega), upd_ff]

noncomputable def Hs (p q : ℝ) (u : ℕ → ℝ) (s : ℕ) (w : Draw) : ℝ := ∏ r ∈ Finset.range (s+1), (1 - ind (white p q u w r 0))

lemma Hs_bd (p q : ℝ) (u : ℕ → ℝ) (s : ℕ) (w : Draw) : 0 ≤ Hs p q u s w ∧ Hs p q u s w ≤ 1 :=
  ⟨Finset.prod_nonneg fun r _ => by linarith [(ind_bd (white p q u w r 0)).2], Finset.prod_le_one (fun r _ => by linarith [(ind_bd (white p q u w r 0)).2]) fun r _ => by linarith [(ind_bd (white p q u w r 0)).1]⟩
lemma Hs_meas (p q : ℝ) (u : ℕ → ℝ) (s : ℕ) : Measurable (Hs p q u s) := by
  unfold Hs; exact Finset.measurable_prod _ fun r _ => measurable_const.sub (ind_meas p q u r 0)
lemma Hs_int (p q : ℝ) (u : ℕ → ℝ) (s : ℕ) : Integrable (Hs p q u s) drawLaw := bint _ (Hs_meas p q u s) 1 fun w => by
  rw [abs_of_nonneg (Hs_bd p q u s w).1]; exact (Hs_bd p q u s w).2

/-- the origin stays black forever with small probability -/
lemma black_bd (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (n : ℕ) (hn : ∀ k ≥ n, u k = 0) (hn1 : 1 ≤ n) (s : ℕ) :
    ∫ w, Hs p q u s w ∂drawLaw ≤ ∏ k ∈ Finset.Ico 0 n, (1 - retention p q * u k) + ∑ x ∈ Finset.Ico 0 n, Pw p q u s x := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := tht_facts p q hq hqp hp
  set th := tht p q
  have vm : ∀ s, Measurable fun w => ∏ x ∈ Finset.Ico 0 n, vv th (white p q u w s x) := fun s => Finset.measurable_prod _ fun x _ => (Measurable.of_discrete (f := vv th)).comp (white_meas p q u s x)
  have v0 : ∀ s w, 0 ≤ ∏ x ∈ Finset.Ico 0 n, vv th (white p q u w s x) := fun s w => Finset.prod_nonneg fun _ _ => vv_nn h0 _
  have v1 : ∀ s w, ∏ x ∈ Finset.Ico 0 n, vv th (white p q u w s x) ≤ 1 := fun s w => Finset.prod_le_one (fun _ _ => vv_nn h0 _) fun _ _ => vv_le h1.le _
  have mi : ∀ a s, Integrable (fun w => Hs p q u a w * ∏ x ∈ Finset.Ico 0 n, vv th (white p q u w s x)) drawLaw := fun a s =>
    bint _ ((Hs_meas p q u a).mul (vm s)) 1 fun w => by
      rw [abs_of_nonneg (mul_nonneg (Hs_bd p q u a w).1 (v0 s w))]; exact mul_le_one₀ (Hs_bd p q u a w).2 (v0 s w) (v1 s w)
  have mart : ∀ s, ∫ w, Hs p q u s w * ∏ x ∈ Finset.Ico 0 n, vv th (white p q u w s x) ∂drawLaw ≤ ∏ k ∈ Finset.Ico 0 n, (1 - retention p q * u k) := by
    intro s
    induction s with
    | zero =>
      rw [← h5, ← Phi_zero p q th h0 h1.le u hu (Finset.Ico 0 n)]
      exact integral_mono (mi 0 0) (Phi_int p q th h0 h1.le u 0 0 n) fun w => mul_le_of_le_one_left (v0 0 w) (Hs_bd p q u 0 w).2
    | succ s ih =>
      refine le_trans ?_ ih
      have a := step_aux p q th hq hqp hp h0 h1.le h2 u s (Hs p q u s) (Hs_meas p q u s) (fun w => by rw [abs_of_nonneg (Hs_bd p q u s w).1]; exact (Hs_bd p q u s w).2)
        (fun c w w' => by
          unfold Hs; refine Finset.prod_congr rfl fun r hr => ?_
          have hr := Finset.mem_range.1 hr
          congr 2
          refine (white_congr p q u 0 (by simp) _ _ r 0 fun s' k h1 _ _ _ => ?_).1
          have : (s',k) ∉ ({(s+1,c)} : Set (ℕ×ℕ)) := by simp; omega
          simp only [piece, if_neg this]) (Finset.Ico 0 n) ∅ (by simp)
      simp only [Finset.prod_empty, mul_one, Finset.union_empty] at a
      have b : ∫ w, Hs p q u s w * ∏ x ∈ Finset.Ico 0 n, fvv p q th (white p q u w s x) (white p q u w s (x+1)) ∂drawLaw = ∫ w, Hs p q u s w * ∏ x ∈ Finset.Ico 0 n, vv th (white p q u w s x) ∂drawLaw := by
        congr 1; funext w
        obtain ⟨m, rfl⟩ : ∃ m, n = 0+m+1 := ⟨n-1, by omega⟩
        rw [prod_fvv p q th h2 (fun x => white p q u w s x), white_beyond p q u (0+m+1) hn w s (0+m+1) le_rfl]
        cases c : white p q u w s 0
        · rw [Finset.prod_eq_prod_Ico_succ_bot (show 0 < 0+m+1 by omega), c]; simp [vv]
        · have : Hs p q u s w = 0 := Finset.prod_eq_zero (i := s) (Finset.mem_range.2 (Nat.lt_succ_self s)) (by rw [c]; simp [ind])
          rw [this, zero_mul, zero_mul]
      rw [← b, ← a]
      refine integral_mono (mi (s+1) (s+1)) (mi s (s+1)) fun w => mul_le_mul_of_nonneg_right ?_ (v0 (s+1) w)
      unfold Hs; rw [Finset.prod_range_succ _ (s+1)]
      exact mul_le_of_le_one_right (Hs_bd p q u s w).1 (by linarith [(ind_bd (white p q u w (s+1) 0)).1])
  have si : Integrable (fun w => ∑ x ∈ Finset.Ico 0 n, ind (white p q u w s x)) drawLaw := integrable_finsetSum _ fun x _ => ind_int p q u s x
  have e : ∑ x ∈ Finset.Ico 0 n, Pw p q u s x = ∫ w, ∑ x ∈ Finset.Ico 0 n, ind (white p q u w s x) ∂drawLaw := (integral_finsetSum _ fun x _ => ind_int p q u s x).symm
  refine le_trans ?_ (add_le_add (mart s) le_rfl)
  rw [e, ← integral_add (mi s s) si]
  refine integral_mono (Hs_int p q u s) ((mi s s).add si) fun w => ?_
  show Hs p q u s w ≤ Hs p q u s w * ∏ x ∈ Finset.Ico 0 n, vv th (white p q u w s x) + ∑ x ∈ Finset.Ico 0 n, ind (white p q u w s x)
  have H := Hs_bd p q u s w
  by_cases c : ∃ x ∈ Finset.Ico 0 n, white p q u w s x = true
  · obtain ⟨x, hx, hw⟩ := c
    have := Finset.single_le_sum (f := fun x => ind (white p q u w s x)) (fun x _ => (ind_bd _).1) hx
    simp only [hw] at this
    have t1 : ind true = 1 := rfl
    rw [t1] at this
    linarith [mul_nonneg H.1 (v0 s w)]
  · push Not at c
    have : ∏ x ∈ Finset.Ico 0 n, vv th (white p q u w s x) = 1 := Finset.prod_eq_one fun x hx => by
      have := c x hx; rw [Bool.eq_false_iff.2 this]; rfl
    rw [this, mul_one]
    linarith [Finset.sum_nonneg (s := Finset.Ico 0 n) fun x _ => (ind_bd (white p q u w s x)).1]


lemma black_zero (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hs : ¬ Summable u) (S : ℕ) :
    drawLaw.real {w | ∀ r ≥ S, white p q u w r 0 = false} = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := tht_facts p q hq hqp hp
  set B := {w | ∀ r ≥ S, white p q u w r 0 = false} with hB
  have key : ∀ n ≥ 1, drawLaw.real B ≤ Real.exp (-(retention p q * (∑ k ∈ Finset.range n, u k - S))) := by
    intro n hn1
    let u' : ℕ → ℝ := fun k => if S ≤ k ∧ k < n then u k else 0
    have hu' : ∀ i, 0 ≤ u' i ∧ u' i ≤ 1 := fun i => by simp only [u']; split_ifs; exacts [hu i, by simp]
    have hle : ∀ i, u' i ≤ u i := fun i => by simp only [u']; split_ifs; exacts [le_rfl, (hu i).1]
    have hn : ∀ k ≥ n, u' k = 0 := fun k hk => by simp only [u']; rw [if_neg (by omega)]
    have hS : ∀ k < S, u' k = 0 := fun k hk => by simp only [u']; rw [if_neg (by omega)]
    have su : Summable u' := summable_of_ne_finset_zero (s := Finset.range n) fun k hk => hn k (by simpa using hk)
    have a : ∀ s, drawLaw.real B ≤ ∏ k ∈ Finset.Ico 0 n, (1 - retention p q * u' k) + ∑ x ∈ Finset.Ico 0 n, Pw p q u' s x := by
      intro s
      refine le_trans ?_ (black_bd p q hq hqp hp u' hu' n hn hn1 s)
      have m := mul_meas_ge_le_integral_of_nonneg (μ := drawLaw) (Filter.Eventually.of_forall fun w => (Hs_bd p q u' s w).1) (Hs_int p q u' s) 1
      rw [one_mul] at m
      refine le_trans (measureReal_mono fun w hw => ?_) m
      have : Hs p q u' s w = 1 := Finset.prod_eq_one fun r _ => by
        have : white p q u' w r 0 = false := by
          by_cases hr : r < S
          · exact (white_congr p q u' S hS w w r 0 fun _ _ _ _ _ _ => rfl).2 (by omega)
          · by_contra h
            have := white_mono p q u u' hle w r 0 (by simpa using h)
            rw [hw r (not_lt.1 hr)] at this; exact absurd this (by simp)
        rw [this]; simp [ind]
      show (1:ℝ) ≤ Hs p q u' s w
      rw [this]
    have lim : Tendsto (fun s => ∏ k ∈ Finset.Ico 0 n, (1 - retention p q * u' k) + ∑ x ∈ Finset.Ico 0 n, Pw p q u' s x) atTop (𝓝 (∏ k ∈ Finset.Ico 0 n, (1 - retention p q * u' k) + ∑ x ∈ Finset.Ico 0 n, 0)) :=
      tendsto_const_nhds.add (tendsto_finsetSum _ fun x _ => Pw_zero p q hq hqp hp u' hu' su x)
    have b := ge_of_tendsto' lim a
    rw [Finset.sum_const_zero, add_zero] at b
    refine b.trans ?_
    calc _ ≤ ∏ k ∈ Finset.Ico 0 n, Real.exp (-(retention p q * u' k)) :=
          Finset.prod_le_prod (fun k _ => by have := mul_le_one₀ h4 (hu' k).1 (hu' k).2; linarith) fun k _ => Real.one_sub_le_exp_neg _
      _ = Real.exp (-(retention p q * ∑ k ∈ Finset.range n, u' k)) := by rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.range_eq_Ico]
      _ ≤ _ := by
          refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ h3.le))
          have : ∑ k ∈ Finset.range n, u k ≤ ∑ k ∈ Finset.range n, (u' k + if k < S then 1 else 0) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk := Finset.mem_range.1 hk
            simp only [u']; by_cases c : k < S
            · rw [if_neg (by omega), if_pos c]; linarith [(hu k).2]
            · rw [if_pos (by omega), if_neg c]; linarith
          have c2 : ∑ k ∈ Finset.range n, (if k < S then (1:ℝ) else 0) ≤ S := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have : ((Finset.range n).filter (fun s => s < S)).card ≤ (Finset.range S).card := Finset.card_le_card fun x hx => by simp at hx ⊢; omega
            rw [Finset.card_range] at this; exact_mod_cast this
          rw [Finset.sum_add_distrib] at this; linarith
  have T := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => (hu n).1).1 hs
  have T2 : Tendsto (fun n => Real.exp (-(retention p q * (∑ k ∈ Finset.range n, u k - S)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop h3 (tendsto_atTop_add_const_right _ (-(S:ℝ)) T))
  exact le_antisymm (ge_of_tendsto T2 (eventually_atTop.2 ⟨1, key⟩)) measureReal_nonneg

lemma final_color (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hE : Summable (EXs p q u)) :
    ∀ᵐ w ∂drawLaw, ∀ᶠ t in atTop, (white p q u w t 0 = true ↔ ¬ Summable u) := by
  classical
  have ev : ∀ᵐ w ∂drawLaw, (∀ᶠ t in atTop, white p q u w t 0 = true) ∨ (∀ᶠ t in atTop, white p q u w t 0 = false) := by
    filter_upwards [fin_case p q u hE] with w hw
    refine ev_const _ (hw.mono fun t ht h => ?_)
    unfold XX at ht; rw [h] at ht
    cases c : white p q u w (t+1) 0
    · rw [c] at ht; simp [ind] at ht
    · rfl
  by_cases hs : Summable u
  · let f : Draw → ℝ := fun w => if ∀ᶠ t in atTop, white p q u w t 0 = true then 1 else 0
    have lim : ∀ᵐ w ∂drawLaw, Tendsto (fun s => ind (white p q u w s 0)) atTop (𝓝 (f w)) := by
      filter_upwards [ev] with w hw
      rcases hw with h | h
      · simp only [f, if_pos h]
        exact tendsto_const_nhds.congr' (h.mono fun t ht => by dsimp only; rw [ht]; rfl)
      · have : ¬ ∀ᶠ t in atTop, white p q u w t 0 = true := fun h' => by
          obtain ⟨t, a, b⟩ := (h.and h').exists
          rw [a] at b; exact absurd b (by simp)
        simp only [f, if_neg this]
        exact tendsto_const_nhds.congr' (h.mono fun t ht => by dsimp only; rw [ht]; rfl)
    have I := tendsto_integral_of_dominated_convergence (μ := drawLaw) (fun _ => (1:ℝ)) (fun s => (ind_meas p q u s 0).aestronglyMeasurable) (integrable_const _) (fun s => Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (ind_bd _).1]; exact (ind_bd _).2) lim
    have z := tendsto_nhds_unique I (Pw_zero p q hq hqp hp u hu hs 0)
    have fm : AEStronglyMeasurable f drawLaw := aestronglyMeasurable_of_tendsto_ae atTop (fun s => (ind_meas p q u s 0).aestronglyMeasurable) lim
    have f0 : 0 ≤ f := fun w => by simp only [f]; split_ifs <;> simp
    have fi : Integrable f drawLaw := Integrable.of_bound fm 1 (Filter.Eventually.of_forall fun w => by simp only [f]; split_ifs <;> simp)
    have := (integral_eq_zero_iff_of_nonneg f0 fi).1 z
    filter_upwards [this, ev] with w h1 h2
    rcases h2 with h | h
    · simp only [f, if_pos h] at h1; exact absurd h1 (by simp)
    · exact h.mono fun t ht => by rw [ht]; simp [hs]
  · have : ∀ S : ℕ, ∀ᵐ w ∂drawLaw, ¬ ∀ r ≥ S, white p q u w r 0 = false := fun S => by
      have := black_zero p q hq hqp hp u hu hs S
      rw [measureReal_eq_zero_iff] at this
      rw [ae_iff]; simpa using this
    filter_upwards [ae_all_iff.2 this, ev] with w h1 h2
    rcases h2 with h | h
    · exact h.mono fun t ht => by rw [ht]; simp [hs]
    · obtain ⟨T, hT⟩ := eventually_atTop.1 h
      exact absurd hT (h1 T)

lemma partA (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    ∀ᵐ w ∂drawLaw, (Tendsto (changeCount p q u w) atTop atTop ↔ Tendsto (gapSum p q u) atTop atTop) ∧
      (Tendsto (gapSum p q u) atTop atTop → Tendsto (fun t => (changeCount p q u w t : ℝ) / (2 * gapSum p q u t)) atTop (𝓝 1)) ∧
      (¬ Tendsto (gapSum p q u) atTop atTop → ∀ᶠ t in atTop, (white p q u w t 0 = true ↔ ¬ Summable u)) := by
  obtain ⟨K1, hK1, H1⟩ := EN_close p q hq hqp hp
  obtain ⟨K2, hK2, H2⟩ := W_close p q hq hqp hp
  obtain ⟨K3, hK3, H3⟩ := var_bd p q hq hqp hp
  set W := gapSum p q u
  set E : ℕ → ℝ := fun t => ∑ s ∈ Finset.range t, EXs p q u s with hE
  have cl : ∀ t, |E t - W t| ≤ K1 + K2 := fun t => by
    have a := abs_le.1 (H1 u hu t); have b := abs_le.1 (H2 u hu t)
    have e : E t = ∑ s ∈ Finset.range t, ∫ w, XX p q u s w ∂drawLaw := rfl
    rw [e, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have dB : ∀ w t, |ind (white p q u w t 0) - ind (white p q u w 0 0)| ≤ 1 := fun w t => by
    have a := ind_bd (white p q u w t 0); have b := ind_bd (white p q u w 0 0)
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  by_cases hW : Tendsto W atTop atTop
  · have ET : Tendsto E atTop atTop := tendsto_atTop_mono (fun t => by have := (abs_le.1 (cl t)).1; linarith) (tendsto_atTop_add_const_right _ (-(K1+K2)) hW)
    filter_upwards [lln p q u K3 hK3 E hE (fun t => (H3 u hu t).1) (fun t => (H3 u hu t).2) ET] with w hw
    have NT : Tendsto (fun t => NN p q u t w) atTop atTop := by
      refine (hw.pos_mul_atTop one_pos ET).congr' ?_
      filter_upwards [ET.eventually_gt_atTop 0] with t ht
      field_simp
    have small : ∀ (g : ℕ → ℝ) (C : ℝ), (∀ t, |g t| ≤ C) → Tendsto (fun t => g t / E t) atTop (𝓝 0) := by
      intro g C hg
      refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop ET : Tendsto (fun t => C / E t) atTop (𝓝 0))
      filter_upwards [ET.eventually_gt_atTop 0] with t ht
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht]; exact div_le_div_of_nonneg_right (hg t) ht.le
    have CT : Tendsto (fun t => (changeCount p q u w t : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-1:ℝ) (NT.const_mul_atTop (show (0:ℝ) < 2 by norm_num)))
      rw [C_eq]; have := (abs_le.1 (dB w t)).1; linarith
    refine ⟨⟨fun _ => hW, fun _ => tendsto_natCast_atTop_iff.1 CT⟩, fun _ => ?_, fun h => absurd hW h⟩
    have r1 : Tendsto (fun t => (changeCount p q u w t : ℝ) / (2 * E t)) atTop (𝓝 1) := by
      have := hw.add ((small _ 1 (dB w)).div_const 2)
      rw [zero_div, add_zero] at this
      refine this.congr fun t => ?_
      rw [C_eq]; ring
    have r2 : Tendsto (fun t => W t / E t) atTop (𝓝 1) := by
      have := (small (fun t => W t - E t) (K1+K2) (fun t => by rw [abs_sub_comm]; exact cl t)).add_const 1
      rw [zero_add] at this
      refine this.congr' ?_
      filter_upwards [ET.eventually_gt_atTop 0] with t ht
      field_simp; ring
    have := r1.div r2 one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [ET.eventually_gt_atTop 0, hW.eventually_gt_atTop 0] with t ht ht'
    show (changeCount p q u w t : ℝ) / (2 * E t) / (W t / E t) = _
    field_simp
  · have ES : Summable (EXs p q u) := by
      by_contra h
      have := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun s => (EXs_bd p q u s).1).1 h
      exact hW (tendsto_atTop_mono (fun t => by have := (abs_le.1 (cl t)).2; show E t + -(K1+K2) ≤ W t; linarith) (tendsto_atTop_add_const_right _ (-(K1+K2)) this))
    filter_upwards [final_color p q hq hqp hp u hu ES, fin_case p q u ES] with w h1 h2
    refine ⟨⟨fun h => ?_, fun h => absurd h hW⟩, fun h => absurd h hW, fun _ => h1⟩
    exfalso
    obtain ⟨T, hT⟩ := eventually_atTop.1 h2
    have b : ∀ t ≥ T, NN p q u t w = NN p q u T w := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => rfl
      | succ t ht ih => rw [← ih]; unfold NN; rw [Finset.sum_range_succ, hT t ht, add_zero]
    have CT := tendsto_natCast_atTop_iff (R := ℝ).2 h
    obtain ⟨t, h3, h4⟩ := ((CT.eventually_gt_atTop (2 * NN p q u T w + 1)).and (eventually_ge_atTop T)).exists
    rw [C_eq, b t h4] at h3
    have := (abs_le.1 (dB w t)).2; linarith



lemma log_diff_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log y - Real.log x ≤ (y-x)/x := by
  rw [← Real.log_div hy.ne' hx.ne']
  have := Real.log_le_sub_one_of_pos (show 0 < y/x by positivity)
  have e : (y-x)/x = y/x - 1 := by field_simp
  rw [e]; exact this

lemma log_diff_ge {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : (y-x)/y ≤ Real.log y - Real.log x := by
  have := log_diff_le hy hx
  have e : (x-y)/y = -((y-x)/y) := by ring
  linarith

lemma binom_tail (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) (s : ℕ) :
    Bn r (fun a => if d*s < |(a:ℝ) - r*s| then 1 else 0) s ≤ 2 * Real.exp (-(s*d^2/4)) := by
  have one : ∀ x : ℝ, |x| ≤ 1 → Bn r (fun a => Real.exp x^a) s ≤ Real.exp (s*(r*(x+x^2))) := by
    intro x hx
    rw [Bn_pow]
    have a := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hx)).2
    have b : 1 - r + r*Real.exp x ≤ Real.exp (r*(x+x^2)) := by
      have := Real.add_one_le_exp (r*(x+x^2)); nlinarith
    calc _ ≤ (Real.exp (r*(x+x^2)))^s := pow_le_pow_left₀ (by have := Real.exp_pos x; nlinarith) b s
      _ = _ := by rw [← Real.exp_nat_mul]
  have pt : ∀ a : ℕ, (if d*s < |(a:ℝ) - r*s| then (1:ℝ) else 0) ≤ Real.exp (-(d/2*(r*s+d*s))) * Real.exp (d/2)^a + Real.exp (d/2*(r*s-d*s)) * Real.exp (-(d/2))^a := by
    intro a
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    split_ifs with h
    · rcases lt_abs.1 h with h | h
      · have : 1 ≤ Real.exp (-(d/2*(r*s+d*s)) + a*(d/2)) := Real.one_le_exp (by nlinarith)
        linarith [Real.exp_pos (d/2*(r*s-d*s) + a*(-(d/2)))]
      · have : 1 ≤ Real.exp (d/2*(r*s-d*s) + a*(-(d/2))) := Real.one_le_exp (by nlinarith)
        linarith [Real.exp_pos (-(d/2*(r*s+d*s)) + a*(d/2))]
    · positivity
  refine (Bn_mono r h0 h1 _ _ pt s).trans ?_
  rw [Bn_add, Bn_mul, Bn_mul]
  have a := one (d/2) (by rw [abs_of_pos (by linarith)]; linarith)
  have b := one (-(d/2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have q1 : 0 ≤ (1-r)*(s*d^2) := mul_nonneg (by linarith) (by positivity)
  have a' : Real.exp (-(d/2*(r*s+d*s))) * Bn r (fun a => Real.exp (d/2)^a) s ≤ Real.exp (-(s*d^2/4)) := by
    refine (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have b' : Real.exp (d/2*(r*s-d*s)) * Bn r (fun a => Real.exp (-(d/2))^a) s ≤ Real.exp (-(s*d^2/4)) := by
    refine (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  linarith

noncomputable def LL (s : ℕ) : ℝ := Real.log (Real.log (s:ℝ))
noncomputable def TF (α γ : ℝ) (s : ℕ) : ℝ := LL s / s * Real.exp (-(α * LL s + γ * Real.log (LL s)))

lemma L1_top : Tendsto (fun s : ℕ => Real.log (s:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
lemma LL_top : Tendsto LL atTop atTop := Real.tendsto_log_atTop.comp L1_top

lemma TF_cmp (α γ β : ℝ) (s : ℕ) (hs : 0 < (s:ℝ)) (h1 : 0 < Real.log (s:ℝ)) (h2 : 0 < LL s) :
    LL s / s * Real.exp (-(LL s + (1+β) * Real.log (LL s))) = 1/(s * Real.log s * LL s ^ β) := by
  have e1 : Real.exp (LL s) = Real.log s := Real.exp_log h1
  have e2 : Real.exp ((1+β) * Real.log (LL s)) = LL s * LL s^β := by
    rw [add_mul, one_mul, Real.exp_add, Real.exp_log h2, Real.rpow_def_of_pos h2, mul_comm β]
  rw [Real.exp_neg, Real.exp_add, e1, e2]
  have : 0 < LL s^β := by positivity
  field_simp

lemma TF_div (α γ : ℝ) (h : α < 1 ∨ (α = 1 ∧ γ ≤ 2)) : ¬ Summable (TF α γ) := by
  intro hS
  have lo : ∀ᶠ s : ℕ in atTop, α * LL s + γ * Real.log (LL s) ≤ LL s + (1+1) * Real.log (LL s) := by
    rcases h with h | ⟨h, h'⟩
    · have := (Real.isLittleO_log_id_atTop.bound (show 0 < (1-α)/(|γ|+2) by apply div_pos <;> [linarith; positivity]))
      filter_upwards [LL_top.eventually this, LL_top.eventually_ge_atTop 1] with s h1 h2
      have l0 : 0 ≤ Real.log (LL s) := Real.log_nonneg h2
      simp only [id, Real.norm_eq_abs] at h1
      rw [abs_of_nonneg l0, abs_of_nonneg (show 0 ≤ LL s by linarith), div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
      nlinarith [le_abs_self γ, mul_nonneg l0 (sub_nonneg.2 (le_abs_self γ))]
    · filter_upwards [LL_top.eventually_ge_atTop 1] with s h2
      have l0 : 0 ≤ Real.log (LL s) := Real.log_nonneg h2
      rw [h]; nlinarith
  have big : ∀ᶠ s : ℕ in atTop, Real.log (LL (s+1)) - Real.log (LL s) ≤ TF α γ s := by
    filter_upwards [lo, eventually_gt_atTop 0, L1_top.eventually_gt_atTop 0, LL_top.eventually_gt_atTop 0, (tendsto_add_atTop_nat 1).eventually (L1_top.eventually_gt_atTop 0), (tendsto_add_atTop_nat 1).eventually (LL_top.eventually_gt_atTop 0)] with s h1 h2 h3 h4 h5 h6
    have h2' : (0:ℝ) < s := by exact_mod_cast h2
    have a : Real.log ((s+1:ℕ):ℝ) - Real.log s ≤ 1/s := by
      refine (log_diff_le h2' (by positivity)).trans (le_of_eq ?_); push_cast; ring
    have b : LL (s+1) - LL s ≤ 1/s/Real.log s := (log_diff_le h3 h5).trans (div_le_div_of_nonneg_right a h3.le)
    have c : Real.log (LL (s+1)) - Real.log (LL s) ≤ 1/s/Real.log s/LL s := (log_diff_le h4 h6).trans (div_le_div_of_nonneg_right b h4.le)
    refine c.trans ?_
    have t := TF_cmp α γ 1 s h2' h3 h4
    rw [Real.rpow_one] at t
    rw [show 1/(s:ℝ)/Real.log s/LL s = 1/(s * Real.log s * LL s) by field_simp, ← t]
    unfold TF
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h1)) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 big
  have hb : ∀ n, Real.log (LL (N+n)) ≤ Real.log (LL N) + ∑ i ∈ Finset.range n, TF α γ (N+i) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; have := hN (N+n) (by omega); rw [show N+(n+1) = N+n+1 by omega]; linarith
  have hS' : Summable fun i => TF α γ (N+i) := by simpa only [add_comm N] using (summable_nat_add_iff N).2 hS
  have lim := hS'.hasSum.tendsto_sum_nat.const_add (Real.log (LL N))
  have top : Tendsto (fun n => Real.log (LL (N+n))) atTop atTop := by
    have := (Real.tendsto_log_atTop.comp LL_top).comp (tendsto_add_atTop_nat N)
    exact this.congr fun n => by simp [add_comm]
  exact not_tendsto_atTop_of_tendsto_nhds lim (tendsto_atTop_mono hb top)

lemma TF_conv (α γ : ℝ) (h : ¬ (α < 1 ∨ (α = 1 ∧ γ ≤ 2))) : Summable (TF α γ) := by
  obtain ⟨ε, e0, lo⟩ : ∃ ε > 0, ∀ᶠ s : ℕ in atTop, LL s + (1+(1+ε)) * Real.log (LL s) ≤ α * LL s + γ * Real.log (LL s) := by
    push Not at h
    rcases h.1.eq_or_lt with h1 | h1
    · refine ⟨γ-2, by linarith [h.2 h1.symm], Filter.Eventually.of_forall fun s => ?_⟩
      rw [← h1]; apply le_of_eq; ring
    · refine ⟨1, one_pos, ?_⟩
      have := (Real.isLittleO_log_id_atTop.bound (show 0 < (α-1)/(|γ|+3) by apply div_pos <;> [linarith; positivity]))
      filter_upwards [LL_top.eventually this, LL_top.eventually_ge_atTop 1] with s h1 h2
      have l0 : 0 ≤ Real.log (LL s) := Real.log_nonneg h2
      simp only [id, Real.norm_eq_abs] at h1
      rw [abs_of_nonneg l0, abs_of_nonneg (show 0 ≤ LL s by linarith), div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
      nlinarith [neg_abs_le γ, mul_nonneg l0 (show 0 ≤ |γ|+γ by linarith [neg_abs_le γ])]
  have big : ∀ᶠ s : ℕ in atTop, 0 ≤ TF α γ (s+1) ∧ 0 < LL s ∧ TF α γ (s+1) ≤ 1/ε * (LL s^(-ε) - LL (s+1)^(-ε)) := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually lo, eventually_gt_atTop 0, L1_top.eventually_gt_atTop 0, LL_top.eventually_gt_atTop 0, (tendsto_add_atTop_nat 1).eventually (L1_top.eventually_gt_atTop 0), (tendsto_add_atTop_nat 1).eventually (LL_top.eventually_gt_atTop 0)] with s h1 h2 h3 h4 h5 h6
    have h2' : (0:ℝ) < s := by exact_mod_cast h2
    have h2'' : (0:ℝ) < ((s+1:ℕ):ℝ) := by positivity
    have a : 1/((s+1:ℕ):ℝ) ≤ Real.log ((s+1:ℕ):ℝ) - Real.log s := by
      refine (le_of_eq ?_).trans (log_diff_ge h2' h2''); push_cast; ring
    have b : 1/((s+1:ℕ):ℝ)/Real.log ((s+1:ℕ):ℝ) ≤ LL (s+1) - LL s := (div_le_div_of_nonneg_right a h5.le).trans (log_diff_ge h3 h5)
    have c : 1/((s+1:ℕ):ℝ)/Real.log ((s+1:ℕ):ℝ)/LL (s+1) ≤ Real.log (LL (s+1)) - Real.log (LL s) := (div_le_div_of_nonneg_right b h6.le).trans (log_diff_ge h4 h6)
    refine ⟨by unfold TF; positivity, h4, ?_⟩
    have t := TF_cmp α γ (1+ε) (s+1) h2'' h5 h6
    have u1 : TF α γ (s+1) ≤ 1/(((s+1:ℕ):ℝ) * Real.log ((s+1:ℕ):ℝ) * LL (s+1)^(1+ε)) := by
      rw [← t]; unfold TF
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h1)) (by positivity)
    refine u1.trans ?_
    have pw : LL (s+1)^(-ε) * (ε * (Real.log (LL (s+1)) - Real.log (LL s))) ≤ LL s^(-ε) - LL (s+1)^(-ε) := by
      have e1 : LL s^(-ε) = LL (s+1)^(-ε) * Real.exp (ε * (Real.log (LL (s+1)) - Real.log (LL s))) := by
        rw [Real.rpow_def_of_pos h4, Real.rpow_def_of_pos h6, ← Real.exp_add]; congr 1; ring
      rw [e1]
      have := Real.add_one_le_exp (ε * (Real.log (LL (s+1)) - Real.log (LL s)))
      have p0 : 0 < LL (s+1)^(-ε) := by positivity
      nlinarith
    have e3 : 1/(((s+1:ℕ):ℝ) * Real.log ((s+1:ℕ):ℝ) * LL (s+1)^(1+ε)) = LL (s+1)^(-ε) * (1/((s+1:ℕ):ℝ)/Real.log ((s+1:ℕ):ℝ)/LL (s+1)) := by
      rw [Real.rpow_add h6, Real.rpow_one, Real.rpow_neg h6.le]; field_simp
    have p0 : 0 < LL (s+1)^(-ε) := by positivity
    rw [e3]
    calc _ ≤ LL (s+1)^(-ε) * (Real.log (LL (s+1)) - Real.log (LL s)) := mul_le_mul_of_nonneg_left c p0.le
      _ = 1/ε * (LL (s+1)^(-ε) * (ε * (Real.log (LL (s+1)) - Real.log (LL s)))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left pw (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 big
  have : Summable fun i => TF α γ (i+(N+1)) := by
    refine summable_of_sum_range_le (c := 1/ε * LL N^(-ε)) (fun i => by have := (hN (N+i) (by omega)).1; rwa [show N+i+1 = i+(N+1) by omega] at this) fun n => ?_
    have : ∑ i ∈ Finset.range n, TF α γ (i+(N+1)) ≤ 1/ε * (LL N^(-ε) - LL (N+n)^(-ε)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]; have := (hN (N+n) (by omega)).2.2
        rw [show n+(N+1) = N+n+1 by omega, show N+(n+1) = N+n+1 by omega]; linarith
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := (hN (N+n) (by omega)).2.1
    have : 0 < LL (N+n)^(-ε) := by positivity
    linarith
  exact (summable_nat_add_iff (N+1)).1 this



lemma harm (x n : ℕ) (hx : 1 ≤ x) : Real.log ((x+1+n:ℕ):ℝ) - Real.log x - 1/x ≤ ∑ k ∈ Finset.Ioo x (x+1+n), 1/(k:ℝ) ∧
    ∑ k ∈ Finset.Ioo x (x+1+n), 1/(k:ℝ) ≤ Real.log ((x+n:ℕ):ℝ) - Real.log x := by
  have x0 : (0:ℝ) < x := by exact_mod_cast hx
  induction n with
  | zero =>
    have e : Finset.Ioo x (x+1+0) = ∅ := by ext k; simp
    have := log_diff_le x0 (show (0:ℝ) < ((x+1:ℕ):ℝ) by positivity)
    have e2 : (((x+1:ℕ):ℝ) - x)/x = 1/x := by push_cast; ring
    rw [e2] at this
    rw [e]; simp only [Finset.sum_empty, add_zero]; constructor <;> linarith
  | succ n ih =>
    have e : Finset.Ioo x (x+1+(n+1)) = insert (x+1+n) (Finset.Ioo x (x+1+n)) := by ext k; simp; omega
    rw [e, Finset.sum_insert (by simp)]
    have p1 : (0:ℝ) < ((x+1+n:ℕ):ℝ) := by positivity
    have a := log_diff_le p1 (show (0:ℝ) < ((x+1+(n+1):ℕ):ℝ) by positivity)
    have e2 : (((x+1+(n+1):ℕ):ℝ) - ((x+1+n:ℕ):ℝ))/((x+1+n:ℕ):ℝ) = 1/((x+1+n:ℕ):ℝ) := by push_cast; ring
    rw [e2] at a
    have b := log_diff_ge (show (0:ℝ) < ((x+n:ℕ):ℝ) by push_cast; positivity) p1
    have e3 : (((x+1+n:ℕ):ℝ) - ((x+n:ℕ):ℝ))/((x+1+n:ℕ):ℝ) = 1/((x+1+n:ℕ):ℝ) := by push_cast; ring
    rw [e3] at b
    rw [show x+(n+1) = x+1+n by omega]
    constructor <;> linarith [ih.1, ih.2]

lemma log_abs {x y m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) : |Real.log x - Real.log y| ≤ |x-y|/m := by
  have a := log_diff_le (hm.trans_le hx) (hm.trans_le hy)
  have b := log_diff_le (hm.trans_le hy) (hm.trans_le hx)
  have c : (y-x)/x ≤ |x-y|/m := by
    rw [abs_sub_comm]
    calc _ ≤ |y-x|/x := div_le_div_of_nonneg_right (le_abs_self _) (hm.trans_le hx).le
      _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) hm hx
  have d : (x-y)/y ≤ |x-y|/m :=
    calc _ ≤ |x-y|/y := div_le_div_of_nonneg_right (le_abs_self _) (hm.trans_le hy).le
      _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) hm hy
  rw [abs_le]; constructor <;> linarith

noncomputable def AA (a c : ℝ) (s : ℕ) : ℝ := a * LL s + c * Real.log (LL s)

lemma AA_slow (q a c : ℝ) (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) : ∀ᶠ s : ℕ in atTop, ∀ k : ℕ, q/2*s ≤ k → (k:ℝ) ≤ 2*s → |AA a c k - AA a c s| ≤ 1 := by
  set M := 2/q with hM
  have M0 : 0 < M := by positivity
  filter_upwards [L1_top.eventually_ge_atTop (M + M*(a+|c|+1)), LL_top.eventually_ge_atTop 2, eventually_gt_atTop 0] with s h1 h2 h3 k k1 k2
  have s0 : (0:ℝ) < s := by exact_mod_cast h3
  have m0 : 0 < q/2*s := by positivity
  have k0 : (0:ℝ) < k := m0.trans_le k1
  have c0 := abs_nonneg c
  have d1 : |Real.log k - Real.log s| ≤ M := by
    refine (log_abs m0 k1 (by nlinarith)).trans ?_
    rw [div_le_iff₀ m0, show M*(q/2*s) = s by rw [hM]; field_simp]
    rw [abs_le]; constructor <;> linarith
  set D := Real.log s - M with hD
  have D0 : M*(a+|c|+1) ≤ D := by linarith
  have D1 : 0 < D := lt_of_lt_of_le (by positivity) D0
  have d1' := abs_le.1 d1
  have d2 : |LL k - LL s| ≤ M/D := (log_abs D1 (by linarith) (by linarith)).trans (div_le_div_of_nonneg_right d1 D1.le)
  have e : M/D ≤ 1/(a+|c|+1) := by rw [div_le_div_iff₀ D1 (by positivity)]; linarith
  have e' : 1/(a+|c|+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have d2' := abs_le.1 (d2.trans e)
  have d3 : |Real.log (LL k) - Real.log (LL s)| ≤ 1/(a+|c|+1) := by
    refine (log_abs one_pos (by linarith) (by linarith)).trans ?_
    rw [div_one]; exact d2.trans e
  unfold AA
  have e4 : a * LL k + c * Real.log (LL k) - (a * LL s + c * Real.log (LL s)) = a*(LL k - LL s) + c*(Real.log (LL k) - Real.log (LL s)) := by ring
  rw [e4]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ha]
  have f1 := mul_le_mul_of_nonneg_left (d2.trans e) ha.le
  have f2 := mul_le_mul_of_nonneg_left d3 c0
  have f3 : a*(1/(a+|c|+1)) + |c| * (1/(a+|c|+1)) ≤ 1 := by
    rw [← add_mul, mul_one_div, div_le_one (by positivity)]; linarith
  linarith

lemma prod_exp (b : ℕ → ℝ) (S : Finset ℕ) (h0 : ∀ k ∈ S, 0 ≤ b k) (h1 : ∀ k ∈ S, b k ≤ 1/2) :
    Real.exp (-(∑ k ∈ S, (b k + 2*b k^2))) ≤ ∏ k ∈ S, (1 - b k) ∧ ∏ k ∈ S, (1 - b k) ≤ Real.exp (-∑ k ∈ S, b k) := by
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Real.exp_sum, Real.exp_sum]
  constructor
  · refine Finset.prod_le_prod (fun k _ => (Real.exp_pos _).le) fun k hk => ?_
    have a := h0 k hk; have b' := h1 k hk
    have p : 0 < 1 - b k := by linarith
    rw [← Real.le_log_iff_exp_le p]
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos p)
    rw [← sub_nonneg]
    have : 1 - (1 - b k)⁻¹ - -(b k + 2*b k^2) = b k^2*(1-2*b k)/(1 - b k) := by field_simp; ring
    rw [this]; apply div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) p.le
  · exact Finset.prod_le_prod (fun k hk => by linarith [h1 k hk]) fun k _ => Real.one_sub_le_exp_neg _

set_option maxHeartbeats 600000 in
lemma ff_cmp (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (a c : ℝ) (ha : 0 < a) (h : HasLogLogProfile u a c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ x y : ℕ, |(x:ℝ) - q*s| ≤ (s:ℝ)^(-(1/4:ℝ))*s → |(y:ℝ) - p*s| ≤ (s:ℝ)^(-(1/4:ℝ))*s →
      ff (fun k => retention p q * u k) x y ≤ C * TF (a/critical p q) (c/critical p q) s ∧ TF (a/critical p q) (c/critical p q) s ≤ C * ff (fun k => retention p q * u k) x y := by
  obtain ⟨h0, h1, h2, r0, r1, h5⟩ := tht_facts p q hq hqp hp
  obtain ⟨B, hB, hP⟩ := h
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 hP
  set r := retention p q with hr
  set l := Real.log (p/q) with hl
  have l0 : 0 < l := Real.log_pos (by rw [lt_div_iff₀ hq]; linarith)
  have ecr : ∀ z, z/critical p q = z*r*l := fun z => by unfold critical; rw [← hr, ← hl]; field_simp
  have hp0 : 0 < p := by linarith
  set K := B + 1 with hK
  have K0 : 0 < K := by positivity
  set K2 := 1 + K*(l + 6/q) with hK2
  have K20 : 0 < K2 := by positivity
  refine ⟨(6*a/q)*Real.exp K2 + (8/(r*a))*Real.exp (K2+2), by positivity, ?_⟩
  have zt : Tendsto (fun s : ℕ => (s:ℝ)^(1/4:ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have lt4 : ∀ᶠ s : ℕ in atTop, (a+|c|) * Real.log s ≤ (q/6) * (s:ℝ)^(1/4:ℝ) := by
    have := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).bound (show 0 < (q/6)/(a+|c|) by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually this, L1_top.eventually_ge_atTop 0] with s h1 h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2, abs_of_nonneg (show 0 ≤ (s:ℝ)^(1/4:ℝ) by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
    linarith
  have lc : ∀ᶠ s : ℕ in atTop, |c| * Real.log (LL s) ≤ (a/4) * LL s := by
    have := Real.isLittleO_log_id_atTop.bound (show 0 < (a/4)/(|c|+1) by positivity)
    filter_upwards [LL_top.eventually this, LL_top.eventually_ge_atTop 1] with s h1 h2
    have l0 := Real.log_nonneg h2
    simp only [id, Real.norm_eq_abs] at h1
    rw [abs_of_nonneg l0, abs_of_nonneg (show 0 ≤ LL s by linarith), div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
    linarith
  filter_upwards [AA_slow q a c hq (by linarith) ha, lt4, lc, zt.eventually_ge_atTop (2 + K + K2 + l + 4/q + 4/(p-q)), LL_top.eventually_ge_atTop (1 + 4*K/(r*a)),
    eventually_ge_atTop (1 + k0), tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2/q)*(k0+1)), L1_top.eventually_ge_atTop 1] with s g1 g2 g3 g4 g5 g6 g7 g8 x y hx hy
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have s0 : (0:ℝ) < s := by linarith
  set z := (s:ℝ)^(1/4:ℝ) with hz
  have pq : 0 < p - q := by linarith
  have t1 : 0 < 4/q := by positivity
  have t2 : 0 < 4/(p-q) := by positivity
  have z0 : 0 < z := by positivity
  have z4 : z^4 = s := by rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul s0.le]; norm_num
  have ed : (s:ℝ)^(-(1/4:ℝ)) = 1/z := by rw [Real.rpow_neg s0.le, ← hz, one_div]
  clear_value z
  rw [ed] at hx hy
  have dq : 1/z ≤ q/4 := by rw [div_le_div_iff₀ z0 (by norm_num)]; have : 4/q ≤ z := by linarith
                            rw [div_le_iff₀ hq] at this; linarith
  have dp : 1/z ≤ (p-q)/4 := by rw [div_le_div_iff₀ z0 (by norm_num)]; have : 4/(p-q) ≤ z := by linarith
                                rw [div_le_iff₀ pq] at this; linarith
  have dqs := mul_le_mul_of_nonneg_right dq s0.le
  have dps := mul_le_mul_of_nonneg_right dp s0.le
  have hx' := abs_le.1 hx; have hy' := abs_le.1 hy
  have hqs : 0 < q*s := by positivity
  have hpqs : 0 < (p-q)*s := by positivity
  have hps : p*s ≤ s := mul_le_of_le_one_left s0.le hp
  have x1 : q/2*s ≤ x := by linarith [hx'.1]
  have xy : (x:ℝ) < y := by linarith [hx'.2, hy'.1]
  have y2 : (y:ℝ) ≤ 2*s := by linarith [hy'.2]
  have xyn : x < y := by exact_mod_cast xy
  have m0 : 0 < q/2*s := by positivity
  have x0 : (0:ℝ) < x := m0.trans_le x1
  have xk : (k0:ℝ) + 1 ≤ q/2*s := by
    have := mul_le_mul_of_nonneg_left g7 (show 0 ≤ q/2 by positivity)
    have e : q/2*((2/q)*((k0:ℝ)+1)) = k0+1 := by field_simp
    linarith
  set A := r * AA a c s with hA
  set b := fun k => r * u k with hb
  have bk : ∀ k : ℕ, x ≤ k → k ≤ y → (A - K)/k ≤ b k ∧ b k ≤ (A+K)/k := by
    intro k k1 k2
    have k1' : (x:ℝ) ≤ k := by exact_mod_cast k1
    have k2' : (k:ℝ) ≤ y := by exact_mod_cast k2
    have kp : (0:ℝ) < k := by linarith
    have kk : k0 ≤ k := by have : (k0:ℝ) ≤ k := by linarith
                           exact_mod_cast this
    have e1 := abs_le.1 (g1 k (by linarith) (by linarith))
    have e2 := abs_le.1 (hk0 k kk)
    change -B ≤ (k:ℝ) * u k - AA a c k ∧ (k:ℝ) * u k - AA a c k ≤ B at e2
    have e3 : -K ≤ k*u k - AA a c s ∧ k*u k - AA a c s ≤ K := ⟨by linarith [e1.1, e2.1], by linarith [e1.2, e2.2]⟩
    rw [div_le_iff₀ kp, le_div_iff₀ kp]
    simp only [hb, hA]
    have h9 := mul_le_mul_of_nonneg_right r1 K0.le
    constructor <;> linarith [mul_le_mul_of_nonneg_left e3.1 r0.le, mul_le_mul_of_nonneg_left e3.2 r0.le]
  have L2 : 1 ≤ LL s := by have : 0 < 4*K/(r*a) := by positivity
                           linarith
  have lL0 := Real.log_nonneg L2
  have KL : 4*K ≤ r*a*LL s := by
    have : 4*K/(r*a) ≤ LL s := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have cb := abs_le.1 (show |c * Real.log (LL s)| ≤ a/4*LL s by rw [abs_mul, abs_of_nonneg lL0]; exact g3)
  have ra0 : 0 < r*a*LL s := by positivity
  have Alo : r*a*LL s*(3/4) ≤ A := by simp only [hA, AA]; linarith [mul_le_mul_of_nonneg_left cb.1 r0.le]
  have Ahi : A ≤ r*a*LL s*(5/4) := by simp only [hA, AA]; linarith [mul_le_mul_of_nonneg_left cb.2 r0.le]
  have A0 : 0 ≤ A := by linarith
  have Az : A ≤ (q/6)*z := by
    have l1 : LL s ≤ Real.log s := by have := Real.log_le_sub_one_of_pos (show 0 < Real.log (s:ℝ) by linarith); unfold LL; linarith
    have l2 : Real.log (LL s) ≤ Real.log s := by have := Real.log_le_sub_one_of_pos (show 0 < LL s by linarith); linarith
    have : AA a c s ≤ (a+|c|)*Real.log s := by
      unfold AA; linarith [mul_le_mul_of_nonneg_left l1 ha.le, mul_le_mul_of_nonneg_left l2 (abs_nonneg c), mul_nonneg (sub_nonneg.2 (le_abs_self c)) lL0]
    have aa0 : 0 ≤ AA a c s := by by_contra hh; have := mul_neg_of_pos_of_neg r0 (not_le.1 hh); linarith
    calc A ≤ 1 * AA a c s := mul_le_mul_of_nonneg_right r1 aa0
      _ ≤ _ := by linarith
  -- harmonic sum
  obtain ⟨n, hn⟩ : ∃ n, y = x+1+n := ⟨y-x-1, by omega⟩
  have hx1 : 1 ≤ x := by exact_mod_cast (show (0:ℝ) < x from x0)
  have ha1 := harm x n hx1
  rw [← hn] at ha1
  set S := ∑ k ∈ Finset.Ioo x y, 1/(k:ℝ) with hS
  have up2 : S ≤ Real.log y - Real.log x := by
    have : Real.log ((x+n:ℕ):ℝ) ≤ Real.log y := Real.log_le_log (by exact_mod_cast (by omega : 0 < x+n)) (by exact_mod_cast (by omega : x+n ≤ y))
    linarith [ha1.2]
  have w1 := abs_le.1 ((log_abs m0 (show q/2*s ≤ (y:ℝ) by linarith) (show q/2*s ≤ p*s by linarith)).trans (div_le_div_of_nonneg_right hy m0.le))
  have w2 := abs_le.1 ((log_abs m0 x1 (show q/2*s ≤ q*s by linarith)).trans (div_le_div_of_nonneg_right hx m0.le))
  have ew : 1/z*s/(q/2*s) = 2/(q*z) := by field_simp
  rw [ew] at w1 w2
  have el : Real.log (p*s) - Real.log (q*s) = l := by rw [Real.log_mul hp0.ne' s0.ne', Real.log_mul hq.ne' s0.ne', hl, Real.log_div hp0.ne' hq.ne']; ring
  have z2 : 2 ≤ z := by linarith
  have xz : 1/(x:ℝ) ≤ 2/(q*z) := by
    rw [div_le_div_iff₀ x0 (by positivity)]
    have : z ≤ s := by rw [← z4]; exact le_self_pow₀ (by linarith) (by norm_num)
    have := mul_le_mul_of_nonneg_left this hq.le
    linarith
  have S1 : |S - l| ≤ 6/(q*z) := by
    have : 6/(q*z) = 2/(q*z)+2/(q*z)+2/(q*z) := by ring
    rw [abs_le]; constructor <;> linarith [w1.1, w1.2, w2.1, w2.2, ha1.1]
  have S1' := abs_le.1 S1
  have q6 : 6/(q*z) ≤ 6/q := by apply div_le_div_of_nonneg_left (by norm_num) hq; exact le_mul_of_one_le_right hq.le (by linarith)
  have S0 : 0 ≤ S := Finset.sum_nonneg fun k _ => by positivity
  have AS : A*(6/(q*z)) ≤ 1 := by
    calc _ ≤ ((q/6)*z)*(6/(q*z)) := mul_le_mul_of_nonneg_right Az (by positivity)
      _ = 1 := by field_simp
  have KS : K*S ≤ K*(l+6/q) := mul_le_mul_of_nonneg_left (by linarith) K0.le
  set Q := ∑ k ∈ Finset.Ioo x y, b k with hQ
  have Q1 : (A-K)*S ≤ Q := by
    rw [hS, Finset.mul_sum]; refine Finset.sum_le_sum fun k hk => ?_
    have hk := Finset.mem_Ioo.1 hk
    rw [mul_one_div]; exact (bk k hk.1.le hk.2.le).1
  have Q2 : Q ≤ (A+K)*S := by
    rw [hS, Finset.mul_sum]; refine Finset.sum_le_sum fun k hk => ?_
    have hk := Finset.mem_Ioo.1 hk
    rw [mul_one_div]; exact (bk k hk.1.le hk.2.le).2
  have As1 := mul_le_mul_of_nonneg_left S1'.1 A0
  have As2 := mul_le_mul_of_nonneg_left S1'.2 A0
  have Q3 : A*l - K2 ≤ Q := by linarith [Q1, As1, AS, KS]
  have Q4 : Q ≤ A*l + K2 := by linarith [Q2, As2, AS, KS]
  have bnn : ∀ k, 0 ≤ b k := fun k => mul_nonneg r0.le (hu k).1
  have q1 : q ≤ 1 := by linarith
  have bsm : ∀ k ∈ Finset.Ioo x y, b k ≤ 1/z^2 ∧ 1/z^2 ≤ 1/2 := by
    intro k hk
    have hk := Finset.mem_Ioo.1 hk
    have k1' : (x:ℝ) ≤ k := by exact_mod_cast hk.1.le
    have AK : A + K ≤ 2*z := by have := mul_le_mul_of_nonneg_right (show q/6 ≤ 1 by linarith) z0.le; linarith
    refine ⟨((bk k hk.1.le hk.2.le).2).trans ?_, ?_⟩
    · rw [div_le_div_iff₀ (by linarith) (by positivity)]
      have qz : 4 ≤ q*z := by have : 4/q ≤ z := by linarith
                              rw [div_le_iff₀ hq] at this; linarith
      have : q/2*z^4 ≤ k := by rw [z4]; linarith
      calc (A+K)*z^2 ≤ 2*z*z^2 := mul_le_mul_of_nonneg_right AK (by positivity)
        _ = 4*(z^3/2) := by ring
        _ ≤ (q*z)*(z^3/2) := mul_le_mul_of_nonneg_right qz (by positivity)
        _ = q/2*z^4 := by ring
        _ ≤ _ := by linarith
    · rw [div_le_div_iff₀ (by positivity) (by norm_num), sq]; have h9 := mul_self_le_mul_self (show (0:ℝ) ≤ 2 by norm_num) z2; linarith
  have PE := prod_exp b (Finset.Ioo x y) (fun k _ => bnn k) fun k hk => (bsm k hk).1.trans (bsm k hk).2
  have sqs : ∑ k ∈ Finset.Ioo x y, (b k + 2*b k^2) ≤ Q + 2 := by
    have : ∑ k ∈ Finset.Ioo x y, (b k + 2*b k^2) ≤ ∑ k ∈ Finset.Ioo x y, (b k + 2*(1/z^2*b k)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have := mul_le_mul_of_nonneg_right (bsm k hk).1 (bnn k)
      rw [sq (b k)]; linarith
    have e9 : ∑ k ∈ Finset.Ioo x y, (b k + 2*(1/z^2*b k)) = Q + 2*(1/z^2*Q) := by
      rw [Finset.sum_add_distrib, hQ, Finset.mul_sum, Finset.mul_sum]
    rw [e9] at this
    have : 1/z^2*Q ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by positivity), one_mul]
      refine Q4.trans ?_
      have : A*l ≤ z*l := mul_le_mul_of_nonneg_right (by have := mul_le_mul_of_nonneg_right (show q/6 ≤ 1 by linarith) z0.le; linarith) l0.le
      have h8 := mul_le_mul_of_nonneg_left (show l + K2 ≤ z by linarith) z0.le
      have h7 : K2 ≤ z*K2 := le_mul_of_one_le_left K20.le (by linarith)
      rw [sq]; linarith
    linarith
  have eT : TF (a/critical p q) (c/critical p q) s = LL s/s*Real.exp (-(A*l)) := by
    unfold TF; rw [ecr, ecr]; congr 3; simp only [hA, AA]; ring
  have ef : ff b x y = b x * ∏ k ∈ Finset.Ioo x y, (1 - b k) := by unfold ff; rw [if_pos xyn]
  have bx := bk x le_rfl xyn.le
  have LLs : 0 < LL s := by linarith
  have bxu : b x ≤ 6*a/q*(LL s/s) := by
    refine bx.2.trans ?_
    rw [div_le_iff₀ x0]
    calc A + K ≤ 3*a*LL s := by have h9 := mul_le_mul_of_nonneg_right r1 (mul_pos ha LLs).le; linarith [mul_pos ha LLs]
      _ = 6*a/q*(LL s/s)*(q/2*s) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left x1 (by positivity)
  have bxl : LL s/s ≤ 8/(r*a)*b x := by
    have : r*a/8*(LL s/s) ≤ b x := by
      refine le_trans ?_ bx.1
      rw [le_div_iff₀ x0]
      calc r*a/8*(LL s/s)*x ≤ r*a/8*(LL s/s)*(2*s) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = r*a*LL s/4 := by field_simp; ring
        _ ≤ _ := by linarith
    calc LL s/s = 8/(r*a)*(r*a/8*(LL s/s)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  set PP := ∏ k ∈ Finset.Ioo x y, (1 - b k) with hPP
  have P1 : PP ≤ Real.exp K2 * Real.exp (-(A*l)) := by
    refine PE.2.trans ?_; rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have P2 : Real.exp (-(A*l)) ≤ Real.exp (K2+2) * PP := by
    calc _ ≤ Real.exp (K2+2) * Real.exp (-(∑ k ∈ Finset.Ioo x y, (b k + 2*b k^2))) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left PE.1 (Real.exp_pos _).le
  have P0 : 0 ≤ PP := (Real.exp_pos _).le.trans PE.1
  rw [eT, ef]
  constructor
  · calc _ ≤ (6*a/q*(LL s/s))*(Real.exp K2 * Real.exp (-(A*l))) := mul_le_mul bxu P1 P0 (by positivity)
      _ = ((6*a/q)*Real.exp K2)*(LL s/s*Real.exp (-(A*l))) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : 0 ≤ (8/(r*a))*Real.exp (K2+2) := by positivity
        linarith
  · calc _ ≤ (8/(r*a)*b x)*(Real.exp (K2+2) * PP) := mul_le_mul bxl P2 (Real.exp_pos _).le (mul_nonneg (by positivity) (bnn x))
      _ = ((8/(r*a))*Real.exp (K2+2))*(b x*PP) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (bnn x) P0)
        have : 0 ≤ (6*a/q)*Real.exp K2 := by positivity
        linarith


lemma partB (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (a c : ℝ) (ha : 0 < a) (h : HasLogLogProfile u a c) :
    (Tendsto (gapSum p q u) atTop atTop ↔ a < critical p q ∨ (a = critical p q ∧ c ≤ 2 * critical p q)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := tht_facts p q hq hqp hp
  obtain ⟨K2, hK2, H2⟩ := W_close p q hq hqp hp
  obtain ⟨C, hC, HC⟩ := ff_cmp p q hq hqp hp u hu a c ha h
  have hcr : 0 < critical p q := by
    unfold critical
    have : 0 < Real.log (p/q) := Real.log_pos (by rw [lt_div_iff₀ hq]; linarith)
    positivity
  have hb : ∀ k, 0 ≤ retention p q * u k ∧ retention p q * u k ≤ 1 := fun k => ⟨mul_nonneg h3.le (hu k).1, mul_le_one₀ h4 (hu k).1 (hu k).2⟩
  have H := H2 u hu
  set b := fun k => retention p q * u k
  set α := a/critical p q with hα
  set γ := c/critical p q with hγ
  have hp0 : 0 ≤ p := by linarith
  have hq1 : q ≤ 1 := by linarith
  let P : ℕ → ℝ := fun s => GG p q (ff b) s 0 0
  have P0 : ∀ s, 0 ≤ P s := fun s => GG_nn p q hq hqp hp _ (fun x y => (ff_bd b hb x y).1) s 0 0
  let bad : ℕ → ℝ := fun s => 4 * Real.exp (-(s*((s:ℝ)^(-(1/4:ℝ)))^2/4))
  have badlim : ∀ᶠ s : ℕ in atTop, bad s ≤ 1/(s:ℝ)^2 ∧ bad s ≤ 1/2 := by
    have t1 : Tendsto (fun s : ℕ => (s:ℝ)^(1/2:ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have t2 : Tendsto (fun x : ℝ => x^4 * Real.exp (-(1/4)*x)) atTop (𝓝 0) := by
      have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (1/4) (by norm_num)
      refine this.congr fun x => ?_
      show x^(4:ℝ) * Real.exp (-(1/4)*x) = x^4 * Real.exp (-(1/4)*x)
      rw [Real.rpow_ofNat x 4]
    have t3 := (t2.comp t1).eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)
    filter_upwards [t3, eventually_ge_atTop 2] with s h1 h2
    have hs : (2:ℝ) ≤ s := by exact_mod_cast h2
    have hs0 : (0:ℝ) < s := by linarith
    have e1 : (s:ℝ)*((s:ℝ)^(-(1/4:ℝ)))^2/4 = 1/4*(s:ℝ)^(1/2:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
      nth_rewrite 1 [← Real.rpow_one (s:ℝ)]
      rw [← Real.rpow_add hs0]; norm_num; ring
    have e2 : ((s:ℝ)^(1/2:ℝ))^4 = (s:ℝ)^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le, ← Real.rpow_natCast]; norm_num
    simp only [Function.comp] at h1
    rw [e2] at h1
    have b1 : bad s ≤ 1/(s:ℝ)^2 := by
      simp only [bad]; rw [e1, le_div_iff₀ (by positivity), ← neg_mul]; linarith
    refine ⟨b1, b1.trans ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have cmp : ∀ᶠ s : ℕ in atTop, P s ≤ C * TF α γ s + 1/(s:ℝ)^2 ∧ TF α γ s ≤ 2 * C * P s := by
    have small : ∀ᶠ s : ℕ in atTop, 0 ≤ TF α γ s := by
      filter_upwards [LL_top.eventually_gt_atTop 0] with s h; unfold TF; positivity
    filter_upwards [HC, badlim, small, eventually_ge_atTop 1] with s hs hbad ht hs1
    have hs1' : (1:ℝ) ≤ s := by exact_mod_cast hs1
    set d := (s:ℝ)^(-(1/4:ℝ)) with hd
    have d0 : 0 < d := by positivity
    have d1 : d ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1' (by norm_num)
    have tA := binom_tail q hq.le hq1 d d0 d1 s
    have tB := binom_tail p hp0 hp d d0 d1 s
    let i1 : ℕ → ℝ := fun a => if d*s < |(a:ℝ) - q*s| then 1 else 0
    let i2 : ℕ → ℝ := fun a => if d*s < |(a:ℝ) - p*s| then 1 else 0
    have i10 : ∀ a, 0 ≤ i1 a := fun a => by simp only [i1]; split_ifs <;> norm_num
    have i20 : ∀ a, 0 ≤ i2 a := fun a => by simp only [i2]; split_ifs <;> norm_num
    have PE : P s = Bn q (fun a => Bn p (fun b' => ff b a b') s) s := by
      simp only [P]; rw [GG_eq]; simp only [zero_add]
    have up : ∀ x y, ff b x y ≤ C * TF α γ s + (i1 x + i2 y) := by
      intro x y
      have f1 := (ff_bd b hb x y).2
      have : 0 ≤ C * TF α γ s := mul_nonneg hC.le ht
      by_cases c1 : d*s < |(x:ℝ) - q*s|
      · have : i1 x = 1 := if_pos c1
        linarith [i20 y]
      · by_cases c2 : d*s < |(y:ℝ) - p*s|
        · have : i2 y = 1 := if_pos c2
          linarith [i10 x]
        · linarith [(hs x y (not_lt.1 c1) (not_lt.1 c2)).1, i10 x, i20 y]
    have lw : ∀ x y, TF α γ s + (-(TF α γ s)) * (i1 x + i2 y) ≤ C * ff b x y := by
      intro x y
      have f1 := mul_nonneg hC.le (ff_bd b hb x y).1
      by_cases c1 : d*s < |(x:ℝ) - q*s|
      · have : i1 x = 1 := if_pos c1
        rw [this]; nlinarith [mul_nonneg ht (i20 y)]
      · by_cases c2 : d*s < |(y:ℝ) - p*s|
        · have : i2 y = 1 := if_pos c2
          rw [this]; nlinarith [mul_nonneg ht (i10 x)]
        · have := (hs x y (not_lt.1 c1) (not_lt.1 c2)).2
          nlinarith [mul_nonneg ht (i10 x), mul_nonneg ht (i20 y)]
    have S : Bn q (fun x => Bn p (fun y => i1 x + i2 y) s) s ≤ bad s := by
      simp only [Bn_add, Bn_c]
      have : bad s = 2 * Real.exp (-(s*d^2/4)) + 2 * Real.exp (-(s*d^2/4)) := by simp only [bad]; ring
      rw [this]; exact add_le_add tA tB
    constructor
    · have := Bn_mono q hq.le hq1 _ _ (fun x => Bn_mono p hp0 hp _ _ (fun y => up x y) s) s
      rw [← PE] at this
      have e : ∀ x, Bn p (fun y => C * TF α γ s + (i1 x + i2 y)) s = C * TF α γ s + Bn p (fun y => i1 x + i2 y) s := fun x => by rw [Bn_add, Bn_c]
      simp only [e] at this
      rw [Bn_add, Bn_c] at this
      linarith [hbad.1]
    · have := Bn_mono q hq.le hq1 _ _ (fun x => Bn_mono p hp0 hp _ _ (fun y => lw x y) s) s
      have e : ∀ x, Bn p (fun y => TF α γ s + (-(TF α γ s)) * (i1 x + i2 y)) s = TF α γ s + (-(TF α γ s)) * Bn p (fun y => i1 x + i2 y) s := fun x => by rw [Bn_add, Bn_c, Bn_mul]
      simp only [e, Bn_mul] at this
      rw [Bn_add, Bn_c, Bn_mul, ← PE] at this
      have := mul_le_mul_of_nonneg_left (S.trans hbad.2) ht
      linarith
  have sq2 : Summable fun s : ℕ => 1/(s:ℝ)^2 := Real.summable_one_div_nat_pow.2 (by norm_num)
  have T0 : ∀ᶠ s : ℕ in atTop, 0 ≤ TF α γ s := by
    filter_upwards [LL_top.eventually_gt_atTop 0] with s h; unfold TF; positivity
  have eqv : Summable P ↔ Summable (TF α γ) := by
    constructor
    · intro hS
      refine Summable.of_norm_bounded_eventually_nat (hS.mul_left (2*C)) ?_
      filter_upwards [cmp, T0] with s h1 h2
      rw [Real.norm_eq_abs, abs_of_nonneg h2]; exact h1.2
    · intro hS
      refine Summable.of_norm_bounded_eventually_nat ((hS.mul_left C).add sq2) ?_
      filter_upwards [cmp] with s h1
      rw [Real.norm_eq_abs, abs_of_nonneg (P0 s)]; exact h1.1
  have cond : (a < critical p q ∨ (a = critical p q ∧ c ≤ 2 * critical p q)) ↔ (α < 1 ∨ (α = 1 ∧ γ ≤ 2)) := by
    rw [hα, hγ, div_lt_one hcr, div_eq_one_iff_eq hcr.ne', div_le_iff₀ hcr]
  rw [cond]
  have W1 : Tendsto (gapSum p q u) atTop atTop ↔ ¬ Summable P := by
    rw [not_summable_iff_tendsto_nat_atTop_of_nonneg P0]
    constructor
    · intro hT
      have : Tendsto (fun t => q * ∑ s ∈ Finset.range t, P s) atTop atTop :=
        tendsto_atTop_mono (fun t => by have := (abs_le.1 (H t)).2; show gapSum p q u t + -K2 ≤ q * Sm p q (ff b) t 0 0; linarith) (tendsto_atTop_add_const_right _ (-K2) hT)
      exact (tendsto_const_mul_atTop_of_pos hq).1 this
    · intro hT
      exact tendsto_atTop_mono (fun t => by have := (abs_le.1 (H t)).1; show q * Sm p q (ff b) t 0 0 + -K2 ≤ gapSum p q u t; linarith) (tendsto_atTop_add_const_right _ (-K2) (hT.const_mul_atTop hq))
  rw [W1, eqv]
  constructor
  · intro h; by_contra h'; exact h (TF_conv α γ h')
  · exact TF_div α γ

end Prove2MeErdosNeyRandomIntervals.Proof_crossings_at_zero

open Prove2MeErdosNeyRandomIntervals.Proof_crossings_at_zero

theorem Prove2MeErdosNeyRandomIntervals.crossings_at_zero
    (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1)
    (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    let W := gapSum p q u
    let A := critical p q
    (∀ᵐ ω ∂drawLaw,
      let C := changeCount p q u ω
      (Tendsto C atTop atTop ↔ Tendsto W atTop atTop) ∧
      (Tendsto W atTop atTop →
        Tendsto (fun t => (C t : ℝ) / (2 * W t)) atTop (𝓝 1)) ∧
      (¬ Tendsto W atTop atTop →
        ∀ᶠ t in atTop, (white p q u ω t 0 = true ↔ ¬ Summable u))) ∧
    (∀ a c : ℝ, 0 < a → HasLogLogProfile u a c →
      (Tendsto W atTop atTop ↔ a < A ∨ (a = A ∧ c ≤ 2 * A))) := by
  exact ⟨partA p q hq hqp hp u hu, fun a c ha h => partB p q hq hqp hp u hu a c ha h⟩
