import Conjectures.RelayInitialSlope.TwoAuxRate
import Conjectures.RelayInitialSlope.Coupling

/-!
# The exponential converse with both relay auxiliaries
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {X A Y Z : Type*} [Fintype X] [Fintype A] [Fintype Y] [Fintype Z] {n M : ℕ}
  {K : X → A → Y × Z → ℝ}

/-- The difference of two letters after numbering the alphabet. -/
noncomputable def diff {S : Type*} [Fintype S] [Nonempty S] (v : S × S) : Fin (Fintype.card S) :=
  haveI : NeZero (Fintype.card S) := ⟨Fintype.card_ne_zero⟩
  Fintype.equivFin S v.1 - Fintype.equivFin S v.2

lemma diff_eq_zero {S : Type*} [Fintype S] [Nonempty S] [NeZero (Fintype.card S)] (v : S × S) :
    diff v = 0 ↔ v.1 = v.2 := by
  unfold diff
  rw [sub_eq_zero, (Fintype.equivFin S).injective.eq_iff]

/-- Recovers the first letter from the difference and the second letter. -/
noncomputable def undiff {S : Type*} [Fintype S] [Nonempty S] (v : Fin (Fintype.card S) × S) : S :=
  haveI : NeZero (Fintype.card S) := ⟨Fintype.card_ne_zero⟩
  (Fintype.equivFin S).symm (v.1 + Fintype.equivFin S v.2)

lemma undiff_diff {S : Type*} [Fintype S] [Nonempty S] (v : S × S) :
    undiff (diff v, v.2) = v.1 := by simp [undiff, diff]

/-- The entropy of the differences of two sequences. -/
lemma H_diff_le {Ω S : Type*} [Fintype Ω] [Fintype S] [Nonempty S] {Q : Ω → ℝ} (hQ : IsLaw Q)
    (hn : 0 < n) (F : Fin n → Ω → S × S) {t : ℝ}
    (ht : (∑ i, ∑ ω, Q ω * (if (F i ω).1 ≠ (F i ω).2 then 1 else 0)) / n ≤ t) :
    H Q (all fun i ω => diff (F i ω)) / n ≤ fmax (Fintype.card S) t := by
  have : NeZero (Fintype.card S) := ⟨Fintype.card_ne_zero⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀' hn']
  refine (block_le_H hQ hn _).trans (mul_le_mul_of_nonneg_left ?_ hn'.le)
  refine H_le_fmax (timed_isLaw hQ hn) _ (le_trans (le_of_eq ?_) ht)
  rw [sum_timed]
  simp only [at_, ne_eq, diff_eq_zero]

namespace RelayCode

/-- Outcomes of the repaired experiment. -/
abbrev Rep (Y Z : Type*) (n M : ℕ) := ((Fin M) × (Fin n → Z × Z)) × (Fin n → Y × Y)

variable (c : RelayCode X A Y Z n M 1) (K)

/-- The relay kernel of the repaired experiment. -/
noncomputable def qZ (i : Fin n) (m : Fin M) (s : Fin n → Z) : Z → ℝ := KZ K (c.enc m i) (c.act i s)

/-- The destination kernel for original relay observations. -/
noncomputable def qY₀ (i : Fin n) (b : (Fin n → Z) × Fin M) (_ : Fin n → Y) : Y → ℝ :=
  KY K (c.enc b.2 i) (c.act i b.1) (b.1 i)

/-- The destination kernel for the barred relay observations. -/
noncomputable def qY (i : Fin n) (b : Fin M × (Fin n → Z × Z)) (_ : Fin n → Y) : Y → ℝ :=
  KY K (c.enc b.1 i) (c.act i fun j => (b.2 j).1) (b.2 i).2

variable [Nonempty Y] [Nonempty Z]

/-- The coupled relay observations. -/
noncomputable def repZ : Fin M × (Fin n → Z × Z) → ℝ :=
  coupled (c.tilt K) msg Zs (push (c.tilt K) msg) id (c.qZ K)

/-- The repaired experiment. -/
noncomputable def rep : Rep Y Z n M → ℝ :=
  coupled (c.tilt K) (all Zs ⋈ msg) Ys (c.repZ K) (fun b => (fun j => (b.2 j).1, b.1)) (c.qY K)

variable {c K}

lemma act_causal {ℓ : ℕ} {c : RelayCode X A Y Z n M ℓ} (i : Fin n) : Causal i (c.act i) := fun s s' h => by
  unfold act; congr 1; funext j; exact h j.1 j.2

lemma qZ_causal (i : Fin n) (m : Fin M) : Causal i (c.qZ K i m) := fun s s' h => by
  unfold qZ; rw [act_causal i s s' h]

variable (hK : IsRelayChannel K) (hs : 0 < c.success K)
include hK hs

lemma repZ_isLaw : IsLaw (c.repZ K) :=
  coupled_isLaw (tilt_isLaw hK hs) (push_isLaw (tilt_isLaw hK hs) _) qZ_causal
    fun _ _ _ => KZ_isLaw hK _ _

lemma repZ_marginal : push (c.repZ K) (fun b => (fun j => (b.2 j).1, b.1)) =
    push (c.tilt K) (all Zs ⋈ msg) := by
  have h := coupled_marginal (c₀ := msg) (F := Zs) (W := push (c.tilt K) msg) (G := id)
    (q := c.qZ K) (tilt_isLaw hK hs) qZ_causal (fun _ _ _ => KZ_isLaw hK _ _)
    (push_comp _ _ _)
  have h1 := congrArg (fun P => push P Prod.swap) h
  simp only [push_comp] at h1
  exact h1

lemma rep_isLaw : IsLaw (c.rep K) :=
  coupled_isLaw (tilt_isLaw hK hs) (repZ_isLaw hK hs) (fun _ _ _ _ _ => rfl)
    fun _ _ _ => KY_isLaw hK _ _ _

lemma rep_fst : push (c.rep K) Prod.fst = c.repZ K :=
  coupled_fst (tilt_isLaw hK hs) (fun _ _ _ _ _ => rfl) fun _ _ _ => KY_isLaw hK _ _ _

lemma rep_marginal : push (c.rep K) (fun v => ((fun j => (v.1.2 j).1, v.1.1), fun j => (v.2 j).1)) =
    push (c.tilt K) ((all Zs ⋈ msg) ⋈ all Ys) :=
  coupled_marginal (tilt_isLaw hK hs) (fun _ _ _ _ _ => rfl) (fun _ _ _ => KY_isLaw hK _ _ _)
    (repZ_marginal hK hs)

/-- Entropies of the original variables are unchanged. -/
lemma rep_H {α : Type*} (f : Fin M × (Fin n → Y) × (Fin n → Z) → α) :
    H (c.rep K) (fun v => f (v.1.1, fun j => (v.2 j).1, fun j => (v.1.2 j).1)) = H (c.tilt K) f := by
  have h := congrArg (fun P => H P fun w : ((Fin n → Z) × Fin M) × (Fin n → Y) =>
    f (w.1.2, w.2, w.1.1)) (rep_marginal hK hs)
  simp only [H_push] at h
  exact h

lemma tiltZ_pos (i : Fin n) (ω) (h : 0 < c.tilt K ω) :
    0 < c.qZ K i (msg ω) (all Zs ω) (Zs i ω) := by
  have := factor_pos hK (tilt_pos hs h) i
  rw [K_eq_mul hK] at this
  exact pos_of_mul_pos_left this ((KY_isLaw hK _ _ _).nonneg _)

lemma tiltY_pos (i : Fin n) (ω) (h : 0 < c.tilt K ω) :
    0 < c.qY₀ K i ((all Zs ⋈ msg) ω) (all Ys ω) (Ys i ω) := by
  have := factor_pos hK (tilt_pos hs h) i
  rw [K_eq_mul hK] at this
  exact pos_of_mul_pos_right this ((KZ_isLaw hK _ _).nonneg _)

/-- The repaired experiment satisfies all requirements. -/
lemma rep_repaired : Repaired K (c.rep K) (fun v => v.1.1) (fun i v => c.enc v.1.1 i)
    (fun i v => c.act i fun j => (v.1.2 j).1) (fun i v => (v.1.2 i).1) (fun i v => (v.1.2 i).2)
    (fun i v => (v.2 i).2) (all fun i v => diff (v.1.2 i)) where
  law := rep_isLaw hK hs
  input i _ _ h := congrArg (fun m => c.enc m i) h
  relay i ω ω' h := act_causal i _ _ fun j hj => pre_eq.1 h j hj
  posZ i ω h := by
    have h1 : 0 < c.repZ K ω.1 := by
      rw [← rep_fst hK hs]
      have := mass_pos (rep_isLaw hK hs) Prod.fst h
      rwa [mass_eq_push] at this
    exact coupled_pos (tilt_isLaw hK hs) qZ_causal (fun _ _ _ => KZ_isLaw hK _ _) h1 i
  posY i ω h := coupled_pos (tilt_isLaw hK hs) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ => KY_isLaw hK _ _ _) h i
  lawZ i := by
    have h := coupled_Hc (c₀ := msg) (F := Zs) (G := id) (q := c.qZ K) (tilt_isLaw hK hs) qZ_causal
      (fun _ _ _ => KZ_isLaw hK _ _) (push_isLaw (tilt_isLaw hK hs) msg) i
      (pre i.val (fun i v => (v.2 i).1) ⋈ pre i.val (fun i v => (v.2 i).2) ⋈ Prod.fst)
      (fun m s s' h => by
        simp only [pr_apply, Prod.mk.injEq, and_true]
        exact ⟨pre_eq.2 fun j hj => by simp only; rw [h j hj],
          pre_eq.2 fun j hj => by simp only; rw [h j hj]⟩)
      (fun v v' h => by
        simp only [pr_apply, Prod.mk.injEq] at h
        rw [h.2.2, qZ_causal i v'.1 _ _ fun j hj => pre_eq.1 h.1 j hj])
    have h1 := Hc_lift (rep_fst hK hs) (fun v => (v.2 i).2)
      (pre i.val (fun i v => (v.2 i).1) ⋈ pre i.val (fun i v => (v.2 i).2) ⋈ Prod.fst)
    have h2 := sum_push (c.rep K) Prod.fst fun v =>
      Real.logb 2 (c.qZ K i v.1 (fun j => (v.2 j).1) (v.2 i).2)
    rw [rep_fst hK hs] at h2
    exact ((h1.trans h).trans (congrArg Neg.neg h2)).ge
  lawY i := by
    have h := coupled_Hc (c₀ := all Zs ⋈ msg) (F := Ys)
      (G := fun b : Fin M × (Fin n → Z × Z) => (fun j => (b.2 j).1, b.1)) (q := c.qY K)
      (tilt_isLaw hK hs) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ => KY_isLaw hK _ _ _) (repZ_isLaw hK hs) i
      (pre i.val (fun i v => (v.2 i).2) ⋈ all (fun i v => (v.1.2 i).1) ⋈
        all (fun i v => (v.1.2 i).2) ⋈ fun v => v.1.1)
      (fun m s s' h => by
        simp only [pr_apply, Prod.mk.injEq, and_true]
        exact ⟨pre_eq.2 fun j hj => by simp only; rw [h j hj], rfl, rfl⟩)
      (fun v v' h => by
        simp only [pr_apply, Prod.mk.injEq] at h
        have h1 : (fun j => (v.1.2 j).1) = fun j => (v'.1.2 j).1 := h.2.1
        have h2 : (v.1.2 i).2 = (v'.1.2 i).2 := all_eq.1 h.2.2.1 i
        unfold qY; rw [h.2.2.2, h1, h2])
    exact h.ge
  corr ω ω' h h' := all_eq.2 fun i => by
    exact congrArg diff (Prod.ext (all_eq.1 h i) (all_eq.1 h' i))
  recover i ω ω' h h' := pre_eq.2 fun j hj => by
    have h1 : diff (ω.1.2 j) = diff (ω'.1.2 j) := all_eq.1 h j
    have h2 : (ω.1.2 j).2 = (ω'.1.2 j).2 := pre_eq.1 h' j hj
    change (ω.1.2 j).1 = (ω'.1.2 j).1
    rw [← undiff_diff (ω.1.2 j), ← undiff_diff (ω'.1.2 j), h1, h2]

/-- The relay divergence and the destination divergence. -/
lemma tilt_split (hM : 0 < M) : -Real.logb 2 (c.success K) = Real.logb 2 M - H (c.tilt K) msg +
    ∑ i, gap (c.tilt K) msg Zs (c.qZ K) i +
    ∑ i, gap (c.tilt K) (all Zs ⋈ msg) Ys (c.qY₀ K) i := by
  rw [tilt_entropy hK hs hM]
  have hp := tilt_isLaw hK hs
  have e1 : H (c.tilt K) (msg ⋈ all Zs ⋈ all Ys) =
      H (c.tilt K) msg + Hc (c.tilt K) (all Zs) msg + Hc (c.tilt K) (all Ys) (all Zs ⋈ msg) := by
    unfold Hc
    have : H (c.tilt K) (msg ⋈ all Zs ⋈ all Ys) = H (c.tilt K) (all Ys ⋈ all Zs ⋈ msg) := by hc
    rw [this]; ring
  have e2 : ∀ i, ∑ ω, c.tilt K ω * Real.logb 2 (K (c.Xs i ω) (c.As i ω) (Ys i ω, Zs i ω)) =
      ∑ ω, c.tilt K ω * Real.logb 2 (c.qZ K i (msg ω) (all Zs ω) (Zs i ω)) +
      ∑ ω, c.tilt K ω * Real.logb 2 (c.qY₀ K i ((all Zs ⋈ msg) ω) (all Ys ω) (Ys i ω)) := fun i => by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hp.nonneg ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · have h1 := tiltZ_pos hK hs i ω h0
      have h2 := tiltY_pos hK hs i ω h0
      rw [← mul_add, ← Real.logb_mul h1.ne' h2.ne', K_eq_mul hK]; rfl
  simp only [e2, gap]
  rw [e1, chain_pre, chain_pre, sum_sub_distrib, sum_sub_distrib, sum_add_distrib,
    sum_neg_distrib, sum_neg_distrib]
  ring

/-- **The exponential converse with both relay auxiliaries**, inequality (2). -/
theorem rate_le_twoAux (hn : 0 < n) (hM : 0 < M) {e : ℝ}
    (he : e = -Real.logb 2 (c.success K) / n) :
    Real.logb 2 M / n ≤ twoAux K + e + 2 * fmax (Fintype.card Z) (√(e * Real.log 2 / 2)) +
      fmax (Fintype.card Y) (√(e * Real.log 2)) := by
  have hp := tilt_isLaw hK hs
  have hQ := rep_isLaw hK hs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨z0, z1⟩ := tv_avg (c₀ := msg) (F := Zs) hp hn (fun i m => qZ_causal (c := c) (K := K) i m)
    (fun _ _ _ => KZ_isLaw hK _ _) (tiltZ_pos hK hs)
  obtain ⟨y0, y1⟩ := tv_avg (c₀ := all Zs ⋈ msg) (F := Ys) (q₀ := c.qY₀ K) hp hn
    (fun i b _ _ _ => rfl) (fun _ _ _ => KY_isLaw hK _ _ _) (tiltY_pos hK hs)
  have split := tilt_split hK hs hM
  set gZ := ∑ i, gap (c.tilt K) msg Zs (c.qZ K) i
  set gY := ∑ i, gap (c.tilt K) (all Zs ⋈ msg) Ys (c.qY₀ K) i
  have hmsg : H (c.tilt K) msg ≤ Real.logb 2 M := by
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    simpa using H_le_card hp (msg (Y := Y) (Z := Z) (n := n) (M := M))
  have hne : n * e = -Real.logb 2 (c.success K) := by rw [he]; exact mul_div_cancel₀ _ hn'.ne'
  have hge : gZ / n + gY / n ≤ e := by
    rw [← add_div, div_le_iff₀' hn', hne]; linarith
  have bz : 0 ≤ gZ / n := div_nonneg z0 hn'.le
  have yz : 0 ≤ gY / n := div_nonneg y0 hn'.le
  -- mismatch of the relay letters
  have mZ : (∑ i, ∑ v, c.rep K v * (if (v.1.2 i).1 ≠ (v.1.2 i).2 then 1 else 0)) / n ≤
      √(gZ / n * Real.log 2 / 2) := by
    refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) hn'.le) z1
    have h1 := coupled_ne (c₀ := msg) (F := Zs) (G := id) (q := c.qZ K) hp qZ_causal
      (fun _ _ _ => KZ_isLaw hK _ _) (push_isLaw hp msg) i
    have h2 := sum_push (c.rep K) Prod.fst fun v => if (v.2 i).1 ≠ (v.2 i).2 then (1 : ℝ) else 0
    rw [rep_fst hK hs] at h2
    refine (h2.symm.trans_le h1).trans_eq ?_
    have h3 := sum_push (c.repZ K) (fun b => (fun j => (b.2 j).1, b.1)) fun w =>
      tv (next (c.tilt K) msg Zs i w.2 w.1) (c.qZ K i w.2 w.1)
    rw [repZ_marginal hK hs, sum_push] at h3
    exact h3.symm
  -- mismatch of the destination letters
  have mY : (∑ i, ∑ v, c.rep K v * (if (v.2 i).1 ≠ (v.2 i).2 then 1 else 0)) / n ≤
      √(gZ / n * Real.log 2 / 2) + √(gY / n * Real.log 2 / 2) := by
    refine le_trans ?_ (add_le_add mZ y1)
    rw [← add_div, ← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) hn'.le
    have h1 := coupled_ne (c₀ := all Zs ⋈ msg) (F := Ys)
      (G := fun b : Fin M × (Fin n → Z × Z) => (fun j => (b.2 j).1, b.1)) (q := c.qY K)
      hp (fun _ _ _ _ _ => rfl) (fun _ _ _ => KY_isLaw hK _ _ _) (repZ_isLaw hK hs) i
    refine h1.trans ?_
    have h3 := sum_push (c.rep K) (fun v => ((fun j => (v.1.2 j).1, v.1.1), fun j => (v.2 j).1))
      fun w => tv (next (c.tilt K) (all Zs ⋈ msg) Ys i w.1 w.2) (c.qY₀ K i w.1 w.2)
    rw [rep_marginal hK hs, sum_push] at h3
    rw [show ∑ ω, c.tilt K ω * tv (next (c.tilt K) (all Zs ⋈ msg) Ys i ((all Zs ⋈ msg) ω) (all Ys ω))
      (c.qY₀ K i ((all Zs ⋈ msg) ω) (all Ys ω)) = _ from h3, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hQ.nonneg v)
    have n1 := next_isLaw (c₀ := all Zs ⋈ msg) (F := Ys) hp i (fun j => (v.1.2 j).1, v.1.1)
      fun j => (v.2 j).1
    by_cases h : (v.1.2 i).1 = (v.1.2 i).2
    · simp only [h, ne_eq, not_true_eq_false, ite_false, zero_add]
      unfold qY qY₀
      simp only [h]; rfl
    · simp only [h, ne_eq, not_false_eq_true, ite_true]
      have t1 := tv_le_one n1 (KY_isLaw hK (c.enc v.1.1 i) (c.act i fun j => (v.1.2 j).1)
        (v.1.2 i).2)
      have t2 := tv_nonneg n1 (KY_isLaw hK (c.enc v.1.1 i) (c.act i fun j => (v.1.2 j).1)
        (v.1.2 i).1)
      exact t1.trans (le_add_of_nonneg_right t2)
  have eZ := H_diff_le hQ hn (fun i v => v.1.2 i) mZ
  have eY := H_diff_le hQ hn (fun i v => v.2 i) mY
  have fZ := fmax_mono (Fintype.card Z) (Real.sqrt_nonneg (gZ / n * Real.log 2 / 2))
    (Real.sqrt_le_sqrt (show gZ / n * Real.log 2 / 2 ≤ e * Real.log 2 / 2 by nlinarith))
  have fY := fmax_mono (Fintype.card Y) (add_nonneg (Real.sqrt_nonneg (gZ / n * Real.log 2 / 2))
    (Real.sqrt_nonneg (gY / n * Real.log 2 / 2))) (t := √(e * Real.log 2)) (by
      refine Real.le_sqrt_of_sq_le ?_
      have a1 := Real.sq_sqrt (show 0 ≤ gZ / n * Real.log 2 / 2 by positivity)
      have a2 := Real.sq_sqrt (show 0 ≤ gY / n * Real.log 2 / 2 by positivity)
      nlinarith [sq_nonneg (√(gZ / n * Real.log 2 / 2) - √(gY / n * Real.log 2 / 2))])
  -- the message after the repair
  have hm : H (c.tilt K) msg - H (c.rep K) (all fun i v => diff (v.2 i)) ≤
      MI (c.rep K) (fun v => v.1.1) (all fun i v => (v.2 i).2) := by
    have h1 : H (c.rep K) (fun v => v.1.1) = H (c.tilt K) msg := rep_H hK hs msg
    have h2 := H_of_dec hQ (fun v => v.1.1)
      (all (fun i v => diff (v.2 i)) ⋈ all fun i v => (v.2 i).2)
      (fun w => c.dec (fun j => undiff (w.1 j, w.2 j)) 0) fun v hv => by
        have h3 : 0 < push (c.tilt K) ((all Zs ⋈ msg) ⋈ all Ys)
            ((fun j => (v.1.2 j).1, v.1.1), fun j => (v.2 j).1) := by
          rw [← rep_marginal hK hs]
          exact mass_pos hQ (fun v => ((fun j => (v.1.2 j).1, v.1.1), fun j => (v.2 j).1)) hv
        obtain ⟨ω, -, h4⟩ := exists_ne_zero_of_sum_ne_zero h3.ne'
        have h5 : ((all Zs ⋈ msg) ⋈ all Ys) ω =
            ((fun j => (v.1.2 j).1, v.1.1), fun j => (v.2 j).1) := by
          by_contra h; exact h4 (ite_eq_right h)
        rw [ite_eq_left h5] at h4
        have h6 := tilt_ok ((hp.nonneg _).lt_of_ne h4.symm)
        simp only [pr_apply, Prod.mk.injEq] at h5
        have h7 : ω.1 = v.1.1 := h5.1.2
        have h8 : ω.2.1 = fun j => (v.2 j).1 := h5.2
        unfold Ok at h6
        rw [h7, h8, Subsingleton.elim (c.index ω.2.2) 0] at h6
        rw [← h6]
        congr 1
        funext j
        exact undiff_diff (v.2 j)
    have h3 := Hc_le_H hQ (all fun i v => diff (v.2 i)) (all fun i v => (v.2 i).2)
    have h4 : H (c.rep K) ((fun v => v.1.1) ⋈ all fun i v => (v.2 i).2) ≤
        H (c.rep K) ((fun v => v.1.1) ⋈ all (fun i v => diff (v.2 i)) ⋈
          all fun i v => (v.2 i).2) := H_mono hQ fun _ _ h => by
      simp only [pr_apply, Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.2⟩
    unfold Hc at h3
    unfold MI
    rw [h1]; linarith
  have R := (rep_repaired hK hs).rate_le hK hn
    (s := (H (c.tilt K) msg - H (c.rep K) (all fun i v => diff (v.2 i))) / n)
    (by rw [mul_div_cancel₀ _ hn'.ne']; exact hm)
  have fin : Real.logb 2 M / n = e - gZ / n - gY / n + H (c.tilt K) msg / n := by
    rw [he]; field_simp; linarith
  rw [sub_div] at R
  rw [fin]
  linarith

end RelayCode

/-- The loss in the converse as a function of the exponent `e` of the success probability. -/
noncomputable def loss (kY kZ : ℕ) (e : ℝ) : ℝ :=
  e + 2 * fmax kZ (√(e * Real.log 2 / 2)) + fmax kY (√(e * Real.log 2))

lemma continuous_fmax (k : ℕ) : Continuous (fmax k) := by
  unfold fmax
  split_ifs
  · exact continuous_const
  · exact (Real.qaryEntropy_continuous.comp (by fun_prop)).div_const _

lemma fmax_zero (k : ℕ) : fmax k 0 = 0 := by
  unfold fmax
  split_ifs with h
  · rfl
  · have : 0 ≤ 1 - 1 / (k : ℝ) := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    rw [min_eq_left this]; simp

lemma loss_mono (kY kZ : ℕ) {e e' : ℝ} (h : e ≤ e') : loss kY kZ e ≤ loss kY kZ e' := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold loss
  have h1 := fmax_mono kZ (Real.sqrt_nonneg (e * Real.log 2 / 2)) (Real.sqrt_le_sqrt
    (show e * Real.log 2 / 2 ≤ e' * Real.log 2 / 2 by nlinarith))
  have h2 := fmax_mono kY (Real.sqrt_nonneg (e * Real.log 2)) (Real.sqrt_le_sqrt
    (show e * Real.log 2 ≤ e' * Real.log 2 by nlinarith))
  linarith

lemma exists_loss_lt (kY kZ : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ ε, 0 < ε ∧ loss kY kZ ε < δ := by
  have hc : Continuous (loss kY kZ) := by
    unfold loss
    have h1 := (continuous_fmax kZ).comp (Real.continuous_sqrt.comp
      (show Continuous fun e : ℝ => e * Real.log 2 / 2 by fun_prop))
    have h2 := (continuous_fmax kY).comp (Real.continuous_sqrt.comp
      (show Continuous fun e : ℝ => e * Real.log 2 by fun_prop))
    exact (continuous_id.add (continuous_const.mul h1)).add h2
  have h0 : loss kY kZ 0 = 0 := by simp [loss, fmax_zero]
  have h := (hc.tendsto 0).eventually (gt_mem_nhds (show loss kY kZ 0 < δ by rwa [h0]))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨r / 2, by positivity, h ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith

namespace RelayCode

/-- The message and the observations have a probability law. -/
lemma joint_isLaw {ℓ : ℕ} [Nonempty Y] [Nonempty Z] (hK : IsRelayChannel K)
    (c : RelayCode X A Y Z n M ℓ) (hM : 0 < M) : IsLaw (c.joint K) where
  nonneg := joint_nonneg hK
  sum_one := by
    rw [Fintype.sum_prod_type]
    have h : ∀ m, ∑ v, c.joint K (m, v) = (M : ℝ)⁻¹ := fun m => by
      rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Y) fun _ => Z).sum_comp]
      simp only [joint, ← mul_sum]
      have h1 := (seq_expect_aux (S := Y × Z)
        (fun i s => K (c.enc m i) (c.act i fun j => (s j).2))
        (fun i s s' h => by
          simp only
          rw [act_causal i (fun j => (s j).2) (fun j => (s' j).2) fun j hj => by rw [h j hj]])
        fun i s => hK _ _).1
      exact (congrArg _ h1).trans (mul_one _)
    simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)

lemma success_le_one {ℓ : ℕ} [Nonempty Y] [Nonempty Z] (hK : IsRelayChannel K)
    (c : RelayCode X A Y Z n M ℓ) (hM : 0 < M) : c.success K ≤ 1 := by
  rw [← (joint_isLaw hK c hM).sum_one]
  exact sum_le_sum fun ω _ => by split_ifs; exacts [le_rfl, joint_nonneg hK ω]

end RelayCode

/-- A fixed rate gap above `T` forces the success probability to decay exponentially. The proof chooses
the constant from the output alphabet sizes and the gap. -/
theorem exists_success_le_two_rpow [Nonempty Y] [Nonempty Z] (hK : IsRelayChannel K) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ε, 0 < ε ∧ ∀ (n M : ℕ) (c : RelayCode X A Y Z n M 1), 0 < M →
      twoAux K + δ ≤ Real.logb 2 M / n → c.success K ≤ (2 : ℝ) ^ (-((n : ℝ) * ε)) := by
  obtain ⟨ε, h0, h1⟩ := exists_loss_lt (Fintype.card Y) (Fintype.card Z) hδ
  refine ⟨ε, h0, fun n M c hM hr => ?_⟩
  by_contra h
  push Not at h
  have hs : 0 < c.success K := (Real.rpow_pos_of_pos (by norm_num) _).trans h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h2 := c.success_le_one hK hM
    simp only [CharP.cast_eq_zero, zero_mul, neg_zero, Real.rpow_zero] at h
    exact absurd h2 (not_le.2 h)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := c.rate_le_twoAux hK hs hn hM rfl
  have h3 : -Real.logb 2 (c.success K) / n ≤ ε := by
    rw [div_le_iff₀' hn', neg_le]
    exact (Real.le_logb_iff_rpow_le (by norm_num) hs).2 h.le
  have h4 := loss_mono (Fintype.card Y) (Fintype.card Z) h3
  unfold loss at h4 h1
  linarith

/-- The same decay for randomized codes, which are finite mixtures of deterministic codes. -/
theorem exists_randomized_success_le_two_rpow [Nonempty Y] [Nonempty Z] (hK : IsRelayChannel K)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ε, 0 < ε ∧ ∀ (n M : ℕ) (S : Type) (_ : Fintype S) (σ : S → ℝ)
      (c : S → RelayCode X A Y Z n M 1), IsLaw σ → 0 < M → twoAux K + δ ≤ Real.logb 2 M / n →
      ∑ s, σ s * (c s).success K ≤ (2 : ℝ) ^ (-((n : ℝ) * ε)) := by
  obtain ⟨ε, h0, h⟩ := exists_success_le_two_rpow (K := K) hK hδ
  refine ⟨ε, h0, fun n M S _ σ c hσ hM hr => ?_⟩
  calc _ ≤ ∑ s, σ s * (2 : ℝ) ^ (-((n : ℝ) * ε)) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h n M (c s) hM hr) (hσ.nonneg s)
    _ = _ := by rw [← sum_mul, hσ.sum_one, one_mul]

end RelayInitialSlope
