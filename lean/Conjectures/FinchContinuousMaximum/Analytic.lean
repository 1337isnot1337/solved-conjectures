import Conjectures.FinchContinuousMaximum.Discrete
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# The points where the function is not analytic

`tangency a u = a u + (u + 1) (contact a u + 1)` is the point whose maximizing argument is `u`,
for `u > 2`. Analyticity passes from `u` to `tangency a u`, and so does a jump between the
one-sided derivatives of `contact a = a' - 1`. Every `x > 8` is reached from `contact a x ≤ x - 1`,
so the points of nonanalyticity above 2 are the images of 3, 5 and 8.
-/

open Set Filter Topology

namespace FinchContinuousMaximum

/-- The map `T` of the written proof, with `a' u` written as `contact a u + 1`. -/
noncomputable def tangency (a : ℝ → ℝ) (u : ℝ) : ℝ := a u + (u + 1) * (contact a u + 1)

/-- For `x > 2`: the derivative `a' = contact a + 1` has distinct one-sided derivatives at `x`. -/
def HasJump (a : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ d e, 0 ≤ d ∧ 0 ≤ e ∧ d ≠ e ∧ HasDerivWithinAt (contact a) d (Iic x) x ∧
    HasDerivWithinAt (contact a) e (Ici x) x

namespace IsFinch

variable {a : ℝ → ℝ}

lemma eight_lt_tangency (h : IsFinch a) {u : ℝ} (hu : 2 < u) : 8 < tangency a u := by
  have h1 := h.self_le (x := u) (by linarith)
  have h2 := (h.contact_spec hu.le).1
  rw [tangency]
  nlinarith

lemma contact_tangency (h : IsFinch a) {u : ℝ} (hu : 2 < u) :
    contact a (tangency a u) = u :=
  (h.of_support (by linarith [h.eight_lt_tangency hu] : 2 ≤ tangency a u) (by linarith)
    (by linarith [(h.contact_spec hu.le).1]) (fun _ ht => h.support hu.le ht) rfl).1

lemma tangency_contact (h : IsFinch a) {x : ℝ} (hx : 8 < x) :
    tangency a (contact a x) = x := (h.eq_of_contact hx).symm

lemma contact_continuousAt (h : IsFinch a) {x : ℝ} (hx : 2 < x) : ContinuousAt (contact a) x :=
  h.contact_continuousOn.continuousAt (Ici_mem_nhds hx)

lemma deriv_eventuallyEq (h : IsFinch a) {x : ℝ} (hx : 2 < x) :
    deriv a =ᶠ[𝓝 x] fun z => contact a z + 1 := by
  filter_upwards [Ioi_mem_nhds hx] with z hz using (h.hasDerivAt hz).deriv

lemma analyticAt_contact (h : IsFinch a) {x : ℝ} (hx : 2 < x) (ha : AnalyticAt ℝ a x) :
    AnalyticAt ℝ (contact a) x := by
  refine (ha.deriv.sub analyticAt_const (g := fun _ => (1 : ℝ))).congr ?_
  filter_upwards [h.deriv_eventuallyEq hx] with z hz
  simp [hz]

lemma not_analyticAt_of_hasJump (h : IsFinch a) {x : ℝ} (hx : 2 < x) (hj : HasJump a x) :
    ¬ AnalyticAt ℝ a x := by
  intro ha
  obtain ⟨d, e, -, -, hne, hd, he⟩ := hj
  have hc := (h.analyticAt_contact hx ha).differentiableAt.hasDerivAt
  exact hne (((uniqueDiffWithinAt_Iic x).eq_deriv _ hd hc.hasDerivWithinAt).trans
    ((uniqueDiffWithinAt_Ici x).eq_deriv _ hc.hasDerivWithinAt he))

/-- Analyticity passes from `u` to `tangency a u`. -/
lemma analyticAt_tangency (h : IsFinch a) {u : ℝ} (hu : 2 < u) (ha : AnalyticAt ℝ a u) :
    AnalyticAt ℝ a (tangency a u) := by
  have hc := h.analyticAt_contact hu ha
  have hT : AnalyticAt ℝ (tangency a) u :=
    ha.add ((analyticAt_id.add analyticAt_const).mul (hc.add analyticAt_const))
  have hd : HasDerivAt (tangency a)
      (contact a u + 1 + (1 * (contact a u + 1) + (u + 1) * deriv (contact a) u)) u :=
    (h.hasDerivAt hu).add
      (((hasDerivAt_id u).add_const 1).mul (hc.differentiableAt.hasDerivAt.add_const 1))
  have hnn : 0 ≤ deriv (contact a) u := by
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hu)]
    exact h.contact_monotoneOn.derivWithin_nonneg
  have hne : deriv (tangency a) u ≠ 0 := by
    rw [hd.deriv]
    have := (h.contact_spec hu.le).1
    have : 0 ≤ (u + 1) * deriv (contact a) u := mul_nonneg (by linarith) hnn
    linarith
  have hinv : AnalyticAt ℝ (contact a) (tangency a u) := by
    rw [← analyticAt_comp_iff_of_deriv_ne_zero hT hne]
    refine analyticAt_id.congr ?_
    filter_upwards [Ioi_mem_nhds hu] with z hz
    exact (h.contact_tangency hz).symm
  have hcomp : AnalyticAt ℝ (fun x => a (contact a x)) (tangency a u) :=
    AnalyticAt.comp_of_eq ha hinv (h.contact_tangency hu)
  refine ((hinv.add (analyticAt_const (v := 1))).mul (analyticAt_id.sub hcomp)).congr ?_
  have h8 := h.eight_lt_tangency hu
  filter_upwards [Ioi_mem_nhds h8] with z hz
  have hz' : (8 : ℝ) < z := hz
  exact (h.contact_spec (by linarith)).2.symm

lemma hasDerivWithinAt_contact_tangency (h : IsFinch a) {u d : ℝ} (hu : 2 < u) (hd0 : 0 ≤ d)
    {s t : Set ℝ} (hd : HasDerivWithinAt (contact a) d s u) (ht : tangency a u ∈ t)
    (hmaps : ∀ᶠ x in 𝓝[t] (tangency a u), contact a x ∈ s) :
    HasDerivWithinAt (contact a) (2 * (contact a u + 1) + (u + 1) * d)⁻¹ t (tangency a u) := by
  have h8 := h.eight_lt_tangency hu
  have hpos : 0 < 2 * (contact a u + 1) + (u + 1) * d := by
    have := (h.contact_spec hu.le).1
    have : 0 ≤ (u + 1) * d := mul_nonneg (by linarith) hd0
    linarith
  have hT : HasDerivWithinAt (tangency a) (2 * (contact a u + 1) + (u + 1) * d) s u := by
    have : HasDerivWithinAt (tangency a)
        (contact a u + 1 + (1 * (contact a u + 1) + (u + 1) * d)) s u :=
      (h.hasDerivAt hu).hasDerivWithinAt.add
        (((hasDerivWithinAt_id u s).add_const 1).mul (hd.add_const 1))
    exact this.congr_deriv (by ring)
  have hF : HasFDerivWithinAt (tangency a)
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hpos.ne') : ℝ →L[ℝ] ℝ) s
      (contact a (tangency a u)) := by rw [h.contact_tangency hu]; exact hT
  refine hF.of_local_left_inverse (g := contact a) ?_ ht ?_
  · exact tendsto_nhdsWithin_iff.mpr
      ⟨(h.contact_continuousAt (by linarith)).tendsto.mono_left nhdsWithin_le_nhds, hmaps⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h8)] with z hz
    exact h.tangency_contact hz

/-- A jump at `u` gives a jump at `tangency a u`. -/
lemma hasJump_tangency (h : IsFinch a) {u : ℝ} (hu : 2 < u) (hj : HasJump a u) :
    HasJump a (tangency a u) := by
  obtain ⟨d, e, hd0, he0, hne, hd, he⟩ := hj
  have h8 := h.eight_lt_tangency hu
  have hc := (h.contact_spec hu.le).1
  have hd1 : 0 ≤ (u + 1) * d := mul_nonneg (by linarith) hd0
  have he1 : 0 ≤ (u + 1) * e := mul_nonneg (by linarith) he0
  have hT2 : tangency a u ∈ Ici (2 : ℝ) := by simp only [mem_Ici]; linarith
  refine ⟨_, _, ?_, ?_, ?_,
    h.hasDerivWithinAt_contact_tangency hu hd0 hd self_mem_Iic ?_,
    h.hasDerivWithinAt_contact_tangency hu he0 he self_mem_Ici ?_⟩
  · exact inv_nonneg.mpr (by linarith)
  · exact inv_nonneg.mpr (by linarith)
  · intro heq
    have := inv_injective heq
    exact hne (mul_left_cancel₀ (by linarith : u + 1 ≠ 0) (by linarith))
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : 2 < tangency a u))] with z hz hz2
    have := h.contact_monotoneOn (mem_Ici.mpr (le_of_lt hz2)) hT2 hz
    rwa [h.contact_tangency hu] at this
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : tangency a u ≤ z := hz
    have := h.contact_monotoneOn hT2 (by simp only [mem_Ici]; linarith) hz
    rwa [h.contact_tangency hu] at this

/-! ### The initial junctions -/

lemma hasJump_of_pieces {x d e p q r : ℝ} (hpx : p < x) (hxq : x < q)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hne : d ≠ e)
    (hl : ∀ z, p ≤ z → z ≤ x → contact a z = r + d * (z - x))
    (hr : ∀ z, x ≤ z → z ≤ q → contact a z = r + e * (z - x)) : HasJump a x := by
  have hline : ∀ c : ℝ, HasDerivAt (fun z => r + c * (z - x)) c x := fun c => by
    simpa using (((hasDerivAt_id x).sub_const x).const_mul c).const_add r
  refine ⟨d, e, hd, he, hne, ?_, ?_⟩
  · refine (hline d).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hl x hpx.le le_rfl)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpx)]
      with z hz hz2 using hl z (le_of_lt hz2) hz
  · refine (hline e).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hr x le_rfl hxq.le)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxq)]
      with z hz hz2 using hr z hz (le_of_lt hz2)

lemma hasJump_three (h : IsFinch a) : HasJump a 3 := by
  refine hasJump_of_pieces (p := 2) (q := 5) (d := 0) (e := 1 / 2) (r := 1) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (fun z h1 h2 => ?_) fun z h1 h2 => ?_
  · rw [(h.piece_two_three h1 h2).1]; ring
  · rw [(h.piece_three_five h1 h2).1]; ring

lemma hasJump_five (h : IsFinch a) : HasJump a 5 := by
  refine hasJump_of_pieces (p := 3) (q := 8) (d := 1 / 2) (e := 0) (r := 2) (by norm_num)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (fun z h1 h2 => ?_) fun z h1 h2 => ?_
  · rw [(h.piece_three_five h1 h2).1]; ring
  · rw [(h.piece_five_eight h1 h2).1]; ring

lemma hasJump_eight (h : IsFinch a) : HasJump a 8 := by
  refine hasJump_of_pieces (p := 5) (q := 12) (d := 0) (e := 1 / 4) (r := 2) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (fun z h1 h2 => ?_) fun z h1 h2 => ?_
  · rw [(h.piece_five_eight h1 h2).1]; ring
  · rw [(h.piece_eight_twelve h1 h2).1]; ring

lemma analyticAt_of_piece {x p q : ℝ} {f : ℝ → ℝ} (hpx : p < x) (hxq : x < q)
    (hf : AnalyticAt ℝ f x) (heq : ∀ z, p ≤ z → z ≤ q → a z = f z) : AnalyticAt ℝ a x := by
  refine hf.congr ?_
  filter_upwards [Ioo_mem_nhds hpx hxq] with z hz using (heq z hz.1.le hz.2.le).symm

lemma eq_of_not_analyticAt (h : IsFinch a) {x : ℝ} (h2 : 2 < x) (h8 : x ≤ 8)
    (hx : ¬ AnalyticAt ℝ a x) : x = 3 ∨ x = 5 ∨ x = 8 := by
  by_contra! hc
  obtain ⟨h3, h5, h8'⟩ := hc
  apply hx
  rcases lt_or_gt_of_ne h3 with l3 | l3
  · exact analyticAt_of_piece h2 l3 (f := fun z => 2 * (z - 1)) (by fun_prop)
      fun z hz1 hz2 => (h.piece_two_three hz1 hz2).2
  rcases lt_or_gt_of_ne h5 with l5 | l5
  · exact analyticAt_of_piece l3 l5 (f := fun z => (z + 1) ^ 2 / 4) (by fun_prop)
      fun z hz1 hz2 => (h.piece_three_five hz1 hz2).2
  · exact analyticAt_of_piece l5 (lt_of_le_of_ne h8 h8') (f := fun z => 3 * (z - 2))
      (by fun_prop) fun z hz1 hz2 => (h.piece_five_eight hz1 hz2).2

lemma not_analyticAt_two (h : IsFinch a) : ¬ AnalyticAt ℝ a 2 := by
  intro ha
  have hd := ha.differentiableAt.hasDerivAt
  have hr := h.hasDerivWithinAt le_rfl
  rw [(h.piece_two_three le_rfl (by norm_num)).1] at hr
  have hl : HasDerivWithinAt a 1 (Iic 2) 2 := by
    refine (hasDerivWithinAt_id 2 (Iic 2)).congr_of_eventuallyEq ?_ h.two
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2))] with z hz hz1
    exact h.init z (le_of_lt hz1) hz
  have e1 := (uniqueDiffWithinAt_Ici (2 : ℝ)).eq_deriv _ hr hd.hasDerivWithinAt
  have e2 := (uniqueDiffWithinAt_Iic (2 : ℝ)).eq_deriv _ hl hd.hasDerivWithinAt
  linarith

end IsFinch

/-! ### The classification -/

lemma Shared.contact_add_one {a : ℝ → ℝ} {t : ℕ × ℕ × ℕ} (h : IsFinch a) (ht : Shared a t)
    (h2 : 2 < t.1) : contact a t.1 + 1 = t.2.2 := by
  have h2' : (2 : ℝ) < t.1 := by exact_mod_cast h2
  have hmin : IsLocalMin (fun x => a x - (t.2.2 : ℝ) * (x - t.1)) t.1 := by
    filter_upwards [Ioi_mem_nhds h2'] with x hx
    have hx' : (2 : ℝ) < x := hx
    have := ht.support x (by linarith)
    rw [ht.value]
    linarith
  have := hmin.hasDerivAt_eq_zero ((h.hasDerivAt h2').sub
    (((hasDerivAt_id (t.1 : ℝ)).sub_const _).const_mul _))
  linarith

lemma Shared.tangency_eq {a : ℝ → ℝ} {t : ℕ × ℕ × ℕ} (h : IsFinch a) (ht : Shared a t)
    (h2 : 2 < t.1) : tangency a t.1 = (FinchContinuousMaximum.next t).1 := by
  rw [tangency, ht.contact_add_one h h2, ht.value]
  simp [FinchContinuousMaximum.next]

lemma two_lt_iterate {a : ℝ → ℝ} (h : IsFinch a) {t : ℕ × ℕ × ℕ} (ht : t ∈ starts) (n : ℕ) :
    2 < (next^[n + 1] t).1 := by
  induction n with
  | zero => rcases ht with rfl | rfl | rfl <;> simp [next]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((shared_of_mem_starts h ht).iterate h _).lt_next

/-- At every first coordinate of a successor, `a'` has distinct one-sided derivatives. -/
theorem IsFinch.hasJump_iterate {a : ℝ → ℝ} (h : IsFinch a) {t : ℕ × ℕ × ℕ} (ht : t ∈ starts)
    (n : ℕ) : HasJump a (next^[n + 1] t).1 := by
  induction n with
  | zero =>
    rcases ht with rfl | rfl | rfl
    · simpa [next] using h.hasJump_three
    · simpa [next] using h.hasJump_five
    · simpa [next] using h.hasJump_eight
  | succ n ih =>
    have h2 := two_lt_iterate h ht n
    rw [Function.iterate_succ_apply',
      ← ((shared_of_mem_starts h ht).iterate h (n + 1)).tangency_eq h h2]
    exact h.hasJump_tangency (by exact_mod_cast h2) ih

lemma IsFinch.exists_iterate {a : ℝ → ℝ} (h : IsFinch a) (N : ℕ) :
    ∀ x : ℝ, 2 < x → x ≤ 8 + N → ¬ AnalyticAt ℝ a x →
      ∃ t ∈ starts, ∃ n : ℕ, x = (next^[n + 1] t).1 := by
  have base : ∀ x : ℝ, 2 < x → x ≤ 8 → ¬ AnalyticAt ℝ a x →
      ∃ t ∈ starts, ∃ n : ℕ, x = (next^[n + 1] t).1 := by
    intro x h2 h8 hx
    rcases h.eq_of_not_analyticAt h2 h8 hx with rfl | rfl | rfl
    · exact ⟨(1, 1, 1), by simp [starts], 0, by norm_num [next]⟩
    · exact ⟨(2, 2, 1), by simp [starts], 0, by norm_num [next]⟩
    · exact ⟨(2, 2, 2), by simp [starts], 0, by norm_num [next]⟩
  induction N with
  | zero => intro x h2 h8 hx; exact base x h2 (by simpa using h8) hx
  | succ N ih =>
    intro x h2 hN hx
    rcases le_or_gt x 8 with h8 | h8
    · exact base x h2 h8 hx
    · have hu := h.two_lt_contact h8
      have hT := h.tangency_contact h8
      have hle := h.contact_le h2.le
      push_cast at hN
      obtain ⟨t, ht, n, hn⟩ := ih (contact a x) hu (by linarith) fun hu' =>
        hx (hT ▸ h.analyticAt_tangency hu hu')
      refine ⟨t, ht, n + 1, ?_⟩
      rw [Function.iterate_succ_apply',
        ← ((shared_of_mem_starts h ht).iterate h (n + 1)).tangency_eq h (two_lt_iterate h ht n),
        ← hn, hT]

/-- Among `x > 1`, the points where `a` is not real analytic are 2 and the first coordinates of
all successors of the three starting triples. -/
theorem IsFinch.not_analyticAt_iff {a : ℝ → ℝ} (h : IsFinch a) {x : ℝ} (hx : 1 < x) :
    ¬ AnalyticAt ℝ a x ↔ x = 2 ∨ ∃ t ∈ starts, ∃ n : ℕ, x = (next^[n + 1] t).1 := by
  constructor
  · intro ha
    rcases lt_trichotomy x 2 with h2 | h2 | h2
    · exact absurd (analyticAt_of_piece hx h2 (f := fun z => z) (by fun_prop) h.init) ha
    · exact Or.inl h2
    · obtain ⟨N, hN⟩ := exists_nat_gt x
      exact Or.inr (h.exists_iterate N x h2 (by linarith) ha)
  · rintro (rfl | ⟨t, ht, n, rfl⟩)
    · exact h.not_analyticAt_two
    · exact h.not_analyticAt_of_hasJump (by exact_mod_cast two_lt_iterate h ht n)
        (h.hasJump_iterate ht n)

end FinchContinuousMaximum
