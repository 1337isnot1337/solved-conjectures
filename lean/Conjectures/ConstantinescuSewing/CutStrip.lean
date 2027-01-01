import Conjectures.ConstantinescuSewing.Contract
import Conjectures.ConstantinescuSewing.BoundaryLocal

/-!
# The boundary curve of the cut strip

`sig c p q p' q' J` runs from `∞` along the upper side of `Dom c p q p' q' J` to `2 π i`, which it
reaches at the parameter `-1`, then along the segment from `2 π i` to `0`, which it reaches at the
parameter `0`, and then along the lower side to `∞`.
-/

open Set Filter Topology Metric Complex

namespace ConstantinescuSewing

local notation "π" => Real.pi

/-- The boundary curve. -/
noncomputable def sig (c : ℝ) (p q p' q' : ℤ → ℝ) (J : Set ℤ) (τ : ℝ) : ℂ :=
  if 0 ≤ τ then hh c (fl (st p' q' J τ)) - 2 * π * I
  else if -1 ≤ τ then -(2 * π * I) * τ
  else hh c (st p q J (-1 - τ))

/-- The exceptional parameters. -/
def Ex (p p' : ℤ → ℝ) : Set ℝ := {0, -1} ∪ (Vx p' ∪ (fun τ => -1 - τ) '' Vx p)

variable {c : ℝ} {p q p' q' : ℤ → ℝ} {J : Set ℤ}

lemma countable_Ex : (Ex p p').Countable :=
  ((toFinite _).countable).union (countable_Vx.union (countable_Vx.image _))

lemma sig_lower {τ : ℝ} (h : 0 ≤ τ) :
    sig c p q p' q' J τ = hh c (fl (st p' q' J τ)) - 2 * π * I := by
  rw [sig, ite_eq_left h]

lemma sig_upper {τ : ℝ} (h : τ < -1) : sig c p q p' q' J τ = hh c (st p q J (-1 - τ)) := by
  rw [sig, ite_eq_right (by linarith), ite_eq_right (by linarith)]

lemma st_nonpos (hp : Exh p) {τ : ℝ} (h : τ ≤ 0) : st p q J τ = (τ, 0) :=
  st_of_notMem fun k _ h' => by linarith [hp.pos (2 * k), h'.1]

lemma hh_zero (δ : ℝ) : hh c (0, δ) = 2 * π * I := by
  apply Complex.ext <;> simp [hh]

lemma sig_edge (hp' : Exh p') {τ : ℝ} (h1 : -1 ≤ τ) (h2 : τ ≤ 0) :
    sig c p q p' q' J τ = -(2 * π * I) * τ := by
  rcases h2.eq_or_lt with rfl | h
  · rw [sig_lower le_rfl, st_nonpos hp' le_rfl, fl, hh_zero]; simp
  · rw [sig, ite_eq_right (by linarith), ite_eq_left h1]

lemma sig_upper' (hp : Exh p) (hp' : Exh p') {τ : ℝ} (h : τ ≤ -1) :
    sig c p q p' q' J τ = hh c (st p q J (-1 - τ)) := by
  rcases h.eq_or_lt with rfl | h
  · rw [sig_edge hp' le_rfl (by norm_num), st_nonpos hp (by norm_num)]
    simp [hh_zero]
  · exact sig_upper h

/-- The collar is thin near the end at `0`. -/
lemma hh_near (hc : 0 ≤ c) {t δ : ℝ} (ht : 0 < t) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ‖hh c (t, δ) - 2 * π * I‖ ≤ 2 * t := by
  have h := one_add_pos hc ht.le
  have ht' : 0 < 1 + t := by linarith
  have e1 : (hh c (t, δ) - 2 * π * I).re = t / (1 + c * t) := by simp [hh]
  have e2 : (hh c (t, δ) - 2 * π * I).im = t - t / (1 + t) * (1 - δ) := by simp [hh]; ring
  have a1 : t / (1 + c * t) ≤ t := div_le_self ht.le (by nlinarith [mul_nonneg hc ht.le])
  have a2 : t / (1 + t) ≤ t := div_le_self ht.le (by linarith)
  have a3 : 0 ≤ t / (1 + t) * (1 - δ) := mul_nonneg (by positivity) (by linarith)
  have a4 : t / (1 + t) * (1 - δ) ≤ t / (1 + t) * 1 := by gcongr; linarith
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [e1, e2, abs_of_pos (by positivity), abs_of_nonneg (by linarith)]
  linarith

lemma hh_im {t δ : ℝ} (ht : 0 < t) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    t + 2 * π - 1 ≤ (hh c (t, δ)).im := by
  have ht' : 0 < 1 + t := by linarith
  have a2 : t / (1 + t) ≤ 1 := by rw [div_le_one ht']; linarith
  have a4 : t / (1 + t) * (1 - δ) ≤ 1 * 1 := by gcongr; linarith
  simp only [hh]; linarith

/-- The side with the depth possibly reversed is continuous. -/
private lemma side_cont (hc : 0 ≤ c) (hp : Exh p) (hq : Exh q) {φ : ℝ × ℝ → ℝ × ℝ}
    (hφ : Continuous φ) (h1 : ∀ x, (φ x).1 = x.1)
    (h2 : ∀ x : ℝ × ℝ, 0 ≤ x.2 → x.2 ≤ 1 → 0 ≤ (φ x).2 ∧ (φ x).2 ≤ 1) :
    ContinuousOn (fun τ => hh c (φ (st p q J τ))) (Ici 0) := by
  intro τ hτ
  rcases (show (0 : ℝ) ≤ τ from hτ).eq_or_lt with rfl | h
  · have e0 : hh c (φ (st p q J 0)) = 2 * π * I := by
      have : φ (st p q J 0) = (0, (φ (st p q J 0)).2) := by
        ext
        · rw [h1, st_nonpos hp le_rfl]
        · rfl
      rw [this, hh_zero]
    have key : Tendsto (fun τ => hh c (φ (st p q J τ))) (𝓝[>] 0) (𝓝 (2 * π * I)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h3 := (st_bot (J := J) hp hq).const_mul 2
      rw [mul_zero] at h3
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
      filter_upwards [self_mem_nhdsWithin] with s hs
      have h4 := st_mem (q := q) (J := J) hp hq hs
      have h5 := h2 _ h4.2.1 h4.2.2.1
      have h6 : φ (st p q J s) = ((st p q J s).1, (φ (st p q J s)).2) := by
        ext
        · exact h1 _
        · rfl
      rw [h6]
      exact hh_near hc h4.1 h5.1 h5.2
    rw [ContinuousWithinAt, e0, ← Ioi_insert, nhdsWithin_insert]
    refine Tendsto.sup ?_ key
    rw [← e0]; exact tendsto_pure_nhds _ _
  · refine ContinuousAt.continuousWithinAt ?_
    have h3 := (st_contOn (q := q) (J := J) hp).continuousAt (Ioi_mem_nhds h)
    have h4 := (st_mem (q := q) (J := J) hp hq h).1
    have h5 : ContinuousAt (hh c) (φ (st p q J τ)) := by
      refine (hh_contOn hc).continuousAt (mem_of_superset
        ((isOpen_lt continuous_const continuous_fst).mem_nhds (?_ : (0 : ℝ) < _))
        fun _ hy => le_of_lt (mem_ofPred.1 hy))
      rw [h1]; exact h4
    exact h5.comp (f := fun τ => φ (st p q J τ)) (hφ.continuousAt.comp h3)

lemma sig_cont (hc : 0 ≤ c) (hp : Exh p) (hq : Exh q) (hp' : Exh p') (hq' : Exh q') :
    Continuous (sig c p q p' q' J) := by
  have c1 : ContinuousOn (sig c p q p' q' J) (Ici 0) := by
    refine ContinuousOn.congr ((side_cont (J := J) hc hp' hq' fl_cont (fun _ => rfl)
      (fun x h0 h1 => ?_)).sub continuousOn_const) fun τ hτ => sig_lower hτ
    simp only [fl]; constructor <;> linarith
  have c2 : ContinuousOn (sig c p q p' q' J) (Icc (-1) 0) :=
    ContinuousOn.congr (f := fun τ : ℝ => -(2 * π * I) * (τ : ℂ)) (by fun_prop)
      fun τ hτ => sig_edge hp' hτ.1 hτ.2
  have c3 : ContinuousOn (sig c p q p' q' J) (Iic (-1)) := by
    have h1 := side_cont (c := c) (J := J) hc hp hq continuous_id (fun _ => rfl) (fun x h0 h1 => ⟨h0, h1⟩)
    have h2 := h1.comp (f := fun τ : ℝ => -1 - τ) (s := Iic (-1)) (by fun_prop)
      (fun τ hτ => by
        have : τ ≤ -1 := hτ
        simp only [mem_Ici]; linarith)
    exact h2.congr fun τ hτ => sig_upper' hp hp' hτ
  have h1 := (c3.union_of_isClosed c2 isClosed_Iic isClosed_Icc).union_of_isClosed c1
    (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  rw [← continuousOn_univ]
  refine h1.mono fun τ _ => ?_
  rcases le_total τ (-1) with h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total τ 0 with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr h'

/-- The coordinates of a point of the lower side. -/
lemma lower_coord (hc : 0 ≤ c) (hp' : Exh p') (hq' : Exh q') {τ : ℝ} (h : 0 < τ) :
    sig c p q p' q' J τ ∈ Om c ∧
      fl (MM c (sig c p q p' q' J τ + 2 * π * I)) = st p' q' J τ := by
  have h1 := (st_mem (q := q') (J := J) hp' hq' h).1
  rw [sig_lower h.le, sub_add_cancel, MM_hh hc (by exact h1), fl_fl]
  refine ⟨?_, rfl⟩
  rw [← add_mem_Om, sub_add_cancel]; exact hh_mem hc h1

/-- The coordinates of a point of the upper side. -/
lemma upper_coord (hc : 0 ≤ c) (hp : Exh p) (hq : Exh q) {τ : ℝ} (h : τ < -1) :
    sig c p q p' q' J τ ∈ Om c ∧ MM c (sig c p q p' q' J τ) = st p q J (-1 - τ) := by
  have h1 := (st_mem (q := q) (J := J) hp hq (by linarith : 0 < -1 - τ)).1
  rw [sig_upper h]
  exact ⟨hh_mem hc h1, MM_hh hc h1⟩

lemma edge_re (hp' : Exh p') {τ : ℝ} (h1 : -1 ≤ τ) (h2 : τ ≤ 0) :
    (sig c p q p' q' J τ).re = 0 := by
  rw [sig_edge hp' h1 h2]; simp

lemma sig_inj (hc : 0 ≤ c) (hp : Exh p) (hq : Exh q) (hp' : Exh p') (hq' : Exh q') :
    Function.Injective (sig c p q p' q' J) := by
  have key : ∀ x y, x ≤ y → sig c p q p' q' J x = sig c p q p' q' J y → x = y := by
    intro x y hxy h
    rcases lt_or_ge 0 x with hx | hx
    · have hy := hx.trans_le hxy
      have e1 := (lower_coord (p := p) (q := q) (J := J) hc hp' hq' hx).2
      have e2 := (lower_coord (p := p) (q := q) (J := J) hc hp' hq' hy).2
      rw [h, e2] at e1
      exact (st_injOn hp' hq' hy hx e1).symm
    rcases lt_or_ge x (-1) with hx' | hx'
    · obtain ⟨m1, e1⟩ := upper_coord (p' := p') (q' := q') (J := J) hc hp hq hx'
      rcases lt_or_ge y (-1) with hy | hy
      · obtain ⟨m2, e2⟩ := upper_coord (p' := p') (q' := q') (J := J) hc hp hq hy
        rw [h, e2] at e1
        have := st_injOn hp hq (by simp only [mem_Ioi]; linarith) (by simp only [mem_Ioi]; linarith) e1
        linarith
      · rcases le_or_gt y 0 with hy' | hy'
        · have := edge_re (c := c) (p := p) (q := q) (q' := q') (J := J) hp' hy hy'
          rw [h] at m1; exact absurd m1.1 (by rw [this]; exact lt_irrefl _)
        · obtain ⟨m2, e2⟩ := lower_coord (p := p) (q := q) (J := J) hc hp' hq' hy'
          have a1 := depth_add m2
          rw [e2] at a1
          rw [h] at e1
          rw [e1] at a1
          have := (st_mem (q := q') (J := J) hp' hq' hy').2.1
          have := (st_mem (q := q) (J := J) hp hq (by linarith : 0 < -1 - x)).2.1
          linarith
    · have e1 := edge_re (c := c) (p := p) (q := q) (q' := q') (J := J) hp' hx' hx
      rcases le_or_gt y 0 with hy' | hy'
      · rw [sig_edge hp' hx' hx, sig_edge hp' (hx'.trans hxy) hy'] at h
        have h2 : -(2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
        exact_mod_cast mul_left_cancel₀ h2 h
      · have m2 := (lower_coord (c := c) (p := p) (q := q) (J := J) hc hp' hq' hy').1
        rw [← h] at m2
        exact absurd m2.1 (by rw [e1]; exact lt_irrefl _)
  intro x y h
  rcases le_total x y with h' | h'
  · exact key x y h' h
  · exact (key y x h' h.symm).symm

lemma sig_tendsto (hp : Exh p) (hq : Exh q) (hp' : Exh p') (hq' : Exh q') :
    Tendsto (sig c p q p' q' J) (cocompact ℝ) (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded,
    cocompact_eq_atBot_atTop, tendsto_sup]
  constructor
  · have h1 : Tendsto (fun τ : ℝ => -1 - τ) atBot atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_neg_atBot_atTop
    refine tendsto_atTop_mono' _ ?_ ((st_top (J := J) hp hq).comp h1)
    filter_upwards [eventually_lt_atBot (-1)] with τ hτ
    have h2 := st_mem (q := q) (J := J) hp hq (by linarith : 0 < -1 - τ)
    rw [sig_upper hτ]
    refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _))
    have := hh_im (c := c) h2.1 h2.2.1 h2.2.2.1
    have := Real.pi_gt_three
    simp only [Function.comp_apply]; linarith
  · refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-1) (st_top (J := J) hp' hq'))
    filter_upwards [eventually_gt_atTop 0] with τ hτ
    have h2 := st_mem (q := q') (J := J) hp' hq' hτ
    rw [sig_lower hτ.le]
    refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _))
    have h3 := hh_im (c := c) (δ := 1 - (st p' q' J τ).2) h2.1 (by linarith [h2.2.2.1]) (by linarith [h2.2.1])
    have h4 : (hh c (fl (st p' q' J τ)) - 2 * π * I).im = (hh c (fl (st p' q' J τ))).im - 2 * π := by
      simp
    rw [h4, fl]; linarith

lemma Dom_im {z : ℂ} (hz : z ∈ Dom c p q p' q' J) :
    0 < z.im ∧ z.im < tt c z + 2 * π ∧ tt c z < z.im + 1 := by
  have ht := tt_pos hz.1
  have ht' : 0 < 1 + tt c z := by linarith
  have lt1 : ∀ {p q : ℤ → ℝ} {x : ℝ × ℝ}, x ∈ Reg p q J → x.2 < 1 := by
    rintro p q x (h | h)
    · exact h.trans one_pos
    · exact h.2.1
  have h1 := lt1 hz.2.1
  have h2 := lt1 hz.2.2
  rw [MM_add hz.1] at h2
  simp only [MM, fl] at h1 h2
  have h3 : (z.im - tt c z - 2 * π) * (1 + tt c z) / tt c z < 0 := by linarith
  have h4 : z.im - tt c z - 2 * π < 0 := by
    by_contra hcon
    exact absurd h3 (not_lt.2 (div_nonneg (mul_nonneg (not_lt.1 hcon) ht'.le) ht.le))
  have h5 : 1 - (1 + (z.im - tt c z - 2 * π) * (1 + tt c z) / tt c z +
      2 * π * (1 + tt c z) / tt c z) = -((z.im - tt c z) * (1 + tt c z)) / tt c z := by ring
  rw [h5, div_lt_one ht] at h2
  refine ⟨?_, by linarith, ?_⟩ <;> nlinarith

lemma Dom_closure (hp : Exh p) (hq : Exh q) (hp' : Exh p') (hq' : Exh q') :
    closure (Dom c p q p' q' J) ⊆ Dom c p q p' q' J ∪ range (sig c p q p' q' J) := by
  intro w hw
  have h1 : 0 ≤ w.re := closure_minimal (fun z hz => le_of_lt hz.1.1)
    (isClosed_le continuous_const continuous_re) hw
  have h2 : 0 ≤ w.im := closure_minimal (fun z hz => (Dom_im hz).1.le)
    (isClosed_le continuous_const continuous_im) hw
  have h3 : w.re ≤ (w.im + 1) * (1 - c * w.re) := by
    refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_re (by fun_prop :
      Continuous fun w : ℂ => (w.im + 1) * (1 - c * w.re))) hw
    have h4 := (Dom_im hz).2.2
    have h5 : 0 < 1 - c * z.re := by linarith [hz.1.2]
    rw [tt, div_lt_iff₀ h5] at h4
    exact h4.le
  rcases h1.eq_or_lt with h4 | h4
  · -- the segment
    right
    have h5 : w.im ≤ 2 * π := by
      have h6 : ContinuousAt (tt c) w :=
        continuous_re.continuousAt.div (by fun_prop) (by rw [← h4]; simp)
      have h7 : w.im ≤ tt c w + 2 * π := by
        have : (𝓝[Dom c p q p' q' J] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hw
        refine le_of_tendsto_of_tendsto
          (continuous_im.continuousAt.mono_left (nhdsWithin_le_nhds (s := Dom c p q p' q' J)))
          ((h6.tendsto.mono_left nhdsWithin_le_nhds).add_const (2 * π)) ?_
        filter_upwards [self_mem_nhdsWithin] with z hz using (Dom_im hz).2.1.le
      have h8 : tt c w = 0 := by rw [tt, ← h4]; simp
      linarith
    have hpi := Real.pi_pos
    refine ⟨-(w.im / (2 * π)), ?_⟩
    rw [sig_edge hp' (by rw [neg_le_neg_iff, div_le_one (by positivity)]; exact h5)
      (by rw [neg_nonpos]; positivity)]
    have e : -(2 * π * I) * ((-(w.im / (2 * π)) : ℝ) : ℂ) = w.im * I := by
      have : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      push_cast; field_simp
    rw [e]
    apply Complex.ext
    · simp [← h4]
    · simp
  · have hO : w ∈ Om c := by
      refine ⟨h4, ?_⟩
      by_contra hcon
      have : (w.im + 1) * (1 - c * w.re) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [not_lt.1 hcon])
      linarith
    have hO' := add_mem_Om.2 hO
    have a1 : MM c w ∈ closure (Reg p q J) :=
      ((MM_contOn.continuousAt (isOpen_Om.mem_nhds hO)).continuousWithinAt).mem_closure hw
        fun z hz => hz.2.1
    have a2 : fl (MM c (w + 2 * π * I)) ∈ closure (Reg p' q' J) := by
      have : ContinuousAt (fun w => fl (MM c (w + 2 * π * I))) w :=
        fl_cont.continuousAt.comp (f := fun w => MM c (w + 2 * π * I))
          (ContinuousAt.comp (f := fun w : ℂ => w + 2 * π * I)
            (MM_contOn.continuousAt (isOpen_Om.mem_nhds hO')) (by fun_prop))
      exact this.continuousWithinAt.mem_closure hw fun z hz => hz.2.2
    rcases closure_Reg hp hq a1 (tt_pos hO) with b1 | b1
    · rcases closure_Reg hp' hq' a2 (tt_pos hO') with b2 | b2
      · exact Or.inl ⟨hO, b1, b2⟩
      · right
        obtain ⟨τ, hτ, e⟩ := st_surj hp' b2
        refine ⟨τ, ?_⟩
        rw [sig_lower hτ.le, e, fl_fl, hh_MM hO', add_sub_cancel_right]
    · right
      obtain ⟨τ, hτ, e⟩ := st_surj hp b1
      refine ⟨-1 - τ, ?_⟩
      rw [sig_upper (by linarith), sub_sub_cancel, e, hh_MM hO]

lemma sig_notMem (hc : 0 ≤ c) (hp : Exh p) (hq : Exh q) (hp' : Exh p') (hq' : Exh q') (τ : ℝ) :
    sig c p q p' q' J τ ∉ Dom c p q p' q' J := by
  intro h
  rcases lt_or_ge 0 τ with h0 | h0
  · have := h.2.2
    rw [(lower_coord hc hp' hq' h0).2] at this
    exact Bd_notMem_Reg hp' hq' (st_mem hp' hq' h0) this
  rcases lt_or_ge τ (-1) with h1 | h1
  · have := h.2.1
    rw [(upper_coord hc hp hq h1).2] at this
    exact Bd_notMem_Reg hp hq (st_mem hp hq (by linarith)) this
  · exact absurd h.1.1 (by rw [edge_re hp' h1 h0]; exact lt_irrefl _)

lemma sig_regular (hc : 0 ≤ c) (hp : Exh p) (hq : Exh q) (hp' : Exh p') (hq' : Exh q') {τ : ℝ}
    (hτ : τ ∉ Ex p p') : RegularAt (Dom c p q p' q' J) (sig c p q p' q' J) τ := by
  simp only [Ex, mem_union, mem_insert_iff, mem_singleton_iff, mem_image, not_or] at hτ
  obtain ⟨⟨n0, n1⟩, nV', nV⟩ := hτ
  rcases lt_or_gt_of_ne n0 with h0 | h0
  swap
  · -- the lower side
    obtain ⟨d, hd, h1, h2⟩ := st_local (J := J) hp' hq' h0 nV'
    have hmem := st_mem (q := q') (J := J) hp' hq' h0
    set x₀ := st p' q' J τ with hx₀
    have hd' : ((d.1, -d.2) : ℝ × ℝ) ≠ 0 := by
      intro h
      refine hd (Prod.ext (by simpa using congrArg Prod.fst h) ?_)
      simpa using congrArg Prod.snd h
    obtain ⟨r, hr, g1, g2, g3, g4⟩ := chart_nice (δ₀ := 1 - x₀.2) hc hmem.1 hd'
    have g5 := chart_sign (δ₀ := 1 - x₀.2) hc hmem.1 hd'
    set χ := chart c x₀.1 (1 - x₀.2) (d.1, -d.2)
    have hO : hh c (x₀.1, 1 - x₀.2) ∈ Om c := hh_mem hc hmem.1
    have hMx : MM c (χ 0) = (x₀.1, 1 - x₀.2) := by rw [g4]; exact MM_hh hc hmem.1
    have cM : ContinuousAt (fun ξ => MM c (χ ξ)) 0 :=
      ContinuousAt.comp (g := MM c) (f := χ) (by rw [g4]; exact MM_contOn.continuousAt (isOpen_Om.mem_nhds hO)) g3
    have e1 : ∀ᶠ ξ in 𝓝 (0 : ℂ), χ ξ ∈ Om c :=
      g3.eventually_mem (by rw [g4]; exact isOpen_Om.mem_nhds hO)
    have e2 : ∀ᶠ ξ in 𝓝 (0 : ℂ), (fl (MM c (χ ξ)) ∈ Reg p' q' J ↔
        d.1 * ((fl (MM c (χ ξ))).2 - x₀.2) - d.2 * ((fl (MM c (χ ξ))).1 - x₀.1) < 0) := by
      have : ContinuousAt (fun ξ => fl (MM c (χ ξ))) 0 := fl_cont.continuousAt.comp cM
      refine this.tendsto.eventually (p := fun x => x ∈ Reg p' q' J ↔
        d.1 * (x.2 - x₀.2) - d.2 * (x.1 - x₀.1) < 0) ?_
      rw [hMx]
      have : fl (x₀.1, 1 - x₀.2) = x₀ := by simp [fl]
      rw [this]; exact h2
    have e3 : ∀ᶠ ξ in 𝓝 (0 : ℂ), (MM c (χ ξ - 2 * π * I)).2 < 0 := by
      have a1 : χ 0 - 2 * π * I ∈ Om c := by
        rw [← add_mem_Om, sub_add_cancel, g4]; exact hO
      have a2 : ContinuousAt (fun ξ => (MM c (χ ξ - 2 * π * I)).2) 0 :=
        continuous_snd.continuousAt.comp (f := fun ξ => MM c (χ ξ - 2 * π * I))
          (ContinuousAt.comp (f := fun ξ => χ ξ - 2 * π * I)
            (MM_contOn.continuousAt (isOpen_Om.mem_nhds a1)) (by fun_prop))
      refine a2.eventually (gt_mem_nhds ?_)
      have a3 := depth_add a1
      rw [sub_add_cancel, hMx] at a3
      simp only [fl, sub_sub_cancel] at a3
      linarith [hmem.2.1]
    have e4 : ∀ᶠ ξ in 𝓝 (0 : ℂ), sig c p q p' q' J (τ + ξ.re) =
        hh c (x₀.1 + ξ.re * d.1, (1 - x₀.2) + ξ.re * (-d.2)) - 2 * π * I := by
      have : Tendsto (fun ξ : ℂ => τ + ξ.re) (𝓝 0) (𝓝 τ) := by
        have : Continuous fun ξ : ℂ => τ + ξ.re := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [this.eventually h1, this.eventually (lt_mem_nhds h0)] with ξ a1 a2
      rw [sig_lower a2.le, a1]
      congr 2
      simp only [fl]; ext <;> · simp only; ring
    obtain ⟨r', hr', hr2⟩ := Metric.eventually_nhds_iff_ball.1
      (e1.and (e2.and (e3.and (e4.and g5))))
    have sh : ∀ z ∈ ball (τ : ℂ) (min r r'), z - τ ∈ ball (0 : ℂ) r ∧ z - τ ∈ ball (0 : ℂ) r' := by
      intro z hz
      have : ‖z - τ‖ < min r r' := by simpa [dist_eq] using hz
      exact ⟨by simpa using this.trans_le (min_le_left _ _),
        by simpa using this.trans_le (min_le_right _ _)⟩
    refine ⟨min r r', lt_min hr hr', fun z => χ (z - τ) - 2 * π * I, ?_, ?_, ?_, ?_, ?_⟩
    · exact (g1.comp (by fun_prop) fun z hz => (sh z hz).1).sub_const _
    · intro z hz w hw h
      have := g2 (sh z hz).1 (sh w hw).1 (sub_left_injective h)
      exact sub_left_injective this
    · intro x hx
      have a1 := (hr2 _ (sh x hx).2).2.2.2.1
      have a2 : τ + ((x : ℂ) - τ).re = x := by simp
      rw [a2] at a1
      rw [a1]
      have a3 : ((x : ℂ) - τ) = ((x - τ : ℝ) : ℂ) := by push_cast; rfl
      simp only [χ]
      rw [a3, chart_ofReal]; simp
    · intro z hz hi
      obtain ⟨b1, b2, b3, -, b5⟩ := hr2 _ (sh z hz).2
      refine ⟨by rw [← add_mem_Om, sub_add_cancel]; exact b1, Or.inl b3, ?_⟩
      rw [sub_add_cancel, b2]
      have := b5.1 (by simpa using hi)
      simp only [fl] at this ⊢; linarith
    · intro z hz hi hmem'
      obtain ⟨b1, b2, b3, -, b5⟩ := hr2 _ (sh z hz).2
      have a1 := hmem'.2.2
      rw [sub_add_cancel, b2] at a1
      have := b5.2 (by simpa using hi)
      simp only [fl] at this a1; linarith
  rcases lt_or_gt_of_ne n1 with h1 | h1
  · -- the upper side
    have h0' : 0 < -1 - τ := by linarith
    have nV2 : -1 - τ ∉ Vx p := fun h => nV ⟨_, h, by ring⟩
    obtain ⟨d, hd, h1', h2⟩ := st_local (J := J) hp hq h0' nV2
    have hmem := st_mem (q := q) (J := J) hp hq h0'
    set x₀ := st p q J (-1 - τ) with hx₀
    obtain ⟨r, hr, g1, g2, g3, g4⟩ := chart_nice (δ₀ := x₀.2) hc hmem.1 hd
    have g5 := chart_sign (δ₀ := x₀.2) hc hmem.1 hd
    set χ := chart c x₀.1 x₀.2 d
    have hO : hh c (x₀.1, x₀.2) ∈ Om c := hh_mem hc hmem.1
    have hMx : MM c (χ 0) = x₀ := by rw [g4]; exact MM_hh hc hmem.1
    have cM : ContinuousAt (fun ξ => MM c (χ ξ)) 0 :=
      ContinuousAt.comp (g := MM c) (f := χ) (by rw [g4]; exact MM_contOn.continuousAt (isOpen_Om.mem_nhds hO)) g3
    have e1 : ∀ᶠ ξ in 𝓝 (0 : ℂ), χ ξ ∈ Om c :=
      g3.eventually_mem (by rw [g4]; exact isOpen_Om.mem_nhds hO)
    have e2 : ∀ᶠ ξ in 𝓝 (0 : ℂ), (MM c (χ ξ) ∈ Reg p q J ↔
        d.1 * ((MM c (χ ξ)).2 - x₀.2) - d.2 * ((MM c (χ ξ)).1 - x₀.1) < 0) := by
      refine cM.tendsto.eventually (p := fun x => x ∈ Reg p q J ↔
        d.1 * (x.2 - x₀.2) - d.2 * (x.1 - x₀.1) < 0) ?_
      rw [hMx]; exact h2
    have e3 : ∀ᶠ ξ in 𝓝 (0 : ℂ), (fl (MM c (χ ξ + 2 * π * I))).2 < 0 := by
      have a1 : χ 0 ∈ Om c := by rw [g4]; exact hO
      have a2 : ContinuousAt (fun ξ => (fl (MM c (χ ξ + 2 * π * I))).2) 0 :=
        (continuous_snd.comp fl_cont).continuousAt.comp (f := fun ξ => MM c (χ ξ + 2 * π * I))
          (ContinuousAt.comp (f := fun ξ => χ ξ + 2 * π * I)
            (MM_contOn.continuousAt (isOpen_Om.mem_nhds (add_mem_Om.2 a1))) (by fun_prop))
      refine a2.eventually (gt_mem_nhds ?_)
      have a3 := depth_add a1
      rw [hMx] at a3
      linarith [hmem.2.1]
    have e4 : ∀ᶠ ξ in 𝓝 (0 : ℂ), sig c p q p' q' J (τ - ξ.re) =
        hh c (x₀.1 + ξ.re * d.1, x₀.2 + ξ.re * d.2) := by
      have a0 : Tendsto (fun ξ : ℂ => -1 - (τ - ξ.re)) (𝓝 0) (𝓝 (-1 - τ)) := by
        have : Continuous fun ξ : ℂ => -1 - (τ - ξ.re) := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [a0.eventually h1', a0.eventually (lt_mem_nhds h0')] with ξ a1 a2
      rw [sig_upper (by linarith), a1]
      congr 1
      ext <;> · simp only; ring
    obtain ⟨r', hr', hr2⟩ := Metric.eventually_nhds_iff_ball.1
      (e1.and (e2.and (e3.and (e4.and g5))))
    have sh : ∀ z ∈ ball (τ : ℂ) (min r r'), τ - z ∈ ball (0 : ℂ) r ∧ τ - z ∈ ball (0 : ℂ) r' := by
      intro z hz
      have : ‖τ - z‖ < min r r' := by rw [norm_sub_rev]; simpa [dist_eq] using hz
      exact ⟨by simpa using this.trans_le (min_le_left _ _),
        by simpa using this.trans_le (min_le_right _ _)⟩
    refine ⟨min r r', lt_min hr hr', fun z => χ (τ - z), ?_, ?_, ?_, ?_, ?_⟩
    · exact g1.comp (by fun_prop) fun z hz => (sh z hz).1
    · intro z hz w hw h
      have := g2 (sh z hz).1 (sh w hw).1 h
      exact sub_right_injective this
    · intro x hx
      have a1 := (hr2 _ (sh x hx).2).2.2.2.1
      have a2 : τ - ((τ : ℂ) - x).re = x := by simp
      rw [a2] at a1
      rw [a1]
      have a3 : ((τ : ℂ) - x) = ((τ - x : ℝ) : ℂ) := by push_cast; rfl
      simp only [χ]
      rw [a3, chart_ofReal]; simp
    · intro z hz hi
      obtain ⟨b1, b2, b3, -, b5⟩ := hr2 _ (sh z hz).2
      refine ⟨b1, ?_, Or.inl b3⟩
      rw [b2]
      exact b5.2 (by simpa using hi)
    · intro z hz hi hmem'
      obtain ⟨b1, b2, b3, -, b5⟩ := hr2 _ (sh z hz).2
      have a1 := hmem'.2.1
      rw [b2] at a1
      have := b5.1 (by simpa using hi)
      linarith
  · -- the segment
    have hpi := Real.pi_pos
    have ct : ContinuousAt (fun z : ℂ => tt c (-(2 * π * I) * z)) τ := by
      have e : (fun z : ℂ => tt c (-(2 * π * I) * z)) =
          fun z => (2 * π * z.im) / (1 - c * (2 * π * z.im)) := by
        ext z; simp [tt]
      rw [e]
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    have t0 : tt c (-(2 * π * I) * τ) = 0 := by simp [tt]
    have im_eq : ∀ z : ℂ, (-(2 * π * I) * z).im = -(2 * π * z.re) := fun z => by simp
    have re_eq : ∀ z : ℂ, (-(2 * π * I) * z).re = 2 * π * z.im := fun z => by simp
    have e1 : ∀ᶠ z in 𝓝 (τ : ℂ), c * (2 * π * z.im) < 1 := by
      have : ContinuousAt (fun z : ℂ => c * (2 * π * z.im)) τ := by fun_prop
      exact this.eventually (gt_mem_nhds (by simp))
    have e2 : ∀ᶠ z in 𝓝 (τ : ℂ), tt c (-(2 * π * I) * z) +
        (-(2 * π * z.re) - tt c (-(2 * π * I) * z) - 2 * π) * (1 + tt c (-(2 * π * I) * z)) < 0 := by
      have : ContinuousAt (fun z : ℂ => tt c (-(2 * π * I) * z) +
        (-(2 * π * z.re) - tt c (-(2 * π * I) * z) - 2 * π) * (1 + tt c (-(2 * π * I) * z))) τ := by
        fun_prop
      refine this.eventually (gt_mem_nhds ?_)
      simp only [t0, ofReal_re]; nlinarith
    have e3 : ∀ᶠ z in 𝓝 (τ : ℂ), tt c (-(2 * π * I) * z) < -(2 * π * z.re) := by
      refine ct.eventually_lt (by fun_prop) ?_
      rw [t0, ofReal_re]; nlinarith
    have e4 : ∀ᶠ z in 𝓝 (τ : ℂ), -1 < z.re ∧ z.re < 0 := by
      refine continuous_re.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ?_)
      exact ⟨by simpa using h1, by simpa using h0⟩
    obtain ⟨r, hr, hr2⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and (e3.and e4)))
    have hne : -(2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    refine ⟨r, hr, fun z => -(2 * π * I) * z, by fun_prop,
      fun z _ w _ h => mul_left_cancel₀ hne h, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨-, -, -, b1, b2⟩ := hr2 _ hx
      rw [ofReal_re] at b1 b2
      rw [sig_edge hp' b1.le b2.le]
    · intro z hz hi
      obtain ⟨b1, b2, b3, -⟩ := hr2 _ hz
      have hO : -(2 * π * I) * z ∈ Om c := ⟨by rw [re_eq]; positivity, by rw [re_eq]; exact b1⟩
      have ht := tt_pos hO
      refine ⟨hO, Or.inl ?_, Or.inl ?_⟩
      · simp only [MM]
        rw [im_eq]
        have : 1 + (-(2 * π * z.re) - tt c (-(2 * π * I) * z) - 2 * π) *
            (1 + tt c (-(2 * π * I) * z)) / tt c (-(2 * π * I) * z) =
          (tt c (-(2 * π * I) * z) + (-(2 * π * z.re) - tt c (-(2 * π * I) * z) - 2 * π) *
            (1 + tt c (-(2 * π * I) * z))) / tt c (-(2 * π * I) * z) := by
          rw [add_div, div_self ht.ne']
        rw [this]; exact div_neg_of_neg_of_pos b2 ht
      · rw [MM_add hO]
        simp only [MM, fl]
        rw [im_eq]
        have : 1 - (1 + (-(2 * π * z.re) - tt c (-(2 * π * I) * z) - 2 * π) *
            (1 + tt c (-(2 * π * I) * z)) / tt c (-(2 * π * I) * z) +
            2 * π * (1 + tt c (-(2 * π * I) * z)) / tt c (-(2 * π * I) * z)) =
          (tt c (-(2 * π * I) * z) - -(2 * π * z.re)) *
            ((1 + tt c (-(2 * π * I) * z)) / tt c (-(2 * π * I) * z)) := by ring
        rw [this]
        exact mul_neg_of_neg_of_pos (by linarith) (by positivity)
    · intro z hz hi hmem'
      have := hmem'.1.1
      rw [re_eq] at this
      nlinarith

/-- The cut strip satisfies all hypotheses of the boundary theory. -/
theorem cutDomain (hc : 0 ≤ c) (hp : Exh p) (hq : Exh q) (hp' : Exh p') (hq' : Exh q') :
    CutDomain (Dom c p q p' q' J) (sig c p q p' q' J) (Ex p p') where
  isOpen := isOpen_Dom
  simply := isSimplyConnected_Dom hc hp hq hp' hq'
  re_pos := fun _ hz => hz.1.1
  cont := sig_cont hc hp hq hp' hq'
  inj := sig_inj hc hp hq hp' hq'
  tendsto := sig_tendsto hp hq hp' hq'
  closure_subset := Dom_closure hp hq hp' hq'
  notMem := sig_notMem hc hp hq hp' hq'
  countable := countable_Ex
  regular := fun _ hτ => sig_regular hc hp hq hp' hq' hτ

end ConstantinescuSewing
