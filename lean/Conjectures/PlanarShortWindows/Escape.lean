import Conjectures.PlanarShortWindows.Joint
import Conjectures.PlanarShortWindows.Limit
import Conjectures.PlanarShortWindows.Sites

/-! # The random number of crossings

`J = Cnt r G` is close to a geometric variable, and events of small probability at every deterministic
crossing index keep a small probability at the index `J`. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

lemma measurable_unvG (G : ℝ) (V : Finset Site) (P : Finset Site → Prop) :
    MeasurableSet {ω | P (unvG G V ω)} :=
  meas_at (measurable_tau G) (P := fun k ω => P (unv V k ω)) fun k => ((dep_unv V k).comp P).measurableSet

lemma meas_mis_Cnt (r G : ℝ) (V : Finset Site) (Q : ℕ → Finset Site → Prop) :
    MeasurableSet {ω | Q (Cnt r G ω) (mis r V (Cnt r G ω) ω)} :=
  meas_at (measurable_Cnt r G) (P := fun k ω => Q k (mis r V k ω)) fun k => meas_mis r V k (Q k)

lemma Pr_biUnion {β : Type*} (s : Finset β) (A : β → Set Steps) : Pr (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, Pr (A i) :=
  measureReal_biUnion_finset_le s A

section
variable {r G : ℝ} (hr : 2 ≤ r) (hrG : 2 * r + 1 ≤ G) (hd : 2 * eps r ≤ al G - al (2 * r))
include hr hrG hd

/-- Summing the escape estimate over crossing indices. -/
lemma escape_sum {a b : ℕ} (ha : 1 ≤ a) (V : Finset Site) (Q : ℕ → Finset Site → Prop) :
    Pr {ω | a ≤ Cnt r G ω ∧ Cnt r G ω < b ∧ Q (Cnt r G ω) (mis r V (Cnt r G ω) ω)} ≤
      (1 - lamL r G) * ∑ E ∈ Finset.Ico a b, Pr {ω | Q E (mis r V E ω)} := by
  refine (Pr_mono (B := ⋃ E ∈ Finset.Ico a b, {ω | Cnt r G ω = E ∧ Q E (mis r V E ω)}) ?_).trans
    ((Pr_biUnion _ _).trans ?_)
  · rintro ω ⟨h1, h2, h3⟩
    exact mem_biUnion (Finset.mem_Ico.2 ⟨h1, h2⟩) ⟨rfl, h3⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun E hE =>
      escape_le hr hrG hd (ha.trans (Finset.mem_Ico.1 hE).1) V (Q E)

/-- The same with a random set of sites. -/
lemma escape_sum_joint (m : ℕ) {a b : ℕ} (ha : 1 ≤ a) (Q : ℕ → Finset Site → Finset Site → Prop) :
    PP {p | a ≤ Cnt r G p.2 ∧ Cnt r G p.2 < b ∧
      Q (Cnt r G p.2) (rng m p.1) (mis r (rng m p.1) (Cnt r G p.2) p.2)} ≤
      (1 - lamL r G) * ∑ E ∈ Finset.Ico a b, PP {p | Q E (rng m p.1) (mis r (rng m p.1) E p.2)} := by
  have hq : ∀ E V, MeasurableSet {ω | Q E V (mis r V E ω)} := fun E V => meas_mis r V E (Q E V)
  refine (PP_rng_le m (Q := fun V ω => a ≤ Cnt r G ω ∧ Cnt r G ω < b ∧
    Q (Cnt r G ω) V (mis r V (Cnt r G ω) ω)) (fun V => meas_mis_Cnt r G V fun E T => a ≤ E ∧ E < b ∧ Q E V T)
    (f := fun V => (1 - lamL r G) * ∑ E ∈ Finset.Ico a b, Pr {ω | Q E V (mis r V E ω)})
    fun η => escape_sum hr hrG hd ha _ fun E T => Q E (rng m η) T).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_finsetSum _ fun E _ => int_rng m fun V => Pr {ω | Q E V (mis r V E ω)}]
  congr 1
  exact Finset.sum_congr rfl fun E _ => (PP_rng m (hq E)).symm

end

lemma lam_le {r G : ℝ} (hr : 0 ≤ r) (hD : 0 < al G - al r) : 0 ≤ 1 - lamL r G := by
  unfold lamL
  by_cases h : r = 0
  · subst h
    have h1 : al (2 * 0) = al 0 := by simp
    have h2 : eps 0 = 0 := by simp [eps]
    rw [h1, h2]; simp only [sub_zero]; rw [div_self hD.ne']; simp
  · have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
    have := al_mono hr' (by linarith : r ≤ 2 * r)
    have he := eps_nonneg hr
    rw [sub_nonneg, div_le_one hD]; linarith

section
variable {ι : Type*} {l : Filter ι} {r G : ι → ℝ}

/-- **The law of the number of crossings**, uniformly over all indices. -/
lemma cnt_bounds (h : Wide l r G) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in l, ∀ k : ℕ,
    Real.exp (-((1 + δ) * k * (cc / (2 * Real.log (G i))))) ≤ Pr {ω | k + 1 ≤ Cnt (r i) (G i) ω} ∧
    Pr {ω | k + 1 ≤ Cnt (r i) (G i) ω} ≤ Real.exp (-((1 - δ) * k * (cc / (2 * Real.log (G i))))) := by
  have hc := cc_pos
  have hHi := h.H_top.inv_tendsto_atTop
  have hl0 : Tendsto (fun i => 1 - lamL (r i) (G i)) l (𝓝 0) := by
    have := h.lamL_lim.mul hHi
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [h.H_top.eventually_gt_atTop 0] with i hi
    have h0 : Real.log (G i) ≠ 0 := (show 0 < Real.log (G i) by linarith).ne'
    simp only [Pi.inv_apply]; field_simp
  have h1 : Tendsto (fun i => 2 * Real.log (G i) * (1 - lamL (r i) (G i)) / (1 - (1 - lamL (r i) (G i)))) l (𝓝 cc) := by
    have := h.lamL_lim.div (hl0.const_sub 1) (by norm_num)
    rw [sub_zero, div_one] at this; exact this
  filter_upwards [h.ev, h.H_top.eventually_gt_atTop 0,
    ev_le_of_lim h1 (show cc < (1 + δ) * cc by nlinarith),
    ev_ge_of_lim h.lamU_lim (show (1 - δ) * cc < cc by nlinarith),
    hl0.eventually_lt_const one_pos] with i ⟨e1, e2, e3, e4, e5, e6, e7⟩ hH h2 h3 h4 k
  have hr : 2 ≤ r i := by linarith
  set H := 2 * Real.log (G i)
  set a := 1 - lamL (r i) (G i) with ha
  have ha0 : 0 ≤ a := lam_le (by linarith) e3
  constructor
  · have h5 := Pr_Cnt_ge hr e2 e4 (Nat.le_add_left 1 k)
    rw [Nat.add_sub_cancel] at h5
    refine le_trans ?_ h5
    have h6 := le_one_sub_pow ha0 h4 k
    rw [div_one] at h6
    rw [show lamL (r i) (G i) = 1 - a by rw [ha]; ring]
    refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) h6
    rw [show (1 + δ) * (k : ℝ) * (cc / H) = k * ((1 + δ) * cc / H) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [le_div_iff₀ hH]
    calc _ = H * a / (1 - a) := by ring
      _ ≤ _ := h2
  · have h5 := Pr_Cnt_le hr e2 e4 (Nat.le_add_left 1 k)
    rw [Nat.add_sub_cancel] at h5
    refine h5.trans ?_
    have h7 : 0 ≤ lamU (r i) (G i) := e7.trans (by
      unfold lamL lamU
      have := eps_nonneg (r := r i) (by linarith)
      gcongr; linarith)
    have h6 := one_sub_pow_le (x := 1 - lamU (r i) (G i)) (by linarith) k
    rw [sub_sub_cancel] at h6
    refine h6.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    rw [show (1 - δ) * (k : ℝ) * (cc / H) = k * ((1 - δ) * cc / H) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [div_le_iff₀ hH]; linarith

/-- **Events at the random index.** -/
lemma random_index (h : Wide l r G) (m : ι → ℕ) {Q : ι → ℕ → Finset Site → Finset Site → Prop}
    (hQ : ∀ A : ℝ, 0 < A → ∀ k : ι → ℕ, (∀ i, 1 ≤ k i) → (∀ᶠ i in l, (k i : ℝ) ≤ A * (2 * Real.log (G i))) →
      Tendsto (fun i => PP {p | Q i (k i) (rng (m i) p.1) (mis (r i) (rng (m i) p.1) (k i) p.2)}) l (𝓝 0)) :
    Tendsto (fun i => PP {p | 1 ≤ Cnt (r i) (G i) p.2 ∧ Q i (Cnt (r i) (G i) p.2) (rng (m i) p.1)
      (mis (r i) (rng (m i) p.1) (Cnt (r i) (G i) p.2) p.2)}) l (𝓝 0) := by
  have hc := cc_pos
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (PP_nonneg _), fun a ha => ?_⟩
  -- the cut-off
  obtain ⟨A, hA, hA2⟩ : ∃ A : ℝ, 0 < A ∧ Real.exp (-(A * cc / 2)) < a / 4 := by
    have : Tendsto (fun A : ℝ => Real.exp (-(A * cc / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_id.atTop_mul_const hc).atTop_div_const two_pos)
    obtain ⟨A, h1, h2⟩ := ((this.eventually_lt_const (by positivity : 0 < a / 4)).and (eventually_gt_atTop 0)).exists
    exact ⟨A, h2, h1⟩
  let N : ι → ℕ := fun i => ⌈A * (2 * Real.log (G i))⌉₊
  let g : ι → ℕ → ℝ := fun i k => PP {p | Q i k (rng (m i) p.1) (mis (r i) (rng (m i) p.1) k p.2)}
  have hmax : ∀ i, ∃ k ∈ Finset.Icc 1 (N i + 1), ∀ j ∈ Finset.Icc 1 (N i + 1), g i j ≤ g i k := fun i =>
    Finset.exists_max_image _ (g i) ⟨1, by simp⟩
  choose k hk1 hk2 using hmax
  have hN : ∀ᶠ i in l, ((N i + 1 : ℕ) : ℝ) ≤ (A + 1) * (2 * Real.log (G i)) := by
    filter_upwards [h.H_top.eventually_ge_atTop 2] with i hi
    have := Nat.ceil_lt_add_one (a := A * (2 * Real.log (G i))) (by positivity)
    push_cast; simp only [N]; linarith
  have hlim := hQ (A + 1) (by linarith) k (fun i => (Finset.mem_Icc.1 (hk1 i)).1) (by
    filter_upwards [hN] with i hi
    exact le_trans (Nat.cast_le.2 (Finset.mem_Icc.1 (hk1 i)).2) hi)
  have hprod : Tendsto (fun i => 2 * Real.log (G i) * (1 - lamL (r i) (G i)) * (A + 1) * g i (k i)) l (𝓝 0) := by
    have := (h.lamL_lim.mul_const (A + 1)).mul hlim; simpa using this
  filter_upwards [h.ev, cnt_bounds h (show (0 : ℝ) < 1 / 2 by norm_num), hN, h.H_top.eventually_gt_atTop 0,
    hprod.eventually_lt_const (half_pos ha)] with i ⟨e1, e2, e3, e4, _⟩ h1 h2 hH h3
  have hr : 2 ≤ r i := by linarith
  have hl0 : 0 ≤ 1 - lamL (r i) (G i) := lam_le (by linarith) e3
  calc _ ≤ PP ({p | 1 ≤ Cnt (r i) (G i) p.2 ∧ Cnt (r i) (G i) p.2 < N i + 1 ∧
        Q i (Cnt (r i) (G i) p.2) (rng (m i) p.1) (mis (r i) (rng (m i) p.1) (Cnt (r i) (G i) p.2) p.2)} ∪
        {p | p.2 ∈ {ω | N i + 1 ≤ Cnt (r i) (G i) ω}}) := PP_mono fun p hp => by
          by_cases hc : Cnt (r i) (G i) p.2 < N i + 1
          · exact Or.inl ⟨hp.1, hc, hp.2⟩
          · exact Or.inr (not_lt.1 hc)
    _ ≤ (1 - lamL (r i) (G i)) * ∑ E ∈ Finset.Ico 1 (N i + 1), g i E +
        Pr {ω | N i + 1 ≤ Cnt (r i) (G i) ω} :=
      (PP_union _ _).trans (add_le_add (escape_sum_joint hr e2 e4 (m i) le_rfl (Q i))
        (PP_snd (measurable_Cnt _ _ (MeasurableSet.of_discrete (s := Ici (N i + 1))))).le)
    _ ≤ (1 - lamL (r i) (G i)) * (((N i + 1 : ℕ) : ℝ) * g i (k i)) + a / 4 := by
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hl0) ((h1 (N i)).2.trans (le_trans ?_ hA2.le))
      · refine (Finset.sum_le_sum fun E hE => hk2 i E ?_).trans ?_
        · have := Finset.mem_Ico.1 hE; exact Finset.mem_Icc.2 ⟨this.1, this.2.le⟩
        · rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (PP_nonneg _)
          rw [Nat.card_Ico]; push_cast; linarith
      · refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have h5 : A * (2 * Real.log (G i)) ≤ N i := Nat.le_ceil _
        have := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ cc / (2 * Real.log (G i)) / 2)
        have h0 : Real.log (G i) ≠ 0 := (show 0 < Real.log (G i) by linarith).ne'
        calc A * cc / 2 = A * (2 * Real.log (G i)) * (cc / (2 * Real.log (G i)) / 2) := by field_simp
          _ ≤ _ := this
          _ = _ := by ring
    _ ≤ 2 * Real.log (G i) * (1 - lamL (r i) (G i)) * (A + 1) * g i (k i) + a / 4 := by
      have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (PP_nonneg
        {p | Q i (k i) (rng (m i) p.1) (mis (r i) (rng (m i) p.1) (k i) p.2)})) hl0
      refine add_le_add_left (h5.trans (le_of_eq ?_)) _
      simp only [g]; ring
    _ < a := by linarith

end
end PlanarShortWindows
