import Conjectures.UniquenessThresholdSpanningTrees.CrossLaw
import Conjectures.UniquenessThresholdSpanningTrees.FaceUnique
import Conjectures.UniquenessThresholdSpanningTrees.Upper
import Conjectures.UniquenessThresholdSpanningTrees.LowerBound
import Conjectures.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.HarrisInequality

/-!
# Several clusters at the critical value

`pS R` is the number `p_*` of the written proof. This file contains (5.2) and Lemma 9, and the
theorem `uic_iff`: there is exactly one infinite cluster if and only if `p > p_*`.
-/

open MeasureTheory Set
open scoped ENNReal Topology
open WiredMinimalSpanningForestEnds (Labels law openGraph)
open MinimalSpanningForests (ltr shift law_shift law_closed measure_inter_of_disjoint reach_induction
  OneInfinite)

namespace UniquenessThresholdSpanningTrees

variable {R : ℕ} {p : ℝ}

/-! ## The deterministic part of Lemma 9 -/

/-- The bridges that do not belong to the sheet `Λ`, and the bridges in the part `i` at the edge
`⟨η⟩`, without the bridges of this edge. -/
def Si (i : Z3) : Set G := {x | x ∈ Sh → (∀ v, ret x ≠ et v) ∧ qq (ret x) = i}

lemma compl_subset_Si (i : Z3) : (Sh : Set G)ᶜ ⊆ Si i := fun _ h h' ↦ (h h').elim

lemma gL_mem_Si {z : L} (hz : ∀ v, z ≠ et v) : gL z ∈ Si (qq z) := fun _ ↦ by
  rw [ret_gL]; exact ⟨hz, rfl⟩

/-- The path is in the part `i`, or in the bush of one of the two faces, which it entered from the
part `i`. -/
def En (ω : Om R) (p : ℝ) (i : Z3) (x : G) : Prop :=
  (lab x ≠ ve 1 ∧ lab x ≠ ve (om 1) ∧ ∀ z, ve z = lab x → qq z = i) ∨
  (lab x = ve 1 ∧ ∃ c, pt true c = i ∧ (hb (Sh : Set G)ᶜ ω p).Reachable (gL (jL c)) x) ∨
  (lab x = ve (om 1) ∧ ∃ c, pt false c = i ∧
    (hb (Sh : Set G)ᶜ ω p).Reachable (gL (om 1 * jL c)) x)

lemma En.enter {ω : Om R} {z : L} {i : Z3} (hz : qq z = i) : En ω p i (gL z) := by
  rw [En, lab_gL]
  by_cases h1 : ve z = ve 1
  · obtain ⟨c, hc⟩ := ve_eq.1 h1.symm
    rw [one_mul] at hc
    exact Or.inr (Or.inl ⟨h1, c, by rw [← qq_jL, ← hc, hz], by rw [← hc]⟩)
  · by_cases h2 : ve z = ve (om 1)
    · obtain ⟨c, hc⟩ := ve_eq.1 h2.symm
      exact Or.inr (Or.inr ⟨h2, c, by rw [← qq_om_mul_jL, ← hc, hz], by rw [← hc]⟩)
    · refine Or.inl ⟨h1, h2, fun z' hz' ↦ ?_⟩
      by_contra hq
      rcases ve_of_qq_ne hz' (by rwa [hz]) with h3 | h3
      exacts [h1 (hz'.symm.trans h3), h2 (hz'.symm.trans h3)]

lemma lab_eq_la (x : G) : la 1 x = lab x := by rw [la, inv_one, one_mul]

lemma Qc_one : Qc 1 = (Sh : Set G)ᶜ := by
  ext x; change ¬ _ ↔ ¬ _; rw [inv_one, one_mul]; rfl

lemma Qc_wG : Qc wG = (Sh : Set G)ᶜ := by
  ext x; change ¬ _ ↔ ¬ _
  rw [Subgroup.mul_mem_cancel_left _ (inv_mem (show wG ∈ Sh from gL_mem _))]; rfl

lemma lab_of_reachable {ω : Om R} {x y : G} (h : (hb (Sh : Set G)ᶜ ω p).Reachable x y) :
    lab y = lab x := by
  have hc := closed_la 1 (lab x)
  rw [Qc_one] at hc
  have := (hb_local hc (ω' := ω) (fun _ _ ↦ rfl) (lab_eq_la x) h).1
  rw [← lab_eq_la y]; exact this

/-- **The deterministic part of Lemma 9.** -/
theorem sig_of_events {ω : Om R} (hI : ∀ i, sep (Si i) ω p 1 wG)
    (hb0 : ∀ v, ¬ (openGraph ω p).Adj (gL (et v)) (gL (et v) * wG))
    (h1 : ω ∉ Cr R p 1 true) (h2 : ω ∉ Cr R p wG false) : Sig ω p 1 := by
  intro u v hu hv gu gv hr
  rw [one_mul] at hv
  have hm := fun i ↦ hb_mono (compl_subset_Si i) ω p
  have l1 : ∀ g, fc g = fc 1 → lab g = ve 1 := fun g hg ↦ by
    rw [lab_fc hg, ← map_one gL, lab_gL]
  have l2 : ∀ g, fc g = fc wG → lab g = ve (om 1) := fun g hg ↦ by rw [lab_fc hg, wG, lab_gL]
  -- a passage of the first face in different parts touches the large cluster
  have c1 : ∀ c c', pt true c ≠ pt true c' →
      (hb (Sh : Set G)ᶜ ω p).Reachable (gL (jL c)) (gL (jL c')) →
      ∃ g, fc g = fc 1 ∧ good ω p g ∧ (hb (Sh : Set G)ᶜ ω p).Reachable (gL (jL c)) g := by
    intro c c' hcc hr
    by_contra hcon
    push Not at hcon
    refine h1 (mem_Cr.2 ⟨c, c', hcc, ?_, ?_⟩)
    · rw [Qc_one, one_mul, one_mul, ← gL_jL, ← gL_jL]; exact hr
    · rw [Qc_one, one_mul, ← gL_jL]; exact hcon
  have c2 : ∀ c c', pt false c ≠ pt false c' →
      (hb (Sh : Set G)ᶜ ω p).Reachable (gL (om 1 * jL c)) (gL (om 1 * jL c')) →
      ∃ g, fc g = fc wG ∧ good ω p g ∧
        (hb (Sh : Set G)ᶜ ω p).Reachable (gL (om 1 * jL c)) g := by
    intro c c' hcc hr
    by_contra hcon
    push Not at hcon
    rw [map_mul, map_mul, gL_jL, gL_jL] at hr
    rw [map_mul, gL_jL] at hcon
    refine h2 (mem_Cr.2 ⟨c, c', hcc, ?_, ?_⟩)
    · rw [Qc_wG]; exact hr
    · rw [Qc_wG]; exact hcon
  have key : ∀ x, (hb univ ω p).Reachable u x →
      (∃ g, fc g = fc 1 ∧ good ω p g ∧ (hb (Sh : Set G)ᶜ ω p).Reachable g x) ∨
      (∃ i, ∃ g, fc g = fc 1 ∧ good ω p g ∧ (hb (Si i) ω p).Reachable g x ∧ En ω p i x) := by
    intro x hx
    refine reach_induction (P := fun x ↦
      (∃ g, fc g = fc 1 ∧ good ω p g ∧ (hb (Sh : Set G)ᶜ ω p).Reachable g x) ∨
      (∃ i, ∃ g, fc g = fc 1 ∧ good ω p g ∧ (hb (Si i) ω p).Reachable g x ∧ En ω p i x))
      ?_ hx (Or.inl ⟨u, hu, gu, .rfl⟩)
    intro x y hxy hS
    rcases al_cases 1 hxy.2 with ha | ⟨z, s, hs, hx, hy⟩
    · rw [Qc_one] at ha
      have hadj : (hb (Sh : Set G)ᶜ ω p).Reachable x y := SimpleGraph.Adj.reachable ⟨hxy.1, ha⟩
      have hl := lab_of_reachable hadj
      rcases hS with ⟨g, h3, h4, h5⟩ | ⟨i, g, h3, h4, h5, h6⟩
      · exact Or.inl ⟨g, h3, h4, h5.trans hadj⟩
      · refine Or.inr ⟨i, g, h3, h4, h5.trans (hadj.mono (hm i)), ?_⟩
        rw [En, hl]
        exact h6.imp_right (Or.imp (fun ⟨a, c, b, d⟩ ↦ ⟨a, c, b, d.trans hadj⟩)
          fun ⟨a, c, b, d⟩ ↦ ⟨a, c, b, d.trans hadj⟩)
    · rw [one_mul] at hx hy
      subst hx hy
      have hg : ∃ g, fc g = fc 1 ∧ good ω p g ∧ (hb (Si (qq z)) ω p).Reachable g (gL z) := by
        rcases hS with ⟨g, h3, h4, h5⟩ | ⟨i, g, h3, h4, h5, h6⟩
        · exact ⟨g, h3, h4, h5.mono (hm _)⟩
        · by_cases hi : qq z = i
          · rw [hi]; exact ⟨g, h3, h4, h5⟩
          rw [En, lab_gL] at h6
          rcases h6 with ⟨-, -, h6⟩ | ⟨h6, c, hc, h7⟩ | ⟨h6, c, hc, h7⟩
          · exact (hi (h6 z rfl)).elim
          · obtain ⟨d, hd⟩ := ve_eq.1 h6.symm
            rw [one_mul] at hd
            rw [hd] at h7
            obtain ⟨g', h8, h9, h10⟩ := c1 c d (by rw [hc, ← qq_jL, ← hd]; exact fun h ↦ hi h.symm) h7
            rw [← hd] at h7
            exact ⟨g', h8, h9, (h10.symm.trans h7).mono (hm _)⟩
          · obtain ⟨d, hd⟩ := ve_eq.1 h6.symm
            rw [hd] at h7
            obtain ⟨g', h8, h9, h10⟩ := c2 c d
              (by rw [hc, ← qq_om_mul_jL, ← hd]; exact fun h ↦ hi h.symm) h7
            rw [← hd] at h7
            exact (hI i g g' h3 h8 h4 h9 (h5.trans ((h7.symm.trans h10).mono (hm i)))).elim
      obtain ⟨g, h3, h4, h5⟩ := hg
      refine Or.inr ⟨qq z, g, h3, h4, h5.trans (SimpleGraph.Adj.reachable ⟨hxy.1, ?_⟩),
        En.enter (qq_mul_om z s)⟩
      rcases hs with rfl | rfl
      · refine Or.inr (Or.inl ⟨by rw [map_mul]; rfl, gL_mem_Si fun v hv ↦ hb0 v ?_⟩)
        have := hxy.1; rwa [map_mul, hv] at this
      · have e : gL z = gL (z * om (-1)) * wG := by
          rw [wG, ← map_mul, om_neg, inv_mul_cancel_right]
        refine Or.inr (Or.inr ⟨e, ?_⟩)
        have := gL_mem_Si (z := z * om (-1)) fun v hv ↦ hb0 v (by
          have := hxy.1.symm
          rw [← hv, ← e]; exact this)
        rwa [qq_mul_om] at this
  rcases key v hr with ⟨g, h3, -, h5⟩ | ⟨i, g, h3, h4, h5, -⟩
  · have := lab_of_reachable h5
    rw [l1 g h3, l2 v hv] at this
    exact ve_om_ne_one (by decide) this
  · exact hI i g v h3 hv h4 gv h5

/-! ## The probability -/

/-- The three parts at an edge. -/
def II (R : ℕ) (p : ℝ) (i : Z3) : Set (Om R) := {ω | sep (Si i) ω p 1 wG}

lemma aa_le_II (i : Z3) : aa R p ≤ law (Gr R) (II R p i) := by
  obtain ⟨u, hu⟩ : ∃ u : Z3, u ≠ i := by revert i; decide
  rw [← law_Is p (et u)]
  refine measure_mono fun ω (hω : sep _ ω p _ _) ↦ ?_
  have h1 : fc (gL (et u)) = fc 1 := by
    rw [← map_one gL]; refine fc_gL.2 ?_
    have := ve_mul_et 1 u; rwa [one_mul] at this
  have h2 : fc (gL (et u * om 1)) = fc wG := by
    refine fc_gL.2 ?_
    have := ve_mul_et_om 1 u; rwa [one_mul, one_mul] at this
  refine (sep_congr h1 h2).1 (sep_mono (S' := br (et u)) (fun x (hx : x ∈ Si i) hS ↦ ?_) hω)
  obtain ⟨h3, h4⟩ := hx hS
  refine ⟨?_, fun v hv ↦ h3 (u * v) ?_⟩
  · rw [← map_inv, qq_et_mul, h4]; exact fun h ↦ hu (inv_mul_eq_one.1 h)
  · rw [map_mul, ← hv, mul_inv_cancel_left]

/-- The bridges of the edge `⟨η⟩`. -/
def b0 (R : ℕ) : Set (Gr R).edgeSet := {e | ∃ v, e = bE R (gL (et v))}

lemma hb_congr_b0 {S : Set G} (hS : ∀ v, gL (et v) ∉ S) {ω ω' : Om R}
    (h : ∀ e ∈ (b0 R)ᶜ, ω e = ω' e) : hb S ω p = hb S ω' p := by
  ext x y
  rw [hb_adj, hb_adj]
  refine and_congr_left fun ha ↦ openGraph_congr fun h' ↦ h _ ?_
  rintro ⟨v, hv⟩
  have hv : s(x, y) = s(gL (et v), gL (et v) * wG) := congrArg Subtype.val hv
  rcases ha with ha | ⟨rfl, hx⟩ | ⟨rfl, hy⟩
  · have := ad_fc ha
    rcases Sym2.eq_iff.1 hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [fc_wG_ne _ this, fc_wG_ne _ this.symm]
  · have e : bE R x = bE R (gL (et v)) := Subtype.ext hv
    exact hS v (bE_inj e ▸ hx)
  · have e : bE R y = bE R (gL (et v)) := Subtype.ext (Sym2.eq_swap.trans hv)
    exact hS v (bE_inj e ▸ hy)

lemma good_congr_b0 {ω ω' : Om R} (h : ∀ e ∈ (b0 R)ᶜ, ω e = ω' e) (x : G) :
    good ω p x ↔ good ω' p x := by
  unfold good; rw [hb_congr_b0 (fun _ ↦ notMem_empty _) h]

lemma II_dependsOn (i : Z3) : DependsOn (· ∈ II R p i) (b0 R)ᶜ := by
  intro ω ω' h
  have h1 := hb_congr_b0 (p := p) (S := Si i) (fun v hv ↦ (hv (gL_mem _)).1 v (ret_gL _)) h
  change sep _ ω p 1 wG = sep _ ω' p 1 wG
  unfold sep
  rw [h1]
  simp only [good_congr_b0 h]

lemma Cr_dependsOn {g : G} (hg : Qc g = (Sh : Set G)ᶜ) (t : Bool) :
    DependsOn (· ∈ Cr R p g t) (b0 R)ᶜ := by
  intro ω ω' h
  have h1 := hb_congr_b0 (p := p) (S := (Sh : Set G)ᶜ) (fun v hv ↦ hv (gL_mem _)) h
  change (ω ∈ Cr R p g t) = (ω' ∈ Cr R p g t)
  refine propext ?_
  rw [mem_Cr, mem_Cr, hg, h1]
  simp only [good_congr_b0 h]

/-- The events are increasing functions of the labels. -/
lemma II_upper (i : Z3) : IsUpperSet (II R p i) := by
  intro ω ω' h hω
  have h1 : ∀ S, hb S ω' p ≤ hb S ω p := fun S x y hxy ↦
    ⟨⟨hxy.1.1, (Subtype.coe_le_coe.2 (h _)).trans hxy.1.2⟩, hxy.2⟩
  have h2 : ∀ x, good ω' p x → good ω p x := fun x hx ↦ hx.mono fun _ hy ↦ hy.mono (h1 ∅)
  exact fun u v hu hv gu gv hr ↦ hω u v hu hv (h2 u gu) (h2 v gv) (hr.mono (h1 _))

lemma harris {A B : Set (Om R)} (hA : IsUpperSet A) (hB : IsUpperSet B) (hAm : MeasurableSet A)
    (hBm : MeasurableSet B) :
    (law (Gr R)).real A * (law (Gr R)).real B ≤ (law (Gr R)).real (A ∩ B) :=
  AhlbergHoffman.Strict.Percolation.infinitePi_harris
    (fun _ : (Gr R).edgeSet ↦ (volume : Measure unitInterval)) hA hB hAm hBm

lemma cube_le_real : (aa R p).toReal ^ 3 ≤ (law (Gr R)).real (⋂ i, II R p i) := by
  have hm : ∀ i, MeasurableSet (II R p i) := fun i ↦ measurableSet_sep _ _ _ _
  have h1 : ∀ i, (aa R p).toReal ≤ (law (Gr R)).real (II R p i) := fun i ↦
    ENNReal.toReal_mono (measure_ne_top _ _) (aa_le_II i)
  have e : ⋂ i, II R p i = II R p 1 ∩ (II R p gn ∩ II R p gn⁻¹) := by
    ext ω
    simp only [mem_iInter, mem_inter_iff]
    refine ⟨fun h ↦ ⟨h _, h _, h _⟩, fun ⟨h1, h2, h3⟩ i ↦ ?_⟩
    rcases z3_cases i with rfl | rfl | rfl
    exacts [h1, h2, h3]
  have h2 := harris (II_upper gn) (II_upper gn⁻¹) (hm _) (hm _)
  have h3 := harris (II_upper 1) ((II_upper gn).inter (II_upper gn⁻¹)) (hm _) ((hm _).inter (hm _))
  have h0 : 0 ≤ (aa R p).toReal := ENNReal.toReal_nonneg
  rw [e]
  refine le_trans ?_ h3
  calc (aa R p).toReal ^ 3 = (aa R p).toReal * ((aa R p).toReal * (aa R p).toReal) := by ring
    _ ≤ _ := mul_le_mul (h1 _) ((mul_le_mul (h1 _) (h1 _) h0 measureReal_nonneg).trans h2)
        (mul_nonneg h0 h0) measureReal_nonneg

lemma ch_real_le (hM : Big R) : (ch R).toReal ≤ 1 / 10 ^ 20 := by
  obtain ⟨q, h0, hq, hq8⟩ := q8_real R
  have hs := q8_small hM hq8
  rw [ch, hq, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofNat]
  calc 2 * q ^ 4 ≤ 2 * (1 / 10 ^ 12) ^ 4 := by gcongr
    _ ≤ _ := by norm_num

/-- **Lemma 9**, the quantitative part: if `a(p) ≥ 1 / (4 n^2)` and `(1 - p)^3 ≤ 1 / 33`, then an
edge separates with positive probability. -/
theorem law_Sig_pos (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p < 1) (h3 : (1 - p) ^ 3 ≤ 1 / 33)
    (ha : ENNReal.ofReal (1 / (4 * (nn : ℝ) ^ 2)) ≤ aa R p) :
    (1 - p) ^ 3 * ((1 / (4 * (nn : ℝ) ^ 2)) ^ 3 - 2 * (ch R).toReal) ≤
      (law (Gr R)).real {ω | Sig ω p 1} := by
  have ha' : 1 / (4 * (nn : ℝ) ^ 2) ≤ (aa R p).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 ha
  let B : Set (Om R) := (⋂ i, II R p i) \ (Cr R p 1 true ∪ Cr R p wG false)
  have hBm : MeasurableSet B := (MeasurableSet.iInter fun i ↦ measurableSet_sep _ _ _ _).diff
    ((measurableSet_Cr _ _).union (measurableSet_Cr _ _))
  have hCr : ∀ g t, (law (Gr R)).real (Cr R p g t) ≤ (ch R).toReal := fun g t ↦ by
    refine ENNReal.toReal_mono (ch_ne_top R) ((law_Cr_le hM h0 h1.le h3 (ae_Un hM h0 h1.le) g t).trans ?_)
    rw [half_rpow_eps]
  have hB : (1 / (4 * (nn : ℝ) ^ 2)) ^ 3 - 2 * (ch R).toReal ≤ (law (Gr R)).real B := by
    have h4 := cube_le_real (R := R) (p := p)
    have h5 : (1 / (4 * (nn : ℝ) ^ 2)) ^ 3 ≤ (aa R p).toReal ^ 3 := by gcongr
    have h6 := measureReal_union_le (μ := law (Gr R)) (Cr R p 1 true) (Cr R p wG false)
    have h7 := le_measureReal_sdiff (μ := law (Gr R)) (s₁ := ⋂ i, II R p i)
      (s₂ := Cr R p 1 true ∪ Cr R p wG false)
    have := hCr 1 true
    have := hCr wG false
    change _ ≤ (law (Gr R)).real (_ \ _)
    linarith
  have hinj : Function.Injective fun v : Z3 ↦ bE R (gL (et v)) := fun u v h ↦
    et_inj.1 (gL_injective (bE_inj h))
  let D : Set (Om R) := {ω | ∀ e ∈ Finset.univ.map ⟨_, hinj⟩, p < (ω e : ℝ)}
  have hD : (law (Gr R)).real D = (1 - p) ^ 3 := by
    have h := law_closed (G := Gr R) (by linarith) h1.le (Finset.univ.map ⟨_, hinj⟩)
    rw [measureReal_def, h, Finset.card_map, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by linarith)]
    rfl
  have hDm : MeasurableSet D := by
    have : D = ⋂ e ∈ Finset.univ.map ⟨_, hinj⟩, {ω : Om R | p < (ω e : ℝ)} := by ext; simp [D]
    rw [this]
    exact Finset.measurableSet_biInter _ fun e _ ↦ MinimalSpanningForests.measurableSet_closed e
  have hDd : DependsOn (· ∈ D) (b0 R) := by
    intro ω ω' h
    refine propext (forall₂_congr fun e he ↦ ?_)
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 he
    have := h (bE R (gL (et v))) ⟨v, rfl⟩
    change p < ((ω (bE R (gL (et v))) : unitInterval) : ℝ) ↔ _ < ((ω' (bE R (gL (et v))) : unitInterval) : ℝ)
    rw [this]
  have hBd : DependsOn (· ∈ B) (b0 R)ᶜ := by
    intro ω ω' h
    refine propext (and_congr ?_ (not_congr (or_congr
      (Cr_dependsOn Qc_one true h).to_iff (Cr_dependsOn Qc_wG false h).to_iff)))
    rw [mem_iInter, mem_iInter]
    exact forall_congr' fun i ↦ (II_dependsOn i h).to_iff
  have hi := real_inter_of_disjoint disjoint_compl_right hDm hBm hDd hBd
  calc _ ≤ (law (Gr R)).real D * (law (Gr R)).real B := by rw [hD]; gcongr
    _ = (law (Gr R)).real (D ∩ B) := hi.symm
    _ ≤ _ := measureReal_mono fun ω ⟨h4, h5, h6⟩ ↦ by
        refine sig_of_events (mem_iInter.1 h5) (fun v hv ↦ ?_) (fun h ↦ h6 (Or.inl h))
          fun h ↦ h6 (Or.inr h)
        exact (h4 _ (Finset.mem_map_of_mem _ (Finset.mem_univ v))).not_ge hv.2

/-! ## The critical value -/

/-- The number `p_* = sup {p ∈ [1/2, 1) : a(p) > 0}`. -/
noncomputable def pS (R : ℕ) : ℝ := sSup {p | (1 / 2 ≤ p ∧ p < 1) ∧ 0 < aa R p}

/-- The number `p_1 = 1 - (3 / (n - 1))^{1/3}`. -/
noncomputable def p1 : ℝ := 1 - (3 / ((nn : ℝ) - 1)) ^ (1 / 3 : ℝ)

lemma p1_cube : (1 - p1) ^ 3 = 3 / ((nn : ℝ) - 1) := by
  rw [p1, sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma half_lt_p1 : 1 / 2 < p1 := by
  by_contra h
  have h1 : (1 / 2 : ℝ) ^ 3 ≤ (1 - p1) ^ 3 := by gcongr; linarith
  rw [p1_cube] at h1
  norm_num at h1

lemma p1_lt_one : p1 < 1 := by
  have : (0 : ℝ) < (3 / ((nn : ℝ) - 1)) ^ (1 / 3 : ℝ) := by norm_num; positivity
  rw [p1]; linarith

lemma p1_mem : p1 ∈ {p | (1 / 2 ≤ p ∧ p < 1) ∧ 0 < aa R p} :=
  ⟨⟨half_lt_p1.le, p1_lt_one⟩, (ENNReal.ofReal_pos.2 (by norm_num)).trans_le
    (aa_ge (by linarith [half_lt_p1]) p1_cube.ge p1_lt_one.le)⟩

section Spec

variable (hM : Big R)

include hM

lemma bdd_pS {p : ℝ} (hp : p ∈ {p | (1 / 2 ≤ p ∧ p < 1) ∧ 0 < aa R p}) :
    p ≤ 1 - 1 / (8 * (nn : ℝ) ^ 3) := by
  by_contra h
  exact hp.2.ne' (aa_eq_zero hM (not_le.1 h).le hp.1.2.le (ae_Un hM hp.1.1 hp.1.2.le))

lemma p1_le_pS : p1 ≤ pS R := by
  exact le_csSup ⟨_, fun _ ↦ bdd_pS hM⟩ p1_mem

lemma pS_lt_one : pS R < 1 :=
  (csSup_le ⟨p1, p1_mem⟩ fun _ ↦ bdd_pS hM).trans_lt
      (by norm_num)

lemma aa_ge_of_lt {p : ℝ} (h0 : 1 / 2 ≤ p) (h : p < pS R) :
    ENNReal.ofReal (1 / (4 * (nn : ℝ) ^ 2)) ≤ aa R p := by
  obtain ⟨q, hq, hpq⟩ := exists_lt_of_lt_csSup (by
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    rw [pS, he, Real.sSup_empty] at h; linarith) h
  refine (aa_jump hM h0 (hpq.trans hq.1.2).le (ae_Un hM h0 (hpq.trans hq.1.2).le)).resolve_left ?_
  exact (hq.2.trans_le (aa_antitone R hpq.le)).ne'

lemma aa_zero_of_gt {p : ℝ} (h : pS R < p) (h1 : p ≤ 1) : aa R p = 0 := by
  have h2 := p1_le_pS hM
  have h3 := half_lt_p1
  rcases h1.lt_or_eq with h1 | rfl
  · by_contra hne
    exact h.not_ge (le_csSup ⟨_, fun _ ↦ bdd_pS hM⟩ ⟨⟨by linarith, h1⟩, pos_iff_ne_zero.2 hne⟩)
  · exact aa_eq_zero hM (by norm_num) le_rfl (ae_Un hM (by norm_num) le_rfl)

/-- **(5.2)** -/
theorem aa_pS : ENNReal.ofReal (1 / (4 * (nn : ℝ) ^ 2)) ≤ aa R (pS R) ∧
    (1 - pS R) ^ 3 ≤ 3 / ((nn : ℝ) - 1) := by
  have h1 := p1_le_pS hM
  have h2 := half_lt_p1
  have h3 := pS_lt_one hM
  refine ⟨?_, ?_⟩
  · have hc := aa_leftContinuous hM (h2.trans_le h1) (ae_Un hM (h2.trans_le h1).le h3.le)
    have hc' : Filter.Tendsto (aa R) (𝓝[<] pS R) (𝓝 (aa R (pS R))) :=
      hc.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
    refine ge_of_tendsto hc' ?_
    filter_upwards [Ioo_mem_nhdsLT (h2.trans_le h1)] with p hp
    exact aa_ge_of_lt hM hp.1.le hp.2
  · rw [← p1_cube]; gcongr

/-- **Lemma 7.** There is exactly one infinite cluster for `p > p_*`. -/
theorem UIC_of_gt {p : ℝ} (h : pS R < p) (h1 : p ≤ 1) : UIC R p := by
  have h2 := half_lt_p1.trans_le (p1_le_pS hM)
  exact UIC_of_aa hM (by linarith) h1 (ae_Un hM (by linarith) h1) (aa_zero_of_gt hM h h1)

/-- **Lemma 9.** Almost surely there are separating edges at `p_*`. -/
theorem ae_Sig_pS : ∀ᵐ ω ∂law (Gr R), ∃ x, Sig ω (pS R) x := by
  have h2 := half_lt_p1.trans_le (p1_le_pS hM)
  have h3 := pS_lt_one hM
  obtain ⟨h4, h5⟩ := aa_pS hM
  refine ae_exists_Sig fun h ↦ ?_
  have h6 := law_Sig_pos hM h2.le h3 (h5.trans (by norm_num)) h4
  rw [measureReal_def, h, ENNReal.toReal_zero] at h6
  have h7 := ch_real_le hM
  have h8 : (0 : ℝ) < (1 - pS R) ^ 3 := pow_pos (by linarith) 3
  have h9 : (0 : ℝ) < (1 / (4 * (nn : ℝ) ^ 2)) ^ 3 - 2 * (ch R).toReal := by
    norm_num at h7 ⊢; linarith
  exact (mul_pos h8 h9).not_ge h6

theorem not_UIC_pS : ¬ UIC R (pS R) := by
  have h2 := half_lt_p1.trans_le (p1_le_pS hM)
  have h3 := pS_lt_one hM
  intro h
  obtain ⟨ω, h4, ⟨x, h5⟩, h6, h7, h8⟩ := (h.and ((ae_Sig_pS hM).and ((ae_Un hM h2.le h3.le).and
    ((ae_Ex hM h2.le h3.le).and (ae_Bl hM h2.le h3.le))))).exists
  exact (oneInfinite_iff_sig hM.1 h6 h7 h8).1 h4 x h5

/-- Uniqueness of the infinite cluster holds exactly for `p > p_*`. -/
theorem uic_iff {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : UIC R p ↔ pS R < p := by
  have h2 := half_lt_p1.trans_le (p1_le_pS hM)
  have h3 := pS_lt_one hM
  refine ⟨fun h ↦ ?_, fun h ↦ UIC_of_gt hM h h1⟩
  by_contra hcon
  rw [not_lt] at hcon
  rcases le_total (1 / 2) p with h4 | h4
  · exact not_UIC_pS hM (UIC.mono hM h4 hcon h3.le (ae_Un hM h4 h1) (ae_Un hM h2.le h3.le) h)
  · refine not_UIC h0 ?_ h1 h
    calc (3 / 99 : ℝ) ≤ (1 / 2) ^ 3 := by norm_num
      _ ≤ _ := by gcongr; linarith

end Spec

end UniquenessThresholdSpanningTrees
