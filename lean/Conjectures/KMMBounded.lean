import Conjectures.KMMSum
import Conjectures.KMMInclusion

/-!
# The two thresholds for bounded operators

Here the spectral sets are at distance `D > 1`, and the perturbation is
smaller than one half, or smaller than `√3/2` if it is off-diagonal. The
bound on the difference of the spectral projections depends only on `D`.
-/

namespace KMM

open Complex ContinuousLinearMap Set
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A V : H →L[ℂ] H} {S₀ S₁ : Set ℝ} {D : ℝ}

/-- The conclusion of the local estimates, for every isolated interval. -/
def Local (A V : H →L[ℂ] H) (S₀ S₁ : Set ℝ) (D : ℝ) : Prop :=
  ∀ c r, Isolated S₀ S₁ D c r → ∀ x, cfc (cut c r D) (A+V) x = x →
    ‖copart A S₁ x‖^2 ≤ 1/2*‖x‖^2 ∧ form (weight A S₁ c r 0) x ≤ 0

theorem start_values (hS : Split A S₀ S₁ D) {c r : ℝ} (hc : Isolated S₀ S₁ D c r) (a : ℝ) {x : H}
    (hx : cfc (cut c r D) A x = x) : copart A S₁ x = 0 ∧ form (weight A S₁ c r a) x = -‖x‖^2 := by
  have hD := hS.one_lt
  have hcut := (cut_continuous c r D).continuousOn (s := spectrum ℝ A)
  have h0 (s : ℝ) (hs : s ∈ S₀) : cut c r D s = 0 :=
    cut_outside hD (by linarith [hc.opposite s hs])
  constructor
  · rw [← hx, copart, cfc_apply_mul (hS.glue_continuous (by fun_prop) (by fun_prop)) hcut,
      cfc_congr (g := fun _ => 0)]
    · simp
    · exact hS.cases (fun s hs => by simp [h0 s hs]) fun s hs => by simp [glue_mem hs]
  · have : weight A S₁ c r a x = -x := by
      conv_lhs => rw [← hx, weight,
        cfc_apply_mul (hS.glue_continuous (by fun_prop) (by fun_prop)) hcut]
      conv_rhs => rw [← hx]
      rw [← neg_apply, ← cfc_neg]
      refine cfc_congr_at (hS.cases (fun s hs => ?_) fun s hs => ?_) x
      · simp [h0 s hs]
      · rw [glue_mem hs]
        rcases hc.selected s hs with h | h
        · rw [wt_inside h]; ring
        · rw [cut_outside hD (by linarith)]; ring
    rw [form, this]; simp [← ofReal_pow]

theorem weight_one (hS : Split A S₀ S₁ D) (c r : ℝ) (x : H) :
    form (weight A S₁ c r 1) x = ‖copart A S₁ x‖^2+form (weight A S₁ c r 0) x := by
  rw [norm_copart_sq hS, ← form_add, weight, copart, weight,
    ← cfc_add A _ _ (hS.glue_continuous (by fun_prop) (by fun_prop))
      (hS.glue_continuous (by fun_prop) (by fun_prop))]
  refine form_congr (hS.cases (fun s hs => ?_) fun s hs => ?_) x
  · simp [glue_not_mem (hS.not_mem hs)]
  · simp [glue_mem hs]

theorem weight_ge (hS : Split A S₀ S₁ D) {c r : ℝ} (hr : 0 ≤ r) (x : H) :
    -‖part A S₁ x‖^2 ≤ form (weight A S₁ c r 0) x := by
  have h10 := hS.glue_continuous (f := fun _ => 1) (g := fun _ => 0) (by fun_prop) (by fun_prop)
  rw [norm_part_sq hS, part, ← neg_one_mul, ← form_cfc_smul _ h10]
  refine form_mono (by fun_prop)
    (hS.glue_continuous (by fun_prop) (by fun_prop)) (hS.cases (fun s hs => ?_) fun s hs => ?_) x
  · simp [glue_not_mem (hS.not_mem hs)]
  · simpa [glue_mem hs] using wt_ge hr

theorem local_generic (hS : Split A S₀ S₁ D) (hVa : IsSelfAdjoint V) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : v < 1/2) (hV : ∀ x, ‖V x‖ ≤ v*‖x‖) : Local A V S₀ S₁ D := by
  intro c r hc x hx
  have hr := hc.nonneg
  have hD := hS.one_lt
  have hi := inclusion_generic hS.selfAdjoint hv hV
  have h := follow (fun _ : Unit => weight A S₁ c r 1) (fun t : ℝ => cfc (cut c r D) (A+t • V))
    (κ := (1-4*v^2)/(2*r+1)) (div_pos (by nlinarith) (by linarith))
    (cut_path_continuous hS hVa) (fun t ht x => cut_idem hS hi hc ht x)
    (fun _ x hx => by
      simp only [zero_smul, add_zero] at hx
      rw [(start_values hS hc 1 hx).2]
      linarith [sq_nonneg ‖x‖])
    (fun t ht hb _ x hx => by
      have hT : ‖(t • V) x‖ ≤ v*‖x‖ := by
        rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hV x)
      have := generic_margin hS hr (fun s hs => by linarith [hc.opposite s hs])
        (fun s hs => (hc.selected s hs).imp_right fun h => by linarith) hT
        (hb () _ (cut_commute (path_sa hS hVa t) hx))
      rw [neg_mul, div_mul_eq_mul_div, ← neg_div, le_div_iff₀ (by linarith)]
      linarith) 1 (by simp) () x (by simpa using hx)
  rw [weight_one hS] at h
  have h1 := weight_ge hS (c := c) hr x
  have h2 := norm_split hS x
  constructor <;> nlinarith [sq_nonneg ‖copart A S₁ x‖]

/-- The off-diagonal condition with respect to the spectral projection. -/
structure OffDiagonal (A V : H →L[ℂ] H) (S₁ : Set ℝ) : Prop where
  copart_part : ∀ x, copart A S₁ (V x) = V (part A S₁ x)
  part_copart : ∀ x, part A S₁ (V x) = V (copart A S₁ x)

theorem local_off (hS : Split A S₀ S₁ D) (hVa : IsSelfAdjoint V) (ho : OffDiagonal A V S₁) {v : ℝ}
    (hv0 : 0 ≤ v) (hv : v^2 < 3/4) (hV : ∀ x, ‖V x‖ ≤ v*‖x‖) : Local A V S₀ S₁ D := by
  intro c r hc x hx
  have hr := hc.nonneg
  have hD := hS.one_lt
  have hi := inclusion_off hS hv0 hv hV hVa ho.1 ho.2
  let K : Bool → H →L[ℂ] H := fun b =>
    if b then copart A S₁-(1/2:ℝ) • (1 : H →L[ℂ] H) else weight A S₁ c r 0
  have K1 (x : H) : form (K true) x = ‖copart A S₁ x‖^2-1/2*‖x‖^2 := by
    simp only [K, ite_true]
    rw [form_sub, form_smul, form_one, norm_copart_sq hS]
  have hd : 0 < r+3/4-v^2 := by linarith
  let C := (r+1)^2+v^2+(r+1/2)^2+2*(r+1/2)^4/(r+3/4-v^2)
  have hC : 0 < C := by simp only [C]; positivity
  let κ := min ((r+3/4-v^2)/4/C) ((3/4-v^2)/2/((3+2*r)/4))
  have hκ : 0 < κ := lt_min (by positivity) (div_pos (by linarith) (by linarith))
  have h := follow K (fun t : ℝ => cfc (cut c r D) (A+t • V)) hκ
    (cut_path_continuous hS hVa) (fun t ht x => cut_idem hS hi hc ht x)
    (fun b x hx => by
      simp only [zero_smul, add_zero] at hx
      have h1 := start_values hS hc 0 hx
      cases b
      · simp only [K, Bool.false_eq_true, ite_false]; rw [h1.2]; linarith [sq_nonneg ‖x‖]
      · rw [K1, h1.1, norm_zero]; linarith [sq_nonneg ‖x‖])
    (fun t ht hb b x hx => by
      have hT (x : H) : ‖(t • V) x‖ ≤ v*‖x‖ := by
        rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hV x)
      have hB := path_sa hS hVa t
      have m := off_margin hS (T := t • V) (F := cfc (cut c r D) (A+t • V)) hr hv0 hv
        (fun s hs => by linarith [hc.opposite s hs])
        (fun s hs => (hc.selected s hs).imp_right fun h => by linarith) hT
        ((IsSelfAdjoint.all _).smul hVa)
        (fun x => by
          rw [smul_apply, smul_apply,
            map_smul_of_tower, ho.1])
        (fun x => by
          rw [smul_apply, smul_apply,
            map_smul_of_tower, ho.2])
        (sa _ _) (cut_idem hS hi hc ht) (fun x hx => cut_commute hB hx)
        (fun x hx => cut_norm hS hVa hi hc ht hx)
        (fun x hx => by have := hb true x hx; rw [K1] at this; linarith)
        (fun x hx => hb false x hx) hx
      cases b
      · simp only [K, Bool.false_eq_true, ite_false]
        have h1 : κ*((3+2*r)/4) ≤ (3/4-v^2)/2 := by
          rw [← le_div_iff₀ (by linarith)]; exact min_le_right _ _
        have h2 := m.2
        have h3 : (3+2*r)/4*form (weight A S₁ c r 0) x ≤ (3+2*r)/4*(-κ*‖x‖^2) := by
          nlinarith [sq_nonneg ‖x‖]
        exact le_of_mul_le_mul_left h3 (by linarith)
      · rw [K1]
        have h1 : κ*C ≤ (r+3/4-v^2)/4 := by
          rw [← le_div_iff₀ hC]; exact min_le_left _ _
        have h2 : (r+3/4-v^2)/4*‖x‖^2 ≤ C*(1/2*‖x‖^2-‖copart A S₁ x‖^2) := m.1
        have h3 : C*(κ*‖x‖^2) ≤ C*(1/2*‖x‖^2-‖copart A S₁ x‖^2) := by
          nlinarith [sq_nonneg ‖x‖]
        have := le_of_mul_le_mul_left h3 hC
        linarith) 1 (by simp)
  have h1 := h true x (by simpa using hx)
  have h2 := h false x (by simpa using hx)
  rw [K1] at h1
  exact ⟨by linarith, h2⟩

theorem copart_eq (hS : Split A S₀ S₁ D) : copart A S₁ = part A S₀ := by
  refine cfc_congr (hS.cases (fun s hs => ?_) fun s hs => ?_)
  · rw [glue_not_mem (hS.not_mem hs), glue_mem hs]
  · rw [glue_mem hs, glue_not_mem (hS.symm.not_mem hs)]

theorem OffDiagonal.symm (hS : Split A S₀ S₁ D) (ho : OffDiagonal A V S₁) : OffDiagonal A V S₀ := by
  have h1 := copart_eq hS
  have h2 := copart_eq hS.symm
  exact ⟨fun x => by rw [h2, ← h1, ho.part_copart], fun x => by rw [← h1, h2, ho.copart_part]⟩

/-- One spectral component of a vector in the perturbed subspace is bounded below. -/
theorem one_side (hS : Split A S₀ S₁ D) {a b : ℝ} (hb : S₁ ⊆ Icc a b) (hVa : IsSelfAdjoint V)
    (hi : Inclusion A V) (hl : Local A V S₀ S₁ D) {q : ℝ → ℝ}
    (hq₁ : ∀ z ∈ spectrum ℝ (A+V), (∃ s ∈ S₁, |s-z| < 1/2) → q z = 1)
    (hq₀ : ∀ z ∈ spectrum ℝ (A+V), (∃ s ∈ S₀, |s-z| < 1/2) → q z = 0)
    {y : H} (hy : cfc q (A+V) y = y) : margin D*‖y‖ ≤ ‖part A S₁ y‖ := by
  have hD := hS.one_lt
  obtain ⟨J, hJ, hcov, hap⟩ := exists_intervals (by linarith : 0 < D) hS.gap hb
  have hB : IsSelfAdjoint (A+V) := hS.selfAdjoint.add hVa
  have hi1 : ∀ z ∈ spectrum ℝ (A+V), ∃ s ∈ spectrum ℝ A, |s-z| < 1/2 := by
    simpa using hi 1 (by simp)
  have dich (p) (hp : p ∈ J) := path_dichotomy hS hi (hJ p hp) (t := 1) (by simp)
  simp only [one_smul] at dich
  refine lower_bound hS hJ hcov hap hB dich (fun p hp x hx => hl p.1 p.2 (hJ p hp) x hx) ?_
  have e : ∑ p ∈ J, cfc (cut p.1 p.2 D) (A+V) y = cfc q (A+V) y := by
    rw [← sum_apply, ← cfc_sum_at J (fun p => cut p.1 p.2 D)
      (fun p _ => (cut_continuous _ _ _).continuousOn)]
    refine cfc_congr_at (fun z hz => ?_) y
    obtain ⟨s, hs, hsz⟩ := hi1 z hz
    have h1 (p : ℝ × ℝ) : |s-p.1| ≤ |s-z|+|z-p.1| := abs_sub_le s z p.1
    have h2 (p : ℝ × ℝ) : |z-p.1| ≤ |s-z|+|s-p.1| := by
      rw [abs_sub_comm s z]; exact abs_sub_le z s p.1
    rcases hS.cover hs with h | h
    · rw [hq₀ z hz ⟨s, h, hsz⟩]
      exact Finset.sum_eq_zero fun p hp => cut_outside hD (by
        linarith [(hJ p hp).opposite s h, h1 p])
    · rw [hq₁ z hz ⟨s, h, hsz⟩]
      obtain ⟨p, hp, hps⟩ := hcov s h
      rw [Finset.sum_eq_single_of_mem p hp fun p' hp' hne => ?_]
      · exact cut_inside hD (by linarith [h2 p])
      · refine cut_outside hD ?_
        have h3 := abs_le.mp hps
        have : p'.2+2*D ≤ |s-p'.1| := by
          rcases hap p' hp' p hp hne with h4 | h4
          · rw [abs_of_nonneg (by linarith [(hJ p' hp').nonneg])]; linarith
          · rw [abs_of_nonpos (by linarith [(hJ p' hp').nonneg])]; linarith
        linarith [h1 p']
  rw [e, hy]

/-- The part of the data inside an interval containing the spectrum. -/
theorem Split.restrict (hS : Split A S₀ S₁ D) {a b : ℝ} (hb : spectrum ℝ A ⊆ Icc a b) :
    Split A (S₀ ∩ Icc a b) (S₁ ∩ Icc a b) D :=
  ⟨hS.selfAdjoint, hS.closed₀.inter isClosed_Icc, hS.closed₁.inter isClosed_Icc,
    fun _ hs => (hS.cover hs).imp (fun h => ⟨h, hb hs⟩) fun h => ⟨h, hb hs⟩,
    fun s hs t ht => hS.gap s hs.1 t ht.1, hS.one_lt⟩

theorem part_restrict {a b : ℝ} (hb : spectrum ℝ A ⊆ Icc a b) :
    part A (S₁ ∩ Icc a b) = part A S₁ := cfc_congr fun s hs => by
  by_cases h : s ∈ S₁
  · rw [glue_mem h, glue_mem (show s ∈ S₁ ∩ Icc a b from ⟨h, hb hs⟩)]
  · rw [glue_not_mem h, glue_not_mem fun h' => h h'.1]

/-- Two projections, each component of whose ranges is bounded below, differ
by a strict contraction. -/
theorem angle_of_sides (hS : Split A S₀ S₁ D) {Q Q' : H →L[ℂ] H} {m : ℝ} (hm : 0 ≤ m)
    (hQ : ∀ x, Q x+Q' x = x) (hn : ∀ x, ‖Q x‖^2+‖Q' x‖^2 = ‖x‖^2)
    (h₁ : ∀ x, m*‖Q x‖ ≤ ‖part A S₁ (Q x)‖) (h₀ : ∀ x, m*‖Q' x‖ ≤ ‖copart A S₁ (Q' x)‖) :
    ‖part A S₁-Q‖ ≤ √(1-m^2) := by
  have h10 := hS.glue_continuous (f := fun _ => 1) (g := fun _ => 0) (by fun_prop) (by fun_prop)
  have h01 := hS.glue_continuous (f := fun _ => 0) (g := fun _ => 1) (by fun_prop) (by fun_prop)
  have pp (x : H) : part A S₁ (part A S₁ x) = part A S₁ x := by
    rw [part, cfc_apply_mul h10 h10]
    exact cfc_congr_at (hS.cases (fun s hs => by simp [glue_not_mem (hS.not_mem hs)])
      fun s hs => by simp [glue_mem hs]) x
  have cp (x : H) : copart A S₁ (part A S₁ x) = 0 := by
    rw [copart, part, cfc_apply_mul h01 h10, cfc_congr (g := fun _ => 0)]
    · simp
    · exact hS.cases (fun s hs => by simp [glue_not_mem (hS.not_mem hs)])
        fun s hs => by simp [glue_mem hs]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  have e1 : part A S₁ ((part A S₁-Q) x) = part A S₁ (Q' x) := by
    rw [sub_apply, map_sub, pp, ← map_sub]
    exact congrArg _ (sub_eq_of_eq_add' (hQ x).symm)
  have e2 : copart A S₁ ((part A S₁-Q) x) = -copart A S₁ (Q x) := by
    rw [sub_apply, map_sub, cp, zero_sub]
  have e3 := norm_split hS ((part A S₁-Q) x)
  rw [e1, e2, norm_neg] at e3
  have e4 := norm_split hS (Q x)
  have e5 := norm_split hS (Q' x)
  have e6 := pow_le_pow_left₀ (by positivity) (h₁ x) 2
  have e7 := pow_le_pow_left₀ (by positivity) (h₀ x) 2
  rw [mul_pow] at e6 e7
  have e8 := hn x
  have key : ‖(part A S₁-Q) x‖^2 ≤ (1-m^2)*‖x‖^2 := by
    rw [← e8]; linarith
  by_cases hneg : 0 ≤ 1-m^2
  · refine le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow, Real.sq_sqrt hneg]
  · have : ‖(part A S₁-Q) x‖^2 ≤ 0 :=
      key.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    have : ‖(part A S₁-Q) x‖ = 0 := by nlinarith [norm_nonneg ((part A S₁-Q) x)]
    rw [this]; positivity

/-- The common conclusion for bounded operators. -/
theorem bounded_angle (hS : Split A S₀ S₁ D) (hVa : IsSelfAdjoint V) (hi : Inclusion A V)
    (hl₁ : ∀ T₀ T₁, Split A T₀ T₁ D → part A T₁ = part A S₁ → Local A V T₀ T₁ D)
    (hl₀ : ∀ T₀ T₁, Split A T₁ T₀ D → part A T₀ = part A S₀ → Local A V T₁ T₀ D) {q : ℝ → ℝ}
    (hq₁ : ∀ z ∈ spectrum ℝ (A+V), (∃ s ∈ S₁, |s-z| < 1/2) → q z = 1)
    (hq₀ : ∀ z ∈ spectrum ℝ (A+V), (∃ s ∈ S₀, |s-z| < 1/2) → q z = 0)
    (hq : ContinuousOn q (spectrum ℝ (A+V))) :
    ‖part A S₁-cfc q (A+V)‖ ≤ √(1-margin D^2) := by
  let L := ‖A‖*‖(1 : H →L[ℂ] H)‖
  have hbd : spectrum ℝ A ⊆ Icc (-L) L := by
    have := spectrum.subset_closedBall_norm_mul (𝕜 := ℝ) A
    rwa [Real.closedBall_eq_Icc, zero_sub, zero_add] at this
  have hR := hS.restrict hbd
  have hB : IsSelfAdjoint (A+V) := hS.selfAdjoint.add hVa
  have hi1 : ∀ z ∈ spectrum ℝ (A+V), ∃ s ∈ spectrum ℝ A, |s-z| < 1/2 := by
    simpa using hi 1 (by simp)
  have q01 : ∀ z ∈ spectrum ℝ (A+V), q z = 0 ∨ q z = 1 := fun z hz => by
    obtain ⟨s, hs, hsz⟩ := hi1 z hz
    exact (hS.cover hs).imp (fun h => hq₀ z hz ⟨s, h, hsz⟩) fun h => hq₁ z hz ⟨s, h, hsz⟩
  let q' := fun z => 1-q z
  have hq' : ContinuousOn q' (spectrum ℝ (A+V)) := continuousOn_const.sub hq
  have id1 (x : H) : cfc q (A+V) (cfc q (A+V) x) = cfc q (A+V) x := by
    rw [cfc_apply_mul hq hq]
    exact cfc_congr_at (fun z hz => by rcases q01 z hz with h | h <;> simp [h]) x
  have id2 (x : H) : cfc q' (A+V) (cfc q' (A+V) x) = cfc q' (A+V) x := by
    rw [cfc_apply_mul hq' hq']
    exact cfc_congr_at (fun z hz => by rcases q01 z hz with h | h <;> simp [q', h]) x
  have sum1 (x : H) : cfc q (A+V) x+cfc q' (A+V) x = x := by
    have : cfc q (A+V)+cfc q' (A+V) = 1 := by
      rw [← cfc_add (A+V) _ _ hq hq', ← cfc_const_one ℝ (A+V) hB]
      exact cfc_congr fun z _ => by simp [q']
    exact congr($this x)
  refine angle_of_sides hS (Q' := cfc q' (A+V)) (margin_pos hS.one_lt).le sum1 (fun x => ?_)
    (fun x => ?_) (fun x => ?_)
  · have f1 : ‖cfc q (A+V) x‖^2 = form (cfc q (A+V)) x := by
      rw [norm_cfc_sq hq]
      exact form_congr (fun z hz => by rcases q01 z hz with h | h <;> simp [h]) x
    have f2 : ‖cfc q' (A+V) x‖^2 = form (cfc q' (A+V)) x := by
      rw [norm_cfc_sq hq']
      exact form_congr (fun z hz => by rcases q01 z hz with h | h <;> simp [q', h]) x
    rw [f1, f2, ← form_add, form, show (cfc q (A+V)+cfc q' (A+V)) x = x from sum1 x]
    simp [← ofReal_pow]
  · rw [← part_restrict (S₁ := S₁) hbd]
    exact one_side hR inter_subset_right hVa hi (hl₁ _ _ hR (part_restrict hbd))
      (fun z hz ⟨s, hs, h⟩ => hq₁ z hz ⟨s, hs.1, h⟩) (fun z hz ⟨s, hs, h⟩ => hq₀ z hz ⟨s, hs.1, h⟩)
      (id1 x)
  · rw [copart_eq hS, ← part_restrict (S₁ := S₀) hbd]
    exact one_side hR.symm inter_subset_right hVa hi (hl₀ _ _ hR.symm (part_restrict hbd))
      (fun z hz ⟨s, hs, h⟩ => by simp [q', hq₀ z hz ⟨s, hs.1, h⟩])
      (fun z hz ⟨s, hs, h⟩ => by simp [q', hq₁ z hz ⟨s, hs.1, h⟩]) (id2 x)

/-- The generic threshold for bounded operators, after normalization. -/
theorem bounded_generic (hS : Split A S₀ S₁ D) (hVa : IsSelfAdjoint V) (hV : ‖V‖ < 1/2) {q : ℝ → ℝ}
    (hq₁ : ∀ z ∈ spectrum ℝ (A+V), (∃ s ∈ S₁, |s-z| < 1/2) → q z = 1)
    (hq₀ : ∀ z ∈ spectrum ℝ (A+V), (∃ s ∈ S₀, |s-z| < 1/2) → q z = 0)
    (hq : ContinuousOn q (spectrum ℝ (A+V))) :
    ‖part A S₁-cfc q (A+V)‖ ≤ √(1-margin D^2) :=
  bounded_angle hS hVa (inclusion_generic hS.selfAdjoint hV V.le_opNorm)
    (fun _ _ h _ => local_generic h hVa (norm_nonneg V) hV V.le_opNorm)
    (fun _ _ h _ => local_generic h hVa (norm_nonneg V) hV V.le_opNorm) hq₁ hq₀ hq

/-- The off-diagonal threshold for bounded operators, after normalization. -/
theorem bounded_off (hS : Split A S₀ S₁ D) (hVa : IsSelfAdjoint V) (ho : OffDiagonal A V S₁)
    (hV : ‖V‖ < √3/2) {q : ℝ → ℝ}
    (hq₁ : ∀ z ∈ spectrum ℝ (A+V), (∃ s ∈ S₁, |s-z| < 1/2) → q z = 1)
    (hq₀ : ∀ z ∈ spectrum ℝ (A+V), (∃ s ∈ S₀, |s-z| < 1/2) → q z = 0)
    (hq : ContinuousOn q (spectrum ℝ (A+V))) :
    ‖part A S₁-cfc q (A+V)‖ ≤ √(1-margin D^2) := by
  have hv : ‖V‖^2 < 3/4 := by
    calc
      ‖V‖^2 < (√3/2)^2 := pow_lt_pow_left₀ hV (norm_nonneg _) two_ne_zero
      _ = 3/4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine bounded_angle hS hVa (inclusion_off hS (norm_nonneg V) hv V.le_opNorm hVa ho.1 ho.2)
    (fun T₀ T₁ h e => ?_) (fun T₀ T₁ h e => ?_) hq₁ hq₀ hq
  · refine local_off h hVa ?_ (norm_nonneg V) hv V.le_opNorm
    have hc : copart A T₁ = copart A S₁ := by
      ext x
      have h1 := part_add_copart h x
      have h2 := part_add_copart hS x
      rw [e] at h1
      exact add_left_cancel (h1.trans h2.symm)
    exact ⟨fun x => by rw [hc, e, ho.1], fun x => by rw [hc, e, ho.2]⟩
  · have ho' := ho.symm hS
    refine local_off h hVa ?_ (norm_nonneg V) hv V.le_opNorm
    have hc : copart A T₀ = copart A S₀ := by
      ext x
      have h1 := part_add_copart h x
      have h2 := part_add_copart hS.symm x
      rw [e] at h1
      exact add_left_cancel (h1.trans h2.symm)
    exact ⟨fun x => by rw [hc, e, ho'.1], fun x => by rw [hc, e, ho'.2]⟩

end KMM
