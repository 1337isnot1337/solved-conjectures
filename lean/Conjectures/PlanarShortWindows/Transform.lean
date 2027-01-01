import Conjectures.PlanarShortWindows.Exits
import Mathlib.Analysis.Complex.Trigonometric

/-! # The joint transform of visits to the origin and crossings

For `σ` and `z` on the unit circle the expectation of `σ ^ visits * z ^ crossings` at the exit from the
disk of radius `G` equals an explicit ratio, up to an error proportional to `eps r`. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

/-- The complex average over the four steps. -/
noncomputable def avgc (g : Dir → ℂ) : ℂ := (∑ e, g e) / 4

lemma avgc_eq (g : Dir → ℂ) :
    avgc g = (g (0, true) + g (0, false) + g (1, true) + g (1, false)) / 4 := by
  simp only [avgc, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool]; ring

lemma avgc_ofReal (g : Dir → ℝ) : avgc (fun e => (g e : ℂ)) = (avg g : ℂ) := by
  rw [avgc_eq, avg_eq]; push_cast; ring

lemma norm_avgc_le (g : Dir → ℂ) : ‖avgc g‖ ≤ avg fun e => ‖g e‖ := by
  rw [avgc, avg, norm_div]
  norm_num
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by norm_num)

lemma avgc_sub (g h : Dir → ℂ) : avgc (fun e => g e - h e) = avgc g - avgc h := by
  simp only [avgc_eq]; ring

lemma integral_cons_complex {f : Steps → ℂ} (hf : Integrable f W) :
    ∫ ω, f ω ∂W = avgc fun e => ∫ ω, f (cons e ω) ∂W := by
  rw [integral_cons hf, avgc]; simp only [Complex.real_smul]; push_cast; ring

/-- **Approximate optional stopping.** -/
lemma ost_approx {S : Type*} {nx : S → Dir → S} {p : S → Prop} {I : S → Prop}
    (hI : ∀ s e, I s → ¬ p s → I (nx s e)) {f : S → ℂ} {g : S → ℝ}
    (h : ∀ s, I s → ¬ p s → ‖f s - avgc (fun e => f (nx s e))‖ ≤ avg (fun e => g (nx s e)) - g s)
    (i : ℕ) : ∀ s, I s → ‖f s - ∫ ω, f (run (frz p nx) i s ω) ∂W‖ ≤
      (∫ ω, g (run (frz p nx) i s ω) ∂W) - g s := by
  induction i with
  | zero => intro s _; simp
  | succ i ih =>
    intro s hs
    have hI' : ∀ e, I (frz p nx s e) := by
      intro e; unfold frz; split_ifs with h1
      · exact hs
      · exact hI s e hs h1
    have h1 : ‖f s - avgc (fun e => f (frz p nx s e))‖ ≤ avg (fun e => g (frz p nx s e)) - g s := by
      by_cases hp : p s
      · have : ∀ e, frz p nx s e = s := fun e => by simp [frz, hp]
        simp only [this, avg_const, avgc_eq]; ring_nf; simp
      · have : ∀ e, frz p nx s e = nx s e := fun e => by simp [frz, hp]
        simp only [this]; exact h s hs hp
    rw [integral_cons_complex (((dep_run (frz p nx) (i + 1) s).comp f).integrable),
      integral_cons_real (((dep_run (frz p nx) (i + 1) s).comp g).integrable)]
    simp only [run_cons]
    have h2 : ‖avgc (fun e => f (frz p nx s e)) -
        avgc (fun e => ∫ ω, f (run (frz p nx) i (frz p nx s e) ω) ∂W)‖ ≤
        avg (fun e => (∫ ω, g (run (frz p nx) i (frz p nx s e) ω) ∂W) - g (frz p nx s e)) := by
      rw [← avgc_sub]
      exact (norm_avgc_le _).trans (avg_mono fun e => ih _ (hI' e))
    have h3 : avg (fun e => (∫ ω, g (run (frz p nx) i (frz p nx s e) ω) ∂W) - g (frz p nx s e)) =
        avg (fun e => ∫ ω, g (run (frz p nx) i (frz p nx s e) ω) ∂W) - avg (fun e => g (frz p nx s e)) := by
      simp only [avg_eq]; ring
    rw [h3] at h2
    have := norm_sub_le_norm_sub_add_norm_sub (f s) (avgc (fun e => f (frz p nx s e)))
      (avgc (fun e => ∫ ω, f (run (frz p nx) i (frz p nx s e) ω) ∂W))
    linarith

/-- Leaving the disk of radius `G`. -/
def outG (G : ℝ) (s : St) : Prop := G < nm s.x

lemma inG_nx' {r G : ℝ} (hr : 0 ≤ r) (s : St) (e : Dir) (h : InG r G s) (hp : ¬ outG G s) :
    InG r G (nx r s e) :=
  ⟨good_nx hr s e h.1, by
    have := nm_step_le s.x e; simp only [outG, not_lt] at hp; change nm (s.x + vec e) ≤ _; linarith⟩

/-- **The expected number of crossings** before leaving, uniformly in the truncation. -/
lemma mean_cross {r G : ℝ} (hr : 2 ≤ r) (hrG : 2 * r + 1 ≤ G) (hd : eps r ≤ al G - al (2 * r))
    (hl : lamU r G < 1) (i : ℕ) :
    ∫ ω, ((run (frz (outG G) (nx r)) i st₀ ω).c : ℝ) ∂W ≤ 1 / (1 - lamU r G) := by
  have hr0 : 0 < r := by linarith
  set N := 1 / (1 - lamU r G) with hN
  have hN0 : 0 < N := one_div_pos.2 (by linarith)
  have hNl : N * lamU r G + 1 = N := by rw [hN]; field_simp; ring
  have hD : 0 < al G - al r := by
    have := al_two hr0; have := dd_pos; have := eps_nonneg hr0.le; linarith
  let F : ℕ → Site → ℝ := fun c _ => c + N
  let K : ℕ → Site → ℝ := fun c x => c + N * ((al G + eps r - pk x) / (al G - al r))
  have hpk : ∀ y : Site, r < nm y → nm y ≤ G + 1 → pk y ≤ al G + eps r := by
    intro y h1 h2
    have hy : y ≠ 0 := by rintro rfl; simp at h1; linarith
    by_cases h3 : nm y ≤ G - 1
    · have h4 := (abs_le.1 (pk_asymp hy)).2
      have h5 : C₀ / nm y ≤ eps r := by
        rw [eps, div_le_div_iff₀ (by linarith) hr0]
        nlinarith [mul_nonneg C₀_nonneg hr0.le, mul_nonneg C₀_nonneg (nm_nonneg y),
          mul_nonneg κ_pos.le (nm_nonneg y)]
      have := al_mono (by linarith) (h3.trans (by linarith : G - 1 ≤ G))
      linarith
    · have h4 := (abs_le.1 (pk_shell (r := G) (x := y) (by linarith)
        (abs_le.2 ⟨by linarith, by linarith⟩))).2
      have := eps_anti hr0 (by linarith : r ≤ G)
      linarith
  have hsub : ∀ s, InG r G s → ¬ outG G s →
      avg (fun e => if (nx r s e).out then K (nx r s e).c (nx r s e).x else F (nx r s e).c (nx r s e).x)
      ≤ if s.out then K s.c s.x else F s.c s.x := by
    intro s hs _
    refine cross_super hs.1 (fun _ => by simp [F]) (fun ho => ?_) (fun y hy _ => ?_) (fun y hy _ => ?_)
    · have h0 : s.x ≠ 0 := by
        intro h; have := hs.1.1 ho; rw [h] at this; simp at this; linarith
      have h3 := avg_pk h0
      have h7 : ∀ (a b d : ℝ) (g : Dir → ℝ), avg (fun e => a + N * ((b - g e) / d)) =
          a + N * ((b - avg g) / d) := by intro a b d g; simp only [avg_eq]; ring
      simp only [K]
      rw [h7, h3]
    · have h4 := (abs_le.1 (pk_shell (r := 2 * r) (by linarith) hy)).1
      have h5 := eps_anti hr0 (by linarith : r ≤ 2 * r)
      have h6 : (al G + eps r - pk y) / (al G - al r) ≤ lamU r G := by
        rw [lamU]; exact div_le_div_of_nonneg_right (by linarith) hD.le
      have := mul_le_mul_of_nonneg_left h6 hN0.le
      simp only [K, F]; push_cast; linarith
    · have h4 := (abs_le.1 (pk_shell hr hy)).2
      have h6 : 1 ≤ (al G + eps r - pk y) / (al G - al r) := by
        rw [one_le_div hD]; linarith
      have := mul_le_mul_of_nonneg_left h6 hN0.le
      simp only [K, F]; linarith
  have hst : InG r G st₀ := ⟨good_st₀ hr0.le, by simp [st₀]; linarith⟩
  have hinv : ∀ s e, InG r G s → InG r G (frz (outG G) (nx r) s e) := by
    intro s e hs; unfold frz; split_ifs with h
    · exact hs
    · exact inG_nx' hr0.le s e hs h
  have h1 := ost' (nx := frz (outG G) (nx r)) (p := outG G) (I := InG r G) hinv
    (f := fun s => if s.out then K s.c s.x else F s.c s.x)
    (fun s hs hp => by
      have : ∀ e, frz (outG G) (nx r) s e = nx r s e := fun e => by simp [frz, hp]
      simp only [this]; exact hsub s hs hp) i st₀ hst
  have e : frz (outG G) (frz (outG G) (nx r)) = frz (outG G) (nx r) := by
    funext s e; unfold frz; split_ifs <;> rfl
  rw [e] at h1
  refine le_trans (integral_mono (((dep_run _ i st₀).comp fun s : St => (s.c : ℝ)).integrable)
    (((dep_run _ i st₀).comp fun s : St => if s.out then K s.c s.x else F s.c s.x).integrable) fun ω => ?_)
    (h1.trans (by simp [st₀, F]))
  have hg := run_inv (nx := frz (outG G) (nx r)) hinv hst ω i
  simp only
  split_ifs with ho
  · have := hpk _ (hg.1.1 ho) hg.2
    have : 0 ≤ N * ((al G + eps r - pk (run (frz (outG G) (nx r)) i st₀ ω).x) / (al G - al r)) :=
      mul_nonneg hN0.le (div_nonneg (by linarith) hD.le)
    simp only [K]; linarith
  · simp only [F]; linarith

/-! ### The transform -/

/-- The value of the transform in terms of the kernel. -/
noncomputable def trA (r G : ℝ) (σ z : ℂ) : ℂ :=
  let lam : ℂ := ((al G - al (2 * r)) / (al G - al r) : ℝ)
  z * (1 - lam) / (1 + (σ⁻¹ - 1) * al (2 * r) - z * lam * (1 + (σ⁻¹ - 1) * al r))

/-- The inner function. -/
noncomputable def phi (σ : ℂ) (x : Site) : ℂ := 1 + (σ⁻¹ - 1) * (pk x + if x = 0 then 1 else 0)

/-- The outer function with inner value `B`. -/
noncomputable def chi (r G : ℝ) (B : ℂ) (x : Site) : ℂ :=
  1 + (B - 1) * ((al G - pk x) / (al G - al r) : ℝ)

/-- The function of the state. -/
noncomputable def trF (r G : ℝ) (σ z : ℂ) (s : St) : ℂ :=
  σ ^ s.v * z ^ s.c * if s.out then chi r G (trA r G σ z * (1 + (σ⁻¹ - 1) * al r)) s.x
    else trA r G σ z * phi σ s.x

lemma trF_norm_step {σ z : ℂ} (hσ : ‖σ‖ = 1) (hz : ‖z‖ = 1) (v c : ℕ) (w : ℂ) :
    ‖σ ^ v * z ^ c * w‖ = ‖w‖ := by simp [hσ, hz]

/-- The harmonicity defect, controlled at the two circles. -/
lemma trF_defect {r G : ℝ} (hr : 2 ≤ r) (hd : 0 < al G - al r) {σ z : ℂ}
    (hσ : ‖σ‖ = 1) (hz : ‖z‖ = 1)
    (hA : 1 + (σ⁻¹ - 1) * al (2 * r) -
      z * ((al G - al (2 * r)) / (al G - al r) : ℝ) * (1 + (σ⁻¹ - 1) * al r) ≠ 0)
    {δ : ℝ} (hδ : (‖trA r G σ z‖ * ‖σ⁻¹ - 1‖ +
      ‖trA r G σ z * (1 + (σ⁻¹ - 1) * al r) - 1‖ / (al G - al r)) * eps r ≤ δ)
    (s : St) (hs : InG r G s) :
    ‖trF r G σ z s - avgc (fun e => trF r G σ z (nx r s e))‖ ≤
      avg (fun e => δ * (2 * ((nx r s e).c : ℝ) + if (nx r s e).out then 0 else 1)) -
        δ * (2 * (s.c : ℝ) + if s.out then 0 else 1) := by
  have hr0 : 0 < r := by linarith
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
  set A := trA r G σ z with hAdef
  set β := σ⁻¹ - 1 with hβ
  set B := A * (1 + β * al r) with hB
  set D := al G - al r with hD
  have hAe : A * (1 + β * al (2 * r)) = z * (1 + (B - 1) * ((al G - al (2 * r)) / D : ℝ)) := by
    have : A * (1 + β * al (2 * r) - z * ((al G - al (2 * r)) / D : ℝ) * (1 + β * al r)) =
        z * (1 - ((al G - al (2 * r)) / D : ℝ)) := by
      rw [hAdef, trA]; exact div_mul_cancel₀ _ hA
    rw [hB]; linear_combination this
  have hchi : ∀ y, chi r G B y = 1 + (B - 1) * ((al G - pk y) / D : ℝ) := fun y => rfl
  have hσβ : σ * (1 + β) = 1 := by rw [hβ]; field_simp; ring
  -- the value of the function before the phase is updated
  let T : Dir → ℂ := fun e => σ ^ s.v * z ^ s.c *
    if s.out then chi r G B (s.x + vec e) else A * (1 + β * pk (s.x + vec e))
  have hT : trF r G σ z s = avgc T := by
    have hlin : ∀ (a b : ℂ) (g : Dir → ℝ), avgc (fun e => a + b * (g e : ℂ)) = a + b * (avg g : ℂ) := by
      intro a b g; rw [← avgc_ofReal]; simp only [avgc_eq]; ring
    have hmul : ∀ (a : ℂ) (g : Dir → ℂ), avgc (fun e => a * g e) = a * avgc g := by
      intro a g; simp only [avgc_eq]; ring
    by_cases ho : s.out = true
    · have h0 : s.x ≠ 0 := by
        intro h; have := hs.1.1 ho; rw [h] at this; simp at this; linarith
      have h3 := avg_pk h0
      have h7 : avg (fun e => (al G - pk (s.x + vec e)) / D) = (al G - pk s.x) / D := by
        rw [← h3]; simp only [avg_eq]; ring
      simp only [T, trF, ho, ite_true, hmul]
      congr 1
      simp only [chi]
      rw [hlin, h7]
    · have h3 := pk_lap s.x
      simp only [T, trF, ho, ite_false, hmul, Bool.false_eq_true]
      congr 2
      rw [hlin, h3, phi]; by_cases h0 : s.x = 0 <;> simp [h0, hβ]
  have hstep : ∀ e, ‖T e - trF r G σ z (nx r s e)‖ ≤
      δ * (2 * ((nx r s e).c : ℝ) + if (nx r s e).out then 0 else 1) -
        δ * (2 * (s.c : ℝ) + if s.out then 0 else 1) := by
    intro e
    set y := s.x + vec e with hy
    have hlow := nm_step_ge s.x e
    have hupp := nm_step_le s.x e
    have hphi : ∀ x : Site, x ≠ 0 → phi σ x = 1 + β * pk x := by intro x hx; simp [phi, hx, hβ]
    have hshell : ∀ (ρ : ℝ), |pk y - al ρ| ≤ eps r →
        ‖A * β * ((pk y - al ρ : ℝ) : ℂ) + (B - 1) * (((pk y - al ρ) / D : ℝ) : ℂ)‖ ≤ δ := by
      intro ρ h
      refine le_trans ((norm_add_le _ _).trans ?_) hδ
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_div, abs_of_pos hd, add_mul]
      have h1 := mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg A) (norm_nonneg β))
      have h2 := mul_le_mul_of_nonneg_left h (div_nonneg (norm_nonneg (B - 1)) hd.le)
      refine add_le_add h1 (le_trans (le_of_eq ?_) h2)
      ring
    by_cases ho : s.out = true
    · have hx := hs.1.1 ho
      have hy0 : y ≠ 0 := by
        intro h; change _ ≤ nm y at hlow; rw [h, nm_zero] at hlow; linarith
      by_cases hin : r < nm y
      · have e1 : nx r s e = ⟨y, true, s.c, s.v⟩ := by
          simp only [nx, ho, ← hy, hin, hy0]; simp
        rw [e1]; simp only [T, trF, ho, ite_true, ← hy]
        rw [← hAdef, ← hβ, ← hB]; simp
      · have e1 : nx r s e = ⟨y, false, s.c, s.v⟩ := by
          simp only [nx, ho, ← hy, hin, hy0]; simp
        rw [e1]; simp only [T, trF, ho, ite_true, Bool.false_eq_true, ite_false, ← hy]
        rw [← mul_sub, trF_norm_step hσ hz, hphi y hy0, ← norm_neg]
        have h1 := hshell r ((pk_shell hr (by
          change _ ≤ nm y at hlow; exact abs_le.2 ⟨by linarith, by linarith⟩)))
        refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq (by ring)))
        congr 1
        rw [hchi]
        have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
        push_cast
        have e2 : ((al G : ℂ) - pk y) / D = 1 - (pk y - al r) / D := by
          rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hD', hD]; push_cast; ring
        rw [e2]
        linear_combination hB
    · have ho' : s.out = false := by simpa using ho
      have hx := hs.1.2 ho'
      by_cases hex : 2 * r < nm y
      · have hy0 : y ≠ 0 := by
          intro h; rw [h, nm_zero] at hex; linarith
        have e1 : nx r s e = ⟨y, true, s.c + 1, s.v⟩ := by
          simp only [nx, ho', ← hy, hex, hy0]; simp
        rw [e1]; simp only [T, trF, ho', ite_true, Bool.false_eq_true, ite_false, ← hy]
        rw [pow_succ, show σ ^ s.v * z ^ s.c * (A * (1 + β * (pk y : ℂ))) -
          σ ^ s.v * (z ^ s.c * z) * chi r G (trA r G σ z * (1 + (σ⁻¹ - 1) * al r)) y =
          σ ^ s.v * z ^ s.c * (A * (1 + β * (pk y : ℂ)) - z * chi r G B y) by rw [hB]; ring,
          trF_norm_step hσ hz]
        have h0 := (pk_shell (r := 2 * r) (by linarith) (x := y) (by
          change nm y ≤ _ at hupp; exact abs_le.2 ⟨by linarith, by linarith⟩)).trans
          (eps_anti hr0 (by linarith : r ≤ 2 * r))
        have e3 : A * (1 + β * (pk y : ℂ)) - z * chi r G B y =
            A * β * ((pk y - al (2 * r) : ℝ) : ℂ) + z * ((B - 1) * (((pk y - al (2 * r)) / D : ℝ) : ℂ)) := by
          rw [hchi]
          push_cast at hAe ⊢
          linear_combination hAe
        rw [e3]
        refine ((norm_add_le _ _).trans (le_trans ?_ hδ)).trans (le_of_eq (by push_cast; ring))
        rw [norm_mul, norm_mul, norm_mul, norm_mul, hz, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hd, add_mul]
        have h1 := mul_le_mul_of_nonneg_left h0 (mul_nonneg (norm_nonneg A) (norm_nonneg β))
        have h2 := mul_le_mul_of_nonneg_left h0 (div_nonneg (norm_nonneg (B - 1)) hd.le)
        refine add_le_add h1 (le_trans (le_of_eq ?_) h2)
        ring
      · have e1 : nx r s e = ⟨y, false, s.c, if y = 0 then s.v + 1 else s.v⟩ := by
          simp only [nx, ho', ← hy, hex]; simp
        have e2 : T e = trF r G σ z (nx r s e) := by
          rw [e1]; simp only [T, trF, ho', Bool.false_eq_true, ite_false, ← hy]
          by_cases hy0 : y = 0
          · simp only [hy0, ite_true, phi, pk_zero, pow_succ]
            push_cast
            linear_combination (-(σ ^ s.v * z ^ s.c * A)) * hσβ
          · rw [ite_eq_right hy0, hphi y hy0]
        rw [e2, e1, ho']; simp
  rw [hT, ← avgc_sub]
  refine (norm_avgc_le _).trans ((avg_mono hstep).trans (le_of_eq ?_))
  simp only [avg_eq]; ring

/-- The number of visits to the origin through time `t`, time zero included. -/
def ell (t : ℕ) (ω : Steps) : ℕ := ((Finset.range (t + 1)).filter fun j => pos ω j = 0).card

lemma dep_ell (t : ℕ) : Dep t (ell t) := by
  intro ω ω' h
  refine congrArg Finset.card (Finset.filter_congr fun j hj => ?_)
  rw [show pos ω j = pos ω' j from (dep_pos j).mono (by simpa [Nat.lt_succ_iff] using hj) ω ω' h]

lemma ell_succ (t : ℕ) (ω : Steps) : ell (t + 1) ω = ell t ω + if pos ω (t + 1) = 0 then 1 else 0 := by
  rw [ell, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]; rfl
  · rfl

lemma run_v (r : ℝ) (t : ℕ) (ω : Steps) : (run (nx r) t st₀ ω).v = ell t ω := by
  induction t with
  | zero => simp [st₀, ell, Finset.filter_singleton]
  | succ t ih =>
    rw [run_succ, ell_succ, ← ih]
    have h : (run (nx r) t st₀ ω).x + vec (ω t) = pos ω (t + 1) := by rw [run_x₀, pos_succ]
    simp only [nx, h]; split_ifs <;> rfl

lemma measurable_tau (G : ℝ) : Measurable (tau G) := by
  have h1 : ∀ k, MeasurableSet {ω | G < nm (pos ω k) ∧ ∀ j < k, nm (pos ω j) ≤ G} := fun k =>
    ((((dep_pos k).comp fun x => G < nm x).measurableSet).inter
      (Dep.measurableSet (k := k) fun ω ω' h => propext (forall₂_congr fun j hj => by
        rw [show pos ω j = pos ω' j from (dep_pos j).mono hj.le ω ω' h])))
  refine measurable_to_countable' fun k => ?_
  by_cases hk : k = 0
  · have : tau G ⁻¹' {k} = {ω | G < nm (pos ω 0)} ∪ ⋂ i, {ω | G < nm (pos ω i)}ᶜ := by
      ext ω
      simp only [hk, mem_preimage, mem_singleton_iff, tau, Nat.sInf_eq_zero, mem_union, mem_iInter,
        mem_compl_iff, mem_ofPred_eq, Set.eq_empty_iff_forall_notMem]
    rw [this]
    exact ((dep_pos 0).comp fun x => G < nm x).measurableSet.union
      (MeasurableSet.iInter fun i => ((dep_pos i).comp fun x => G < nm x).measurableSet.compl)
  · have : tau G ⁻¹' {k} = {ω | G < nm (pos ω k) ∧ ∀ j < k, nm (pos ω j) ≤ G} := by
      ext ω
      constructor
      · intro h
        have h2 : ∃ i, G < nm (pos ω i) := by
          by_contra h3; push Not at h3
          apply hk; rw [← (h : tau G ω = k)]
          exact Nat.sInf_eq_zero.2 (Or.inr (Set.eq_empty_iff_forall_notMem.2 fun i hi => absurd hi (not_lt.2 (h3 i))))
        have := tau_spec h2
        rw [(h : tau G ω = k)] at this; exact this
      · intro h; exact tau_unique h.1 h.2
    rw [this]; exact h1 k

lemma meas_at {N : Steps → ℕ} (hN : Measurable N) {P : ℕ → Steps → Prop}
    (hP : ∀ k, MeasurableSet {ω | P k ω}) : MeasurableSet {ω | P (N ω) ω} := by
  have : {ω | P (N ω) ω} = ⋃ k, N ⁻¹' {k} ∩ {ω | P k ω} := by ext ω; simp
  rw [this]
  exact MeasurableSet.iUnion fun k => (hN (measurableSet_singleton k)).inter (hP k)

lemma meas_run_tau {S : Type*} {nx : S → Dir → S} {G : ℝ} (s : S) {α : Type*} [MeasurableSpace α]
    (f : S → α) : Measurable (fun ω => f (run nx (tau G ω) s ω)) := fun t _ =>
  meas_at (measurable_tau G) (P := fun k ω => f (run nx k s ω) ∈ t) fun k => meas_run k s fun z => f z ∈ t

lemma measurable_Cnt (r G : ℝ) : Measurable (Cnt r G) := meas_run_tau st₀ St.c

lemma measurable_ell_tau (G : ℝ) : Measurable fun ω => ell (tau G ω) ω := by
  have := meas_run_tau (nx := nx 1) (G := G) st₀ St.v
  simpa only [run_v] using this

lemma pk_bd {x : Site} {T : ℝ} (h : nm x ≤ T) : pk x ≤ |al T| + C₀ := by
  by_cases h0 : x = 0
  · rw [h0, pk_zero]; have := abs_nonneg (al T); have := C₀_nonneg; linarith
  · have h1 := (abs_le.1 (pk_asymp h0)).2
    have h2 : C₀ / nm x ≤ C₀ := div_le_self C₀_nonneg (one_le_nm h0)
    have h3 := al_mono (by linarith [one_le_nm h0]) h
    linarith [le_abs_self (al T)]

/-- **The transform at the exit from the disk of radius `G`.** -/
lemma transform {r G : ℝ} (hr : 2 ≤ r) (hrG : 2 * r + 1 ≤ G) (hd : eps r ≤ al G - al (2 * r))
    (hl : lamU r G < 1) {σ z : ℂ} (hσ : ‖σ‖ = 1) (hz : ‖z‖ = 1)
    (hA : 1 + (σ⁻¹ - 1) * al (2 * r) -
      z * ((al G - al (2 * r)) / (al G - al r) : ℝ) * (1 + (σ⁻¹ - 1) * al r) ≠ 0)
    {δ : ℝ} (hδ : (‖trA r G σ z‖ * ‖σ⁻¹ - 1‖ +
      ‖trA r G σ z * (1 + (σ⁻¹ - 1) * al r) - 1‖ / (al G - al r)) * eps r ≤ δ) :
    ‖trA r G σ z - ∫ ω, σ ^ ell (tau G ω) ω * z ^ Cnt r G ω ∂W‖ ≤ δ * (2 * (1 / (1 - lamU r G)) + 2) := by
  classical
  have hr0 : 0 < r := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
  have hD : 0 < al G - al r := by
    have := al_two hr0; have := dd_pos; have := eps_nonneg hr0.le; linarith
  set A := trA r G σ z with hAdef
  set B := A * (1 + (σ⁻¹ - 1) * al r) with hB
  have he := eps_nonneg hr0.le
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have hδ1 : ‖B - 1‖ / (al G - al r) * eps r ≤ δ := by
    refine le_trans ?_ hδ
    refine mul_le_mul_of_nonneg_right ?_ he
    have : 0 ≤ ‖A‖ * ‖σ⁻¹ - 1‖ := by positivity
    linarith
  have hst : InG r G st₀ := ⟨good_st₀ hr0.le, by simp [st₀]; linarith⟩
  have hinv : ∀ s e, InG r G s → InG r G (frz (outG G) (nx r) s e) := by
    intro s e hs; unfold frz; split_ifs with h
    · exact hs
    · exact inG_nx' hr0.le s e hs h
  -- a bound on the function
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 ≤ M ∧ ∀ s, InG r G s → ‖trF r G σ z s‖ ≤ M := by
    set P := |al (G + 1)| + C₀ with hP
    have hP0 : 0 ≤ P := add_nonneg (abs_nonneg _) C₀_nonneg
    refine ⟨(1 + ‖B - 1‖ * ((|al G| + P) / (al G - al r))) + ‖A‖ * (1 + ‖σ⁻¹ - 1‖ * (P + 1)), by positivity,
      fun s hs => ?_⟩
    have h1 := pk_bd hs.2
    have h0 := pk_nonneg s.x
    rw [trF, trF_norm_step hσ hz, ← hAdef, ← hB]
    split_ifs with ho
    · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      rw [chi]
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hD]
      gcongr
      exact (abs_sub _ _).trans (add_le_add le_rfl (by rw [abs_of_nonneg h0]; exact h1))
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [phi, norm_mul]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul]
      gcongr
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
      · split_ifs <;> simp
  have hf0 : trF r G σ z st₀ = A := by
    simp only [trF, st₀, phi, pk_zero, ← hAdef]
    simp; field_simp
  have hlive := live_ball_tendsto (nx := nx r) (p := outG G) St.x (fun _ _ => rfl) hG0
    (fun s h => not_lt.1 h) (s := st₀) hst.2
  have key : ∀ i, ‖A - ∫ ω, σ ^ ell (tau G ω) ω * z ^ Cnt r G ω ∂W‖ ≤
      δ * (2 * (1 / (1 - lamU r G)) + 2) + (M + 1) * live (nx r) (outG G) st₀ i := by
    intro i
    have h1 := ost_approx (nx := nx r) (p := outG G) (I := InG r G) (f := trF r G σ z)
      (g := fun s => δ * (2 * (s.c : ℝ) + if s.out then 0 else 1)) (fun s e => inG_nx' hr0.le s e)
      (fun s hs _ => trF_defect hr hD hσ hz hA hδ s hs) i st₀ hst
    rw [hf0] at h1
    have h2 : ∫ ω, δ * (2 * ((run (frz (outG G) (nx r)) i st₀ ω).c : ℝ) +
        if (run (frz (outG G) (nx r)) i st₀ ω).out then 0 else 1) ∂W ≤ δ * (2 * (1 / (1 - lamU r G)) + 1) := by
      have hi1 : Integrable (fun ω => ((run (frz (outG G) (nx r)) i st₀ ω).c : ℝ)) W :=
        ((dep_run _ i st₀).comp fun s : St => (s.c : ℝ)).integrable
      calc _ ≤ ∫ ω, δ * (2 * ((run (frz (outG G) (nx r)) i st₀ ω).c : ℝ) + 1) ∂W := by
            refine integral_mono ((dep_run _ i st₀).comp fun s : St =>
              δ * (2 * (s.c : ℝ) + if s.out then 0 else 1)).integrable
              (((hi1.const_mul 2).add (integrable_const 1)).const_mul δ) fun ω => ?_
            refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hδ0
            split_ifs <;> norm_num
        _ = δ * (2 * ∫ ω, ((run (frz (outG G) (nx r)) i st₀ ω).c : ℝ) ∂W + 1) := by
            rw [integral_const_mul, integral_add (hi1.const_mul 2) (integrable_const 1), integral_const_mul]
            simp
        _ ≤ _ := by
            have := mean_cross hr hrG hd hl i
            gcongr
    have h3 : ‖(∫ ω, trF r G σ z (run (frz (outG G) (nx r)) i st₀ ω) ∂W) -
        ∫ ω, σ ^ ell (tau G ω) ω * z ^ Cnt r G ω ∂W‖ ≤ δ + (M + 1) * live (nx r) (outG G) st₀ i := by
      have hi1 : Integrable (fun ω => trF r G σ z (run (frz (outG G) (nx r)) i st₀ ω)) W :=
        ((dep_run _ i st₀).comp _).integrable
      have hi2 : Integrable (fun ω => σ ^ ell (tau G ω) ω * z ^ Cnt r G ω) W := by
        have h4 := meas_run_tau (nx := nx r) (G := G) st₀ (fun s => σ ^ s.v * z ^ s.c)
        simp only [run_v] at h4
        refine Integrable.of_bound h4.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
        simp [hσ, hz]
      rw [← integral_sub hi1 hi2]
      have hml : MeasurableSet {ω | ¬ outG G (run (frz (outG G) (nx r)) i st₀ ω)} :=
        ((dep_run _ i st₀).comp fun s => ¬ outG G s).measurableSet
      have hi3 : Integrable (fun ω => δ + {ω | ¬ outG G (run (frz (outG G) (nx r)) i st₀ ω)}.indicator
          (fun _ => M + 1) ω) W := (integrable_const δ).add ((integrable_const (M + 1)).indicator hml)
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hi1.sub hi2).norm hi3 ?_).trans ?_)
      · filter_upwards [leave_as hG0] with ω hω
        have hT : ‖σ ^ ell (tau G ω) ω * z ^ Cnt r G ω‖ = 1 := by simp [hσ, hz]
        have hg := run_inv (nx := frz (outG G) (nx r)) hinv hst ω i
        by_cases ho : outG G (run (frz (outG G) (nx r)) i st₀ ω)
        · rw [indicator_of_notMem (by simpa using ho), add_zero]
          rcases frz_cases (nx := nx r) (p := outG G) i st₀ ω with ⟨j, _, e, h5, h6⟩ | ⟨e, h5⟩
          · have hj : tau G ω = j := by
              refine tau_unique ?_ fun l hl => ?_
              · have := h5; rw [outG, run_x₀] at this; exact this
              · have := h6 l hl; rw [outG, run_x₀] at this; exact not_lt.1 this
            have hout : (run (nx r) j st₀ ω).out = true := by
              rw [e] at hg ho
              by_contra h7
              have h8 := hg.1.2 (by simpa using h7)
              have h9 : G < _ := ho
              linarith
            simp only [Pi.sub_apply]
            rw [e, trF, hout, run_v, Cnt, hj]
            simp only [ite_true]
            rw [← hAdef, ← hB, ← mul_sub_one, trF_norm_step hσ hz, chi]
            rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hD]
            rw [e] at hg ho
            have h9 : G < _ := ho
            have h10 := (pk_shell (r := G) (by linarith) (abs_le.2 ⟨by linarith, by linarith [hg.2]⟩)).trans
              (eps_anti hr0 (by linarith : r ≤ G))
            rw [abs_sub_comm]
            refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h10
              (div_nonneg (norm_nonneg (B - 1)) hD.le)).trans hδ1)
            ring
          · exact absurd ho (by rw [e]; exact h5 i le_rfl)
        · rw [indicator_of_mem (by simpa using ho)]
          refine (norm_sub_le _ _).trans ?_
          have := hM _ hg
          rw [hT]; linarith
      · rw [integral_add (integrable_const δ) ((integrable_const (M + 1)).indicator hml),
          integral_indicator_const _ hml]
        simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
        rw [mul_comm]; rfl
    have h4 := norm_sub_le_norm_sub_add_norm_sub A
      (∫ ω, trF r G σ z (run (frz (outG G) (nx r)) i st₀ ω) ∂W)
      (∫ ω, σ ^ ell (tau G ω) ω * z ^ Cnt r G ω ∂W)
    have h5 : (0 : ℝ) ≤ δ * (2 * ((st₀).c : ℝ) + if (st₀).out then 0 else 1) :=
      mul_nonneg hδ0 (by split_ifs <;> positivity)
    linarith
  have h := (hlive.const_mul (M + 1)).const_add (δ * (2 * (1 / (1 - lamU r G)) + 2))
  rw [mul_zero, add_zero] at h
  exact ge_of_tendsto' h key

end PlanarShortWindows
