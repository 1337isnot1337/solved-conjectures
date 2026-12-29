import Conjectures.HilbertRenormingPackingConstant.Step1

/-!
# Theorem 1, Steps 2–4: from (S_m) to (S_{m+1})

The induction step of Section 4 for one packing, with explicit error terms. The new constant is
`λ' = min(λ/4, t η_M²/4)` with `t = λ/8`; it depends only on `λ` and on `M`.
-/

namespace HilbertRenormingPackingConstant

open Metric Set Finset
open scoped RealInnerProductSpace

/-- The sequence `η₀ = λ/16`, `η_l = t η_{l-1}² / 8` with `t = λ/8` (Step 2). -/
noncomputable def etaSeq (lam : ℝ) : ℕ → ℝ
  | 0 => lam / 16
  | l + 1 => lam / 8 * etaSeq lam l ^ 2 / 8

/-- The new constant `λ'`, with the smallest possible `η' ≥ η_M` inserted. -/
noncomputable def gfun (M : ℕ) (lam : ℝ) : ℝ := min (lam / 4) (lam / 8 * etaSeq lam M ^ 2 / 4)

/-- The admissible error size in Step 1 for a given `λ`. -/
noncomputable def betaF (M : ℕ) (lam : ℝ) : ℝ := min (lam / 6) (lam / 8 * etaSeq lam M ^ 2 / 12)

theorem etaSeq_pos_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (l : ℕ) :
    0 < etaSeq lam l ∧ etaSeq lam l ≤ lam / 16 := by
  induction l with
  | zero => exact ⟨by simp [etaSeq]; linarith, by simp [etaSeq]⟩
  | succ l ih =>
    obtain ⟨a, b⟩ := ih
    refine ⟨by simp only [etaSeq]; positivity, ?_⟩
    simp only [etaSeq]
    have : etaSeq lam l ^ 2 ≤ (lam / 16) ^ 2 := pow_le_pow_left₀ a.le b 2
    nlinarith

theorem etaSeq_succ_lt {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (l : ℕ) :
    etaSeq lam (l + 1) < etaSeq lam l := by
  obtain ⟨a, b⟩ := etaSeq_pos_le h0 h1 l
  simp only [etaSeq]
  nlinarith

theorem etaSeq_anti {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) : Antitone (etaSeq lam) :=
  antitone_nat_of_succ_le fun l => (etaSeq_succ_lt h0 h1 l).le

theorem gfun_pos_le {M : ℕ} {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    0 < gfun M lam ∧ gfun M lam ≤ 1 := by
  have := (etaSeq_pos_le h0 h1 M).1
  exact ⟨lt_min (by linarith) (by positivity), (min_le_left _ _).trans (by linarith)⟩

theorem betaF_pos_le {M : ℕ} {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    0 < betaF M lam ∧ betaF M lam ≤ 1 := by
  have := (etaSeq_pos_le h0 h1 M).1
  exact ⟨lt_min (by linarith) (by positivity), (min_le_left _ _).trans (by linarith)⟩

/-- The identity `|g - th|² = (1-t)|g|² + t|g-h|² - t(1-t)|h|²`. -/
theorem norm_sub_smul_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g h : H) (t : ℝ) :
    ‖g - t • h‖ ^ 2 = (1 - t) * ‖g‖ ^ 2 + t * ‖g - h‖ ^ 2 - t * (1 - t) * ‖h‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real g h, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem alg13 {t θ σ ηp G GH Hn : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8) (hθ : 0 ≤ θ)
    (hσ : 0 ≤ σ) (e1 : 2 - θ ≤ G) (e2 : ηp ^ 2 ≤ GH) (e3 : Hn ≤ 2 + σ) :
    2 * (1 - t) ^ 2 + t * ηp ^ 2 - θ - σ ≤ (1 - t) * G + t * GH - t * (1 - t) * Hn := by
  have a1 : 0 ≤ (1 - t) * (G - (2 - θ)) := mul_nonneg (by linarith) (by linarith)
  have a2 : 0 ≤ t * (GH - ηp ^ 2) := mul_nonneg ht0.le (by linarith)
  have a3 : 0 ≤ t * (1 - t) * (2 + σ - Hn) := mul_nonneg (mul_nonneg ht0.le (by linarith))
    (by linarith)
  have a4 : 0 ≤ t * θ := mul_nonneg ht0.le hθ
  have a5 : 0 ≤ σ * (1 - t + t ^ 2) := mul_nonneg hσ (by nlinarith)
  nlinarith

theorem algL {lam t σ β θ ηp B Z : ℝ} (ht : t = lam / 8) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hσ0 : 0 ≤ σ) (hσβ : σ ≤ β / 16) (hβ : β ≤ lam / 6) (hθσ : θ ≤ σ)
    (hB : B ≤ 2 - lam + t ^ 2 * (2 + σ) + 2 * t * β)
    (hZ : Z ≤ 2 - (2 * (1 - t) ^ 2 + t * ηp ^ 2 - θ - σ)) : B + Z ≤ 2 - lam / 4 := by
  subst ht
  have : 0 ≤ lam / 8 * ηp ^ 2 := by positivity
  have : (lam / 8) ^ 2 * σ ≤ σ := by
    have : (lam / 8) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have : 2 * (lam / 8) * β ≤ β / 4 := by nlinarith
  nlinarith

theorem algC {t σ θ ηs ηp hn Q Z : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8) (hσ0 : 0 ≤ σ)
    (hθσ : θ ≤ σ) (hηs0 : 0 ≤ ηs) (hηs1 : ηs ≤ 1)
    (hsp : 8 * ηs = t * ηp ^ 2) (hhn0 : 0 ≤ hn) (hhn1 : hn ≤ 3 / 2) (hhn2 : hn ^ 2 ≤ 2 + σ)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ ηs + (1 - t) * hn)
    (hZ : Z ≤ 2 - (2 * (1 - t) ^ 2 + t * ηp ^ 2 - θ - σ)) :
    Q ^ 2 + Z ≤ 2 - (t * ηp ^ 2) / 2 + 3 * σ := by
  have e2 : Q ^ 2 ≤ (ηs + (1 - t) * hn) ^ 2 := pow_le_pow_left₀ hQ0 hQ 2
  have h1t : 0 ≤ 1 - t := by linarith
  have b1 : (1 - t) ^ 2 * hn ^ 2 ≤ (1 - t) ^ 2 * (2 + σ) :=
    mul_le_mul_of_nonneg_left hhn2 (by positivity)
  have b2 : (1 - t) ^ 2 * σ ≤ σ := by
    have : (1 - t) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have b3 : ηs ^ 2 ≤ ηs := by nlinarith
  have b4 : 2 * ηs * ((1 - t) * hn) ≤ 3 * ηs := by
    have : (1 - t) * hn ≤ 3 / 2 := by nlinarith
    nlinarith
  have e3 : (ηs + (1 - t) * hn) ^ 2 ≤ 4 * ηs + 2 * (1 - t) ^ 2 + σ := by nlinarith
  nlinarith

theorem algLbs {lam β σ V2 IP Hn : ℝ} (hlam0 : 0 < lam) (hβ : β ≤ lam / 6)
    (hσβ : σ ≤ β / 16) (hV : V2 ≤ 2 - lam) (hIP : -β ≤ IP) (hHn : Hn ≤ 2 + σ) :
    V2 - 2 * IP + Hn ≤ (2 - lam / 8) ^ 2 := by
  nlinarith

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

set_option maxHeartbeats 400000 in
/-- **(S_m) implies (S_{m+1})** for one packing: Steps 1–4 of Section 4. -/
theorem step (hH : ¬ FiniteDimensional ℝ H) {D : Set (Y × H)} (hD : IsSep D) {R ρ R₀ : ℝ}
    (hDR : IsDenseBy R D) (hRR₀ : R ≤ R₀)
    (hρ : ∀ P : Set Y, IsSep P → ∃ x ∈ closedBall (0 : Y) ρ, ∀ p ∈ P, R₀ < ‖x - p‖)
    {M : ℕ}
    (hM : ∀ P : Finset Y, IsSep (P : Set Y) → (P : Set Y) ⊆ closedBall 0 (ρ + R₀) → P.card ≤ M)
    {m : ℕ} {lam θ ε : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hθ : 0 < θ)
    (hθβ : θ ≤ betaF M lam ^ 2 / 16) (hε : 0 ≤ ε) (hR2 : R ^ 2 ≤ 2 + ε)
    (hRδ : (R + Real.sqrt (2 * (ε + θ))) ^ 2 ≤ 2 + betaF M lam ^ 2 / 16)
    (hS : SProp (Ebox D ρ R₀) m lam θ) {θ' : ℝ} (hθ'0 : 0 < θ') (hθ'1 : θ' < 1) :
    SProp (Ebox D ρ R₀) (m + 1) (gfun M lam) θ' := by
  classical
  obtain ⟨z, L, hLE, hm, hL2, hL3, hL4⟩ := hS
  set E := Ebox D ρ R₀ with hE
  have hED : E ⊆ D := fun p hp => hp.1
  have hEr : ∀ p ∈ E, ‖p.1‖ ≤ ρ + R₀ := fun p hp => hp.2
  set β := betaF M lam with hβdef
  obtain ⟨hβ0, hβ1⟩ := betaF_pos_le (M := M) hlam0 hlam1
  set σ : ℝ := β ^ 2 / 16 with hσ
  have hσβ : σ ≤ β / 16 := by rw [hσ]; nlinarith
  set t : ℝ := lam / 8 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 8 := by rw [ht]; linarith
  set η := etaSeq lam with hη
  have hηM := (etaSeq_pos_le hlam0 hlam1 M).1
  have hβlam : β ≤ lam / 6 := min_le_left _ _
  have hβη : β ≤ t * η M ^ 2 / 12 := by
    have : β ≤ lam / 8 * etaSeq lam M ^ 2 / 12 := min_le_right _ _
    rw [ht]; linarith
  -- Step 1
  obtain ⟨ps, hpsE, hpsL, hh1, hh2, hh3⟩ := step1 hH hD hDR hRR₀ hρ hLE
    (fun p hp => by linarith [hL2 p hp]) hL3 hθ hε hR2 hβ0 hβ1 hRδ hL4
  set bs := ps.2 with hbs
  set h := bs - z with hh
  have hhn : ‖h‖ ≤ 3 / 2 := by nlinarith [norm_nonneg h]
  -- Step 2: choice of the empty shell
  have hshell : ∃ l, 1 ≤ l ∧ l ≤ M ∧ ∀ q ∈ E, q ∉ L →
      ¬ (η l < ‖q.2 - bs‖ ∧ ‖q.2 - bs‖ ≤ η (l - 1)) := by
    by_contra hcon
    push Not at hcon
    choose! f hfE hfL hf1 hf2 using hcon
    set T := insert ps ((Finset.Icc 1 M).image f) with hT
    have hTE : (T : Set (Y × H)) ⊆ E := by
      intro q hq
      rw [hT, Finset.coe_insert, Finset.coe_image] at hq
      rcases hq with rfl | ⟨l, hl, rfl⟩
      · exact hpsE
      · rw [Finset.coe_Icc, Set.mem_Icc] at hl; exact hfE l hl.1 hl.2
    have hTb : ∀ q ∈ T, ‖q.2 - bs‖ ≤ η 0 := by
      intro q hq
      rw [hT, Finset.mem_insert, Finset.mem_image] at hq
      rcases hq with rfl | ⟨l, hl, rfl⟩
      · rw [hbs, sub_self, norm_zero]; exact (etaSeq_pos_le hlam0 hlam1 0).1.le
      · rw [Finset.mem_Icc] at hl
        exact (hf2 l hl.1 hl.2).trans (etaSeq_anti hlam0 hlam1 (Nat.zero_le _))
    have hη0 : η 0 = lam / 16 := rfl
    have hTpair : ∀ p ∈ T, ∀ q ∈ T, ‖p.2 - q.2‖ < 2 := by
      intro p hp q hq
      have := norm_sub_le (p.2 - bs) (q.2 - bs)
      rw [sub_sub_sub_cancel_right] at this
      linarith [hTb p hp, hTb q hq]
    have hcard := card_le_M hD hM hTE hTpair
    have hinj : Set.InjOn f (Finset.Icc 1 M : Set ℕ) := by
      intro l hl l' hl' hll
      rw [Finset.coe_Icc, Set.mem_Icc] at hl hl'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 := hf1 l' hl'.1 hl'.2
        have h2 := hf2 l hl.1 hl.2
        have h3 : η (l' - 1) ≤ η l := etaSeq_anti hlam0 hlam1 (by omega)
        have h4 := hf2 l' hl'.1 hl'.2
        have h5 := hf1 l hl.1 hl.2
        rw [hll] at h5 h2
        have : η l ≤ η (l - 1) := etaSeq_anti hlam0 hlam1 (by omega)
        have h6 : η l' ≤ η l := etaSeq_anti hlam0 hlam1 hlt.le
        -- `η l < d ≤ η (l' - 1) ≤ η l`
        linarith
      · have h4 := hf2 l' hl'.1 hl'.2
        have h5 := hf1 l hl.1 hl.2
        rw [hll] at h5
        have h3 : η (l - 1) ≤ η l' := etaSeq_anti hlam0 hlam1 (by omega)
        have h1 := hf1 l' hl'.1 hl'.2
        have h2 := hf2 l hl.1 hl.2
        rw [hll] at h2
        linarith
    have hnotin : ps ∉ (Finset.Icc 1 M).image f := by
      intro hps
      obtain ⟨l, hl, hfl⟩ := Finset.mem_image.1 hps
      rw [Finset.mem_Icc] at hl
      have := hf1 l hl.1 hl.2
      rw [hfl, ← hbs, sub_self, norm_zero] at this
      linarith [(etaSeq_pos_le hlam0 hlam1 l).1]
    rw [hT, Finset.card_insert_of_notMem hnotin, Finset.card_image_of_injOn hinj,
      Nat.card_Icc] at hcard
    omega
  obtain ⟨l, hl1, hlM, hlempty⟩ := hshell
  set ηs := η l with hηs
  set ηp := η (l - 1) with hηp
  have hηsp : 8 * ηs = t * ηp ^ 2 := by
    rw [hηs, hηp, hη]
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    simp only [Nat.add_sub_cancel, etaSeq, ht]; ring
  have hηs0 := (etaSeq_pos_le hlam0 hlam1 l).1
  have hηs1 : ηs ≤ lam / 16 := (etaSeq_pos_le hlam0 hlam1 l).2
  have hηp0 := (etaSeq_pos_le hlam0 hlam1 (l - 1)).1
  have hηp1 : ηp ≤ lam / 16 := (etaSeq_pos_le hlam0 hlam1 (l - 1)).2
  have hηpM : η M ≤ ηp := etaSeq_anti hlam0 hlam1 (by omega)
  have hηpM2 : η M ^ 2 ≤ ηp ^ 2 := pow_le_pow_left₀ hηM.le hηpM 2
  -- the cluster `C`
  have hCfin : {q ∈ E | q ∉ L ∧ ‖q.2 - bs‖ ≤ ηs}.Finite := by
    refine (lemma4 hD hED hEr bs hηs0 ?_).subset fun q hq => ⟨hq.1, hq.2.2⟩
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  set C := hCfin.toFinset with hC
  have hmemC : ∀ q, q ∈ C ↔ q ∈ E ∧ q ∉ L ∧ ‖q.2 - bs‖ ≤ ηs := fun q => by
    rw [hC, Set.Finite.mem_toFinset]; rfl
  set L' := L ∪ C with hL'
  have hpsC : ps ∈ C := (hmemC ps).2 ⟨hpsE, hpsL, by rw [← hbs, sub_self, norm_zero]; exact hηs0.le⟩
  have h10 : ∀ q ∈ E, q ∉ L' → ηp < ‖q.2 - bs‖ := by
    intro q hq hqL'
    have hqL : q ∉ L := fun h' => hqL' (Finset.mem_union_left _ h')
    have hqC : ¬ ‖q.2 - bs‖ ≤ ηs := fun h' => hqL' (Finset.mem_union_right _ ((hmemC q).2 ⟨hq, hqL, h'⟩))
    push Not at hqC
    by_contra hle
    push Not at hle
    exact hlempty q hq hqL ⟨hqC, hle⟩
  -- distances to `b*`
  have hLbs : ∀ q ∈ L, ‖q.2 - bs‖ ≤ 2 - lam / 8 := by
    intro q hq
    have e1 : ‖q.2 - bs‖ ^ 2 = ‖q.2 - z‖ ^ 2 - 2 * ⟪q.2 - z, h⟫ + ‖h‖ ^ 2 := by
      rw [← norm_sub_sq_real]; congr 1; rw [hh, sub_sub_sub_cancel_right]
    have e2 := hh3 q hq
    rw [real_inner_comm] at e2
    have e3 := abs_le.1 e2
    have : ‖q.2 - bs‖ ^ 2 ≤ (2 - lam / 8) ^ 2 := by
      rw [e1]; exact algLbs hlam0 hβlam hσβ (hL2 q hq) e3.1 hh2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 this
  have hCbs : ∀ q ∈ C, ‖q.2 - bs‖ ≤ ηs := fun q hq => ((hmemC q).1 hq).2.2
  have hL'pair : ∀ p ∈ L', ∀ q ∈ L', ‖p.2 - q.2‖ < 2 := by
    intro p hp q hq
    have htri : ‖p.2 - q.2‖ ≤ ‖p.2 - bs‖ + ‖q.2 - bs‖ := by
      have := norm_sub_le (p.2 - bs) (q.2 - bs)
      rwa [sub_sub_sub_cancel_right] at this
    rcases Finset.mem_union.1 hp with hp | hp <;> rcases Finset.mem_union.1 hq with hq | hq
    · exact hL3 p hp q hq
    · linarith [hLbs p hp, hCbs q hq]
    · linarith [hCbs p hp, hLbs q hq]
    · linarith [hCbs p hp, hCbs q hq]
  -- Step 3: the move `y = z + t h`
  set y := z + t • h with hy
  have h11 : ∀ q ∈ C, ‖q.2 - y‖ ≤ ηs + (1 - t) * ‖h‖ := by
    intro q hq
    have : q.2 - y = (q.2 - bs) + (1 - t) • h := by
      rw [hy, hh, sub_smul, one_smul]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    linarith [hCbs q hq]
  have h12 : ∀ q ∈ L, ‖q.2 - y‖ ^ 2 ≤ 2 - lam + t ^ 2 * (2 + σ) + 2 * t * β := by
    intro q hq
    have : q.2 - y = (q.2 - z) - t • h := by rw [hy]; abel
    rw [this, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le]
    have e2 := hh3 q hq
    rw [real_inner_comm] at e2
    have e3 := abs_le.1 e2
    have e4 := hL2 q hq
    have : t ^ 2 * ‖h‖ ^ 2 ≤ t ^ 2 * (2 + σ) := by gcongr
    nlinarith
  set d₀ : ℝ := 2 * (1 - t) ^ 2 + t * ηp ^ 2 - θ - σ with hd₀
  set E' : Set (Y × H) := {q ∈ E | q ∉ L'} with hE'
  have h13 : ∀ q ∈ E', d₀ ≤ ‖q.2 - y‖ ^ 2 := by
    rintro q ⟨hq, hqL'⟩
    set g := q.2 - z with hg
    have hid : ‖q.2 - y‖ ^ 2 = (1 - t) * ‖g‖ ^ 2 + t * ‖g - h‖ ^ 2 - t * (1 - t) * ‖h‖ ^ 2 := by
      have : q.2 - y = g - t • h := by rw [hy, hg]; abel
      rw [this, norm_sub_smul_sq]
    have hgh : g - h = q.2 - bs := by rw [hg, hh]; abel
    have hqL : q ∉ L := fun h' => hqL' (Finset.mem_union_left _ h')
    have e1 : 2 - θ ≤ ‖g‖ ^ 2 := hL4 q hq hqL
    have e2 : ηp ^ 2 ≤ ‖g - h‖ ^ 2 := by
      rw [hgh]; exact pow_le_pow_left₀ hηp0.le (h10 q hq hqL').le 2
    rw [hid, hd₀]
    exact alg13 ht0 ht1 hθ.le (by positivity) e1 e2 hh2
  -- Step 4: climbing
  have hE'D : E' ⊆ D := fun q hq => hq.1.1
  have hE'r : ∀ q ∈ E', ‖q.1‖ ≤ ρ + R₀ := fun q hq => hq.1.2
  obtain ⟨z', hz'V, hz'E, hz'y⟩ := lemma5 hH hD hE'D hE'r y
    (Submodule.span ℝ ((L'.image fun q => q.2 - y : Finset H) : Set H)) hθ'0 hθ'1 d₀ h13
  have hX : 0 ≤ 2 - d₀ := by
    rw [hd₀]
    have : ηp ^ 2 ≤ 1 := by nlinarith
    nlinarith
  rw [max_eq_right hX] at hz'y
  have hpyth : ∀ q ∈ L', ‖q.2 - z'‖ ^ 2 = ‖q.2 - y‖ ^ 2 + ‖z' - y‖ ^ 2 := by
    intro q hq
    have hin : ⟪q.2 - y, z' - y⟫ = 0 := by
      rw [real_inner_comm]
      exact hz'V _ (Submodule.subset_span (by
        rw [Finset.coe_image]; exact Set.mem_image_of_mem _ (Finset.mem_coe.2 hq)))
    have : q.2 - z' = (q.2 - y) - (z' - y) := by abel
    rw [this, norm_sub_sq_real, hin]
    ring
  have hg1 : gfun M lam ≤ lam / 4 := min_le_left _ _
  have hg2 : gfun M lam ≤ t * η M ^ 2 / 4 := by
    have : gfun M lam ≤ lam / 8 * etaSeq lam M ^ 2 / 4 := min_le_right _ _
    rw [ht]; linarith
  refine ⟨z', L', ?_, ?_, fun q hq => ?_, hL'pair, fun q hq hqL' => hz'E q ⟨hq, hqL'⟩⟩
  · intro q hq
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hq) with hq | hq
    · exact hLE hq
    · exact ((hmemC q).1 hq).1
  · have hsub : insert ps L ⊆ L' := by
      intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact Finset.mem_union_right _ hpsC
      · exact Finset.mem_union_left _ hq
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hpsL] at this
    omega
  · rw [hpyth q hq]
    have hz'y' : ‖z' - y‖ ^ 2 ≤ 2 - d₀ := hz'y
    rw [hd₀] at hz'y'
    have hσ0 : 0 ≤ σ := by positivity
    have hθσ : θ ≤ σ := hθβ
    by_cases hqL : q ∈ L
    · have := algL ht hlam0 hlam1 hσ0 hσβ hβlam hθσ (h12 q hqL) hz'y'
      linarith
    · have hqC : q ∈ C := by
        rcases Finset.mem_union.1 hq with h' | h'
        · exact absurd h' hqL
        · exact h'
      have := algC ht0 ht1 hσ0 hθσ hηs0.le (by linarith) hηsp (norm_nonneg h) hhn
        hh2 (norm_nonneg _) (h11 q hqC) hz'y'
      have a1 : t * η M ^ 2 ≤ t * ηp ^ 2 := mul_le_mul_of_nonneg_left hηpM2 ht0.le
      have a2 : 0 ≤ t * ηp ^ 2 := by positivity
      have : 3 * σ ≤ t * ηp ^ 2 / 4 := by linarith
      linarith

end HilbertRenormingPackingConstant
