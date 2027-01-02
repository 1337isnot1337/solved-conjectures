import Conjectures.Erdos132RareDistances.Exceptional

/-!
# Contacts of a regular point

Collinear long neighbourhoods, radial contacts, and the absence of forced distances among the
remaining contacts of a regular point which is not exceptional.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

theorem wd_large {u v : ℂ} (h : |dt u v| ≤ ‖u‖ * ‖v‖ / 10) : 99 / 100 * (‖u‖ * ‖v‖) ≤ |wd u v| := by
  refine le_of_sq_le_sq ?_ (abs_nonneg _)
  have h1 := dt_sq_add_wd_sq u v
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h2 ⊢
  nlinarith [sq_nonneg (‖u‖ * ‖v‖)]

theorem dt_chord {p x y : ℂ} (h : dist p x = dist p y) : dt (x - p) (y - x) = -(‖y - x‖ ^ 2 / 2) := by
  rw [dist_eq_iff] at h
  rw [norm_sq]; simp only [dt, Complex.sub_re, Complex.sub_im]; linarith

theorem sub_eq_dir {p x : ℂ} (h : p ≠ x) : x - p = (dist p x : ℂ) * dir p x := by
  have h1 := dir_re h; have h2 := dir_im h
  apply Complex.ext
  · simp; linarith
  · simp; linarith

theorem norm_sub_rev' (p x : ℂ) : ‖x - p‖ = dist p x := by rw [dist_comm, dist_eq_norm]

/-- The whole long neighbourhood of `p` lies on a line. -/
def Collin (P : Finset ℂ) (r : ℝ) (p : ℂ) : Prop :=
  ∃ u v : ℂ, u ≠ v ∧ ∀ w ∈ P, r ≤ dist p w → cr u v w = 0

/-- A noncollinear neighbourhood escapes every line through `p`. -/
theorem exists_proj {P : Finset ℂ} {r : ℝ} {q : ℂ} (h : ¬ Collin P r q) (p e : ℂ) (he : e ≠ 0) :
    ∃ w ∈ P, r ≤ dist q w ∧ e.re * (w.re - p.re) + e.im * (w.im - p.im) ≠ 0 := by
  by_contra hc
  push Not at hc
  refine h ⟨p, p + ⟨-e.im, e.re⟩, fun h0 => he ?_, fun w hw hr => ?_⟩
  · have := left_eq_add.1 h0
    have h1 := congrArg Complex.re this; have h2 := congrArg Complex.im this
    simp at h1 h2; exact Complex.ext h2 h1
  · have := hc w hw hr
    unfold cr; simp; linarith

/-- A noncollinear neighbourhood contains two further points. -/
theorem exists_two_more {P : Finset ℂ} {r : ℝ} {q : ℂ} (h : ¬ Collin P r q) (p : ℂ) :
    ∃ a ∈ P, ∃ b ∈ P, p ≠ a ∧ p ≠ b ∧ a ≠ b ∧ r ≤ dist q a ∧ r ≤ dist q b := by
  by_contra hc
  push Not at hc
  by_cases h1 : ∃ a ∈ P, p ≠ a ∧ r ≤ dist q a
  · obtain ⟨a, ha, hpa, hr⟩ := h1
    refine h ⟨p, a, hpa, fun w hw hrw => ?_⟩
    by_cases h2 : p = w
    · rw [← h2]; unfold cr; ring
    by_cases h3 : a = w
    · rw [← h3]; unfold cr; ring
    exact absurd hrw (not_le.2 (hc a ha w hw hpa h2 h3 hr))
  · push Not at h1
    refine h ⟨p, p + 1, by simp, fun w hw hrw => ?_⟩
    by_cases h2 : p = w
    · rw [← h2]; unfold cr; ring
    · exact absurd hrw (not_le.2 (h1 w hw h2))

section
variable {P : Finset ℂ} {Λ : Finset ℝ} {r D : ℝ} {M : ℕ} {C : ℝ → Finset ℂ}

theorem Regular.chord {p x y : ℂ} (hp : Regular P r p) (hr : 0 < r) (hx : x ∈ P) (hy : y ∈ P)
    (hpx : r ≤ dist p x) (h : dist p x = dist p y) : ‖y - x‖ ≤ dist p x / 100 := by
  have h1 := hp x hx y hy hpx (h ▸ hpx)
  have hx0 := hr.trans_le hpx
  have e : y - x = (dist p x : ℂ) * (dir p y - dir p x) := by
    have e1 := sub_eq_dir (dist_pos.1 hx0); have e2 := sub_eq_dir (dist_pos.1 (h ▸ hx0))
    rw [← h] at e2
    linear_combination e2 - e1
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le, ← dist_eq_norm, dist_comm (dir p y)]
  have := mul_le_mul_of_nonneg_left h1 hx0.le
  linarith

/-- Equal radii in a small angle give a transverse chord. -/
theorem Regular.chord_wd {p x y : ℂ} (hp : Regular P r p) (hr : 0 < r) (hx : x ∈ P) (hy : y ∈ P)
    (hpx : r ≤ dist p x) (h : dist p x = dist p y) :
    |dt (x - p) (y - x)| ≤ ‖x - p‖ * ‖y - x‖ / 200 := by
  have h1 := hp.chord hr hx hy hpx h
  rw [dt_chord h, abs_neg, abs_of_nonneg (by positivity), norm_sub_rev' p x]
  nlinarith [norm_nonneg (y - x)]

theorem Cores.second (hC : Cores P C) {p q : ℂ} (h : CoreAdj Λ C p q) :
    ∃ w ∈ P, w ≠ q ∧ dist p w = dist p q ∧ CoreAdj Λ C p w := by
  obtain ⟨w, hw, hwq⟩ := exists_mem_ne (Nat.lt_of_succ_le (hC.two _ p h.2.1)) q
  obtain ⟨h1, h2⟩ := mem_filter.1 hw
  exact ⟨w, hC.sub _ h1, hwq, h2, by unfold CoreAdj; rw [h2]; exact ⟨h.1, h.2.1, h1⟩⟩

theorem scaled_wd {u v : ℂ} {k : ℝ} : |wd u ((k : ℂ) * v)| = |k| * |wd u v| := by
  rw [← abs_mul]; congr 1; simp [wd]; ring

theorem wd_of_dt_eq_zero {e f g : ℂ} (h : dt e g = 0) : ‖e‖ ^ 2 * dt f g = wd e f * wd e g := by
  rw [norm_sq]; unfold dt at h ⊢; unfold wd
  linear_combination (e.re * f.re + e.im * f.im) * h

/-- A collinear neighbourhood of a good point contains at most four core neighbours. -/
theorem Long.collin_card (hL : Long P Λ r D M) (hC : Cores P C) {p : ℂ} (hreg : Regular P r p)
    (hex : ¬ Exceptional P Λ (forced Λ) C p) (hnb : ∀ q ∈ P, CoreAdj Λ C p q → Regular P r q)
    (hcol : Collin P r p) : (P.filter (CoreAdj Λ C p)).card ≤ 4 := by
  by_contra hlt
  obtain ⟨S, hS, hS5⟩ := exists_subset_card_eq (show 5 ≤ _ from Nat.lt_of_not_le hlt)
  obtain ⟨u, v, huv, hl⟩ := hcol
  set e : ℂ := v - u with he
  have he0 : e ≠ 0 := sub_ne_zero.2 huv.symm
  have hen := norm_pos_iff.2 he0
  have hr := hL.pos
  have hlong : ∀ q, CoreAdj Λ C p q → r ≤ dist p q := fun q h => (hL.le _ h.1).1
  have hpar : ∀ q ∈ P, CoreAdj Λ C p q → ∃ k : ℝ, q = u + (k : ℂ) * e := by
    intro q hq h
    obtain ⟨k, h1, h2⟩ := exists_param huv (hl q hq (hlong q h))
    exact ⟨k, Complex.ext (by rw [he]; simp; linarith) (by rw [he]; simp; linarith)⟩
  choose! k hk using hpar
  have hSP : ∀ q ∈ S, q ∈ P ∧ CoreAdj Λ C p q := fun q hq => mem_filter.1 (hS hq)
  have hinj : Set.InjOn k (S : Set ℂ) := fun q hq q' hq' h => by
    rw [hk q (hSP q hq).1 (hSP q hq).2, hk q' (hSP q' hq').1 (hSP q' hq').2, h]
  obtain ⟨m, hmS, ⟨x, hx, y, hy, hxy, x1, y1⟩, x', hx', y', hy', hxy', x1', y1'⟩ := exists_middle S hS5 k hinj
  obtain ⟨hmP, hm⟩ := hSP m hmS
  have hdiff : ∀ q ∈ P, CoreAdj Λ C p q → q - m = ((k q - k m : ℝ) : ℂ) * e := by
    intro q hq h
    conv_lhs => rw [hk q hq h, hk m hmP hm]
    push_cast; ring
  have hmp : 0 < ‖m - p‖ := by rw [norm_sub_rev']; exact hr.trans_le (hlong m hm)
  -- the line is nearly perpendicular to the edge from `p` to `m`
  have perp : |dt (m - p) e| ≤ ‖m - p‖ * ‖e‖ / 200 := by
    obtain ⟨q, hq, hqm, hqd, hqa⟩ := hC.second hm
    have h1 := hreg.chord_wd hr hmP hq (hlong m hm) hqd.symm
    have hd := hdiff q hq hqa
    have hk0 : 0 < |k q - k m| := abs_pos.2 fun h0 => hqm (by rw [h0] at hd; simpa [sub_eq_zero] using hd)
    have e1 : dt (m - p) (((k q - k m : ℝ) : ℂ) * e) = (k q - k m) * dt (m - p) e := by simp [dt]; ring
    rw [hd, e1, abs_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    refine le_of_mul_le_mul_left ?_ hk0
    linarith
  have wde := wd_large (perp.trans (by linarith [mul_pos hmp hen]))
  -- a second neighbour of `m`
  obtain ⟨w, hwP, hwp, hwd, hwa⟩ := hC.second hm.symm
  have hmreg := hnb m hmP hm
  have hmr : r ≤ dist m p := by rw [dist_comm]; exact hlong m hm
  have hpP : p ∈ P := hC.sub _ hm.2.1
  have proj : e.re * (w.re - p.re) + e.im * (w.im - p.im) ≠ 0 := by
    intro h0
    have h0 : dt e (w - p) = 0 := by simpa [dt] using h0
    have h1 := hmreg.chord_wd hr hpP hwP hmr hwd.symm
    have h2 := wd_of_dt_eq_zero (f := p - m) h0
    have h3 : |wd e (w - p)| = ‖e‖ * ‖w - p‖ := by
      have := dt_sq_add_wd_sq e (w - p)
      rw [h0] at this
      refine (sq_eq_sq₀ (abs_nonneg _) (by positivity)).1 ?_
      rw [sq_abs]; linarith
    have h4 : |wd e (p - m)| = |wd (m - p) e| := by
      congr 1; simp [wd]; ring
    have h5 := congrArg abs h2
    rw [abs_mul, abs_mul, h3, h4, abs_of_nonneg (by positivity)] at h5
    have hwn : 0 < ‖w - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hwp)
    have h6 : ‖p - m‖ = ‖m - p‖ := norm_sub_rev _ _
    rw [h6] at h1
    have h7 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖e‖)
    have h8 := mul_le_mul_of_nonneg_right wde (mul_pos hen hwn).le
    have h9 : 0 < ‖e‖ ^ 2 * (‖m - p‖ * ‖w - p‖) := by positivity
    linarith
  -- two more contacts on a side where the distance to `w` increases
  have far : ∀ q ∈ S, 0 ≤ (k q - k m) * dt e (m - w) → dist q w ∈ Λ := by
    intro q hq h
    refine hL.mem q (hSP q hq).1 w hwP ((hL.le _ hwa.1).1.trans ((dist_le_iff _ _ _ _).2 ?_))
    have hd := hdiff q (hSP q hq).1 (hSP q hq).2
    have e1 : q.re = m.re + (k q - k m) * e.re := by
      have := congrArg Complex.re hd; simp at this; linarith
    have e2 : q.im = m.im + (k q - k m) * e.im := by
      have := congrArg Complex.im hd; simp at this; linarith
    rw [e1, e2]
    unfold dt at h
    simp only [Complex.sub_re, Complex.sub_im] at h
    nlinarith [sq_nonneg ((k q - k m) * e.re), sq_nonneg ((k q - k m) * e.im)]
  obtain ⟨y₁, hy₁, y₂, hy₂, hne, hm1, hm2, f1, f2⟩ : ∃ y₁ ∈ S, ∃ y₂ ∈ S, y₁ ≠ y₂ ∧ m ≠ y₁ ∧ m ≠ y₂ ∧
      dist y₁ w ∈ Λ ∧ dist y₂ w ∈ Λ := by
    rcases le_total 0 (dt e (m - w)) with h | h
    · exact ⟨x', hx', y', hy', hxy', by rintro rfl; exact lt_irrefl _ x1', by rintro rfl; exact lt_irrefl _ y1',
        far _ hx' (mul_nonneg (sub_nonneg.2 x1'.le) h), far _ hy' (mul_nonneg (sub_nonneg.2 y1'.le) h)⟩
    · exact ⟨x, hx, y, hy, hxy, by rintro rfl; exact lt_irrefl _ x1, by rintro rfl; exact lt_irrefl _ y1,
        far _ hx (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 x1.le) h),
        far _ hy (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 y1.le) h)⟩
  have d1 := hdiff y₁ (hSP _ hy₁).1 (hSP _ hy₁).2
  have d2 := hdiff y₂ (hSP _ hy₂).1 (hSP _ hy₂).2
  have labp : ∀ q ∈ S, dist q p ∈ Λ := fun q hq => by rw [dist_comm]; exact (hSP q hq).2.1
  have col : cr m y₁ y₂ = 0 := by
    have a1 := congrArg Complex.re d1; have a2 := congrArg Complex.im d1
    have a3 := congrArg Complex.re d2; have a4 := congrArg Complex.im d2
    simp at a1 a2 a3 a4
    unfold cr; rw [a1, a2, a3, a4]; ring
  have pr : (y₁.re - m.re) * (w.re - p.re) + (y₁.im - m.im) * (w.im - p.im) ≠ 0 := by
    have a1 := congrArg Complex.re d1; have a2 := congrArg Complex.im d1
    simp at a1 a2
    have : (y₁.re - m.re) * (w.re - p.re) + (y₁.im - m.im) * (w.im - p.im)
        = (k y₁ - k m) * (e.re * (w.re - p.re) + e.im * (w.im - p.im)) := by rw [a1, a2]; ring
    rw [this]
    refine mul_ne_zero (fun h => hm1 ?_) proj
    rw [h] at d1; simp at d1; exact (sub_eq_zero.1 d1).symm
  have hf := forced_line hm1 hm2 hne col pr (labp m hmS) hwa.1 (labp _ hy₁) f1 (labp _ hy₂) f2
  refine hex ⟨m, hmP, y₁, (hSP _ hy₁).1, y₁, (hSP _ hy₁).1, hm, (hSP _ hy₁).2, hm1, hf, ?_, ?_⟩
  · rw [norm_sub_rev']; linarith [dist_nonneg (x := m) (y := y₁)]
  · rw [d1, scaled_wd, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_left wde (abs_nonneg (k y₁ - k m))
    have h0 : 0 ≤ |k y₁ - k m| * (‖m - p‖ * ‖e‖) := by positivity
    linarith

/-- A contact of `p` which is regular and has a noncollinear long neighbourhood. -/
def Good (P : Finset ℂ) (Λ : Finset ℝ) (r : ℝ) (C : ℝ → Finset ℂ) (p q : ℂ) : Prop :=
  CoreAdj Λ C p q ∧ Regular P r q ∧ ¬ Collin P r q

/-- The contact `q` of `p` moves away from `q₀` mostly in the radial direction. -/
def Radial (D : ℝ) (p q₀ q : ℂ) : Prop :=
  2 * D * dist (dir p q) (dir p q₀) ≤ dist p q - dist p q₀

theorem Long.mem_of_adj (hC : Cores P C) {p q : ℂ} (h : CoreAdj Λ C p q) : p ∈ P ∧ q ∈ P :=
  ⟨hC.sub _ h.2.1, hC.sub _ h.2.2⟩

/-- Radial contacts are at least as far as `q₀` from every long neighbour of `q₀`. -/
theorem Long.radial_far (hL : Long P Λ r D M) (hC : Cores P C) {p q₀ q w : ℂ} (h0 : CoreAdj Λ C p q₀)
    (hreg : Regular P r q₀) (hq : CoreAdj Λ C p q) (hrad : Radial D p q₀ q) (hw : w ∈ P)
    (hr : r ≤ dist q₀ w) : dist q₀ w ≤ dist q w := by
  have hr0 := hL.pos
  have hpP := (Long.mem_of_adj hC h0).1
  have l0 := hL.le _ h0.1; have l1 := hL.le _ hq.1
  have ne0 : p ≠ q₀ := dist_pos.1 (hr0.trans_le l0.1)
  have ne1 : p ≠ q := dist_pos.1 (hr0.trans_le l1.1)
  have ne2 : q₀ ≠ w := dist_pos.1 (hr0.trans_le hr)
  have ang := hreg w hw p hpP hr (by rw [dist_comm]; exact l0.1)
  have sw : dir q₀ p = -dir p q₀ := by
    apply Complex.ext <;> simp only [dir, Complex.neg_re, Complex.neg_im, dist_comm q₀ p] <;> ring
  rw [sw] at ang
  set g := dir q₀ w with hg
  set u₀ := dir p q₀ with hu₀
  set u := dir p q with hu
  have gn : ‖g‖ = 1 := norm_eq_one_of_sq (dir_sq ne2)
  have un : u₀.re ^ 2 + u₀.im ^ 2 = 1 := dir_sq ne0
  have gs : g.re ^ 2 + g.im ^ 2 = 1 := dir_sq ne2
  have c1 : 99 / 100 ≤ -dt g u₀ := by
    have := pow_le_pow_left₀ dist_nonneg ang 2
    rw [dist_sq] at this
    simp only [Complex.neg_re, Complex.neg_im] at this
    unfold dt; nlinarith
  have c2 := (abs_le.1 (abs_dt_le g (u - u₀))).2
  rw [gn, one_mul, ← dist_eq_norm] at c2
  have c3 := (abs_le.1 (abs_dt_le g (q - w))).1
  rw [gn, one_mul, ← dist_eq_norm] at c3
  have e1 : q - w = -((dist q₀ w : ℂ) * g) + ((dist p q - dist p q₀ : ℝ) : ℂ) * u₀ + (dist p q : ℂ) * (u - u₀) := by
    have a1 := sub_eq_dir ne0; have a2 := sub_eq_dir ne1; have a3 := sub_eq_dir ne2
    push_cast
    linear_combination a2 - a1 - a3
  have e2 : dt g (q - w) = -(dist q₀ w) + (dist p q - dist p q₀) * dt g u₀ + dist p q * dt g (u - u₀) := by
    rw [e1]; simp only [dt]
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im]
    linear_combination (-(dist q₀ w)) * gs
  rw [e2] at c3
  unfold Radial at hrad
  have hδ := dist_nonneg (x := u) (y := u₀)
  have k0 : 0 ≤ dist p q - dist p q₀ :=
    le_trans (by have := hr0.trans_le (l0.1.trans l0.2); positivity) hrad
  have k1 := mul_le_mul_of_nonneg_left c1 k0
  have k2 : dist p q * dt g (u - u₀) ≤ D * dist u u₀ :=
    (mul_le_mul_of_nonneg_left c2 dist_nonneg).trans (mul_le_mul_of_nonneg_right l1.2 hδ)
  linarith

/-- Common neighbours of three pins with noncollinear neighbourhoods have forced distances. -/
theorem Long.forced_pins (hL : Long P Λ r D M) {p a b : ℂ} (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b)
    (hp : p ∈ P) (ha : a ∈ P) (hb : b ∈ P) (Q : Finset ℂ) (hQP : Q ⊆ P) (hQ : 29 ≤ Q.card)
    (h : ∀ q ∈ Q, r ≤ dist q p ∧ r ≤ dist q a ∧ r ≤ dist q b ∧ ¬ Collin P r q) :
    ∀ x ∈ Q, ∀ y ∈ Q, dist x y ∈ forced Λ := by
  refine forced_common hpa hpb hab Q hQ (fun q hq => ?_) fun q hq e he => ?_
  · obtain ⟨h1, h2, h3, -⟩ := h q hq
    exact ⟨hL.mem _ (hQP hq) _ hp h1, hL.mem _ (hQP hq) _ ha h2, hL.mem _ (hQP hq) _ hb h3⟩
  · obtain ⟨w, hw, hr, hpr⟩ := exists_proj (h q hq).2.2.2 p e he
    exact ⟨w, hpr, fun x hx hxw => hL.mem _ (hQP hx) _ hw (hr.trans hxw)⟩

/-- Among many radial contacts no two have equal radii. -/
theorem Long.radial_inj (hL : Long P Λ r D M) (hC : Cores P C) {p q₀ : ℂ} (hreg : Regular P r p)
    (hex : ¬ Exceptional P Λ (forced Λ) C p) (h0 : Good P Λ r C p q₀) (R : Finset ℂ) (hR : 29 ≤ R.card)
    (hRg : ∀ q ∈ R, Good P Λ r C p q ∧ Radial D p q₀ q) :
    ∀ q ∈ R, ∀ q' ∈ R, dist p q = dist p q' → q = q' := by
  intro q hq q' hq' hd
  by_contra hne
  have hpP := (Long.mem_of_adj hC h0.1).1
  obtain ⟨a, ha, b, hb, hpa, hpb, hab, hra, hrb⟩ := exists_two_more h0.2.2 p
  have hRP : R ⊆ P := fun x hx => (Long.mem_of_adj hC (hRg x hx).1.1).2
  have hf := hL.forced_pins hpa hpb hab hpP ha hb R hRP hR (fun x hx => by
    obtain ⟨⟨g1, g2, g3⟩, g4⟩ := hRg x hx
    exact ⟨by rw [dist_comm]; exact (hL.le _ g1.1).1, hra.trans (hL.radial_far hC h0.1 h0.2.1 g1 g4 ha hra),
      hrb.trans (hL.radial_far hC h0.1 h0.2.1 g1 g4 hb hrb), g3⟩) q hq q' hq'
  have hqr := (hL.le _ (hRg q hq).1.1.1).1
  have h1 := hreg.chord_wd hL.pos (hRP hq) (hRP hq') hqr hd
  have h2 := wd_large (h1.trans (by
    have : 0 ≤ ‖q - p‖ * ‖q' - q‖ := by positivity
    linarith))
  refine hex ⟨q, hRP hq, q', hRP hq', q', hRP hq', (hRg q hq).1.1, (hRg q' hq').1.1, hne, hf, ?_, ?_⟩
  · rw [norm_sub_rev']; linarith [dist_nonneg (x := q) (y := q')]
  · have : 0 ≤ ‖q - p‖ * ‖q' - q‖ := by positivity
    linarith

theorem polar_diff {p x y : ℂ} (hx : p ≠ x) (hy : p ≠ y) {D : ℝ} (hxD : dist p x ≤ D) :
    ‖y - x‖ ≤ |dist p y - dist p x| + D * dist (dir p x) (dir p y) := by
  have e : y - x = ((dist p y - dist p x : ℝ) : ℂ) * dir p y + (dist p x : ℂ) * (dir p y - dir p x) := by
    have a1 := sub_eq_dir hx; have a2 := sub_eq_dir hy
    push_cast; linear_combination a2 - a1
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_eq_one_of_sq (dir_sq hy), mul_one,
    Real.norm_eq_abs, Real.norm_of_nonneg dist_nonneg, ← dist_eq_norm, dist_comm (dir p y)]
  gcongr

theorem polar_wd {p x y : ℂ} (hx : p ≠ x) (hy : p ≠ y) :
    |wd (x - p) (y - x)| = dist p x * (dist p y * |wd (dir p x) (dir p y)|) := by
  have a1 := sub_eq_dir hx; have a2 := sub_eq_dir hy
  have : wd (x - p) (y - x) = dist p x * (dist p y * wd (dir p x) (dir p y)) := by
    have e : y - x = (y - p) - (x - p) := by ring
    rw [e, a1, a2]; simp [wd]; ring
  rw [this, abs_mul, abs_mul, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]

theorem wd_unit {u v : ℂ} (hu : u.re ^ 2 + u.im ^ 2 = 1) (hv : v.re ^ 2 + v.im ^ 2 = 1)
    (h : dist u v ≤ 1 / 100) : 99 / 100 * dist u v ≤ |wd u v| := by
  refine le_of_sq_le_sq ?_ (abs_nonneg _)
  have h1 := dt_sq_add_wd_sq u v
  rw [norm_eq_one_of_sq hu, norm_eq_one_of_sq hv] at h1
  have h2 : dt u v = 1 - dist u v ^ 2 / 2 := by rw [dist_sq]; unfold dt; linarith
  rw [h2] at h1
  have h3 := pow_le_pow_left₀ dist_nonneg h 2
  rw [sq_abs]
  nlinarith [sq_nonneg (dist u v), mul_le_mul_of_nonneg_left h3 (sq_nonneg (dist u v))]

/-- Contacts which share their radius with a nonradial one have no forced mutual distances. -/
theorem Long.no_forced (hL : Long P Λ r D M) (hC : Cores P C) {p q₀ : ℂ} (hreg : Regular P r p)
    (hex : ¬ Exceptional P Λ (forced Λ) C p) (h0 : CoreAdj Λ C p q₀) (Q : Finset ℂ)
    (hQ : ∀ q ∈ Q, CoreAdj Λ C p q ∧ dist p q₀ ≤ dist p q ∧ ∃ q' ∈ Q, dist p q' = dist p q ∧ ¬ Radial D p q₀ q') :
    ∀ q ∈ Q, ∀ y ∈ Q, q ≠ y → dist q y ∉ forced Λ := by
  intro q hq y hy hqy hf
  obtain ⟨q₁, hq₁, hmax⟩ := exists_max_image Q (fun q => dist (dir p q) (dir p q₀)) ⟨q, hq⟩
  set W := dist (dir p q₁) (dir p q₀) with hW
  have hD0 : 0 < D := hL.pos.trans_le ((hL.le _ h0.1).1.trans (hL.le _ h0.1).2)
  have hQP : ∀ x ∈ Q, x ∈ P := fun x hx => (Long.mem_of_adj hC (hQ x hx).1).2
  have hq0P := (Long.mem_of_adj hC h0).2
  have hrad : ∀ x ∈ Q, dist p x - dist p q₀ < 2 * D * W := by
    intro x hx
    obtain ⟨-, -, x', hx', hd, hn⟩ := hQ x hx
    rw [← hd]
    exact (not_le.1 hn).trans_le (mul_le_mul_of_nonneg_left (hmax x' hx') (by positivity))
  have hWpos : 0 < W := by
    have h1 := hrad q hq; have h2 := (hQ q hq).2.1
    have : 0 < 2 * D * W := by linarith
    exact pos_of_mul_pos_right this (by positivity)
  obtain ⟨z, hz, hzadj, hzlo, hzhi, hzq, hz2⟩ : ∃ z ∈ P, CoreAdj Λ C p z ∧ dist p q₀ ≤ dist p z ∧
      dist p z - dist p q₀ < 2 * D * W ∧ W / 2 ≤ dist (dir p q) (dir p z) ∧ dist (dir p q) (dir p z) ≤ 2 * W := by
    by_cases h : W / 2 ≤ dist (dir p q) (dir p q₀)
    · exact ⟨q₀, hq0P, h0, le_rfl, by rw [sub_self]; positivity, h, by linarith [hmax q hq]⟩
    · refine ⟨q₁, hQP _ hq₁, (hQ _ hq₁).1, (hQ _ hq₁).2.1, hrad _ hq₁, ?_, ?_⟩
      · have := dist_triangle_left (dir p q₁) (dir p q₀) (dir p q); push Not at h; linarith
      · have := dist_triangle_right (dir p q) (dir p q₁) (dir p q₀); have := hmax q hq; push Not at h; linarith
  have lo : ∀ x, CoreAdj Λ C p x → r ≤ dist p x := fun x h => (hL.le _ h.1).1
  have ne : ∀ x, CoreAdj Λ C p x → p ≠ x := fun x h => dist_pos.1 (hL.pos.trans_le (lo x h))
  have hqa := (hQ q hq).1
  have close : ∀ x, CoreAdj Λ C p x → dist p q₀ ≤ dist p x → dist p x - dist p q₀ < 2 * D * W →
      dist (dir p q) (dir p x) ≤ 2 * W → ‖x - q‖ ≤ 4 * D * W := by
    intro x hx h1 h2 h3
    have h4 := polar_diff (ne q hqa) (ne x hx) (hL.le _ hqa.1).2
    have h5 : |dist p x - dist p q| ≤ 2 * D * W := by
      rw [abs_le]; have := hrad q hq; have := (hQ q hq).2.1; constructor <;> linarith
    have := mul_le_mul_of_nonneg_left h3 hD0.le
    linarith
  have sb : dist q y ≤ 4 * D * W := by
    rw [← norm_sub_rev']
    refine close y (hQ y hy).1 (hQ y hy).2.1 (hrad y hy) ?_
    have := dist_triangle_right (dir p q) (dir p y) (dir p q₀)
    have := hmax q hq; have := hmax y hy; linarith
  have zb := close z hzadj hzlo hzhi hz2
  have wb := wd_unit (dir_sq (ne q hqa)) (dir_sq (ne z hzadj)) (hreg q (hQP q hq) z hz (lo q hqa) (lo z hzadj))
  have pw := polar_wd (ne q hqa) (ne z hzadj)
  have big : D * W / 5 ≤ dist p z * |wd (dir p q) (dir p z)| := by
    have h1 : D / 2 ≤ dist p z := by linarith [hL.half, lo z hzadj]
    have h2 : 99 / 200 * W ≤ |wd (dir p q) (dir p z)| := by linarith
    have := mul_le_mul h1 h2 (by positivity) dist_nonneg
    linarith [mul_pos hD0 hWpos]
  have qn := norm_sub_rev' p q
  have qpos : 0 < dist p q := hL.pos.trans_le (lo q hqa)
  have zlow : D * W / 5 ≤ ‖z - q‖ := by
    have h1 := abs_wd_le (q - p) (z - q)
    rw [pw, qn] at h1
    exact big.trans (le_of_mul_le_mul_left h1 qpos)
  have hDW := mul_pos hD0 hWpos
  refine hex ⟨q, hQP q hq, z, hz, y, hQP y hy, hqa, hzadj, hqy, hf, by linarith, ?_⟩
  rw [pw, qn]
  have : ‖z - q‖ / 100 ≤ dist p z * |wd (dir p q) (dir p z)| := by linarith
  have := mul_le_mul_of_nonneg_left this qpos.le
  linarith

end

end

end Erdos132RareDistances
