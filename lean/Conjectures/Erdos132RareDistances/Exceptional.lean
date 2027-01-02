import Conjectures.Erdos132RareDistances.LongEdges
import Conjectures.Erdos132RareDistances.ChainBound

/-!
# Exceptional points

A point is exceptional if two of its contacts are separated in the transverse direction by an amount
comparable with a forced distance.  A bound for chains with a common incident length shows that there
are few exceptional points.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-- Scalar product in the plane. -/
def dt (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

/-- Oriented area in the plane. -/
def wd (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

theorem norm_sq (u : ℂ) : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem dt_sq_add_wd_sq (u v : ℂ) : dt u v ^ 2 + wd u v ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
  rw [mul_pow, norm_sq, norm_sq]; unfold dt wd; ring

theorem abs_dt_le (u v : ℂ) : |dt u v| ≤ ‖u‖ * ‖v‖ :=
  abs_le_of_sq_le_sq (by nlinarith [dt_sq_add_wd_sq u v, sq_nonneg (wd u v)]) (by positivity)

theorem abs_wd_le (u v : ℂ) : |wd u v| ≤ ‖u‖ * ‖v‖ :=
  abs_le_of_sq_le_sq (by nlinarith [dt_sq_add_wd_sq u v, sq_nonneg (dt u v)]) (by positivity)

private theorem half_real {a b f g dE dz t : ℝ} (hE : 0 < dE) (hz : 0 < dz) (h1 : a ^ 2 + b ^ 2 = dE ^ 2)
    (h2 : |a| ≤ dE / 10 ^ 5) (h3 : |f| ≤ dz) (h4 : dz / 100 ≤ |g|) (h5 : -(dE * dz / 10 ^ 4) < t)
    (h6 : t = a * f + b * g) : 0 < b * g ∧ 99 / 100 * dE ≤ |b| := by
  have hb : 99 / 100 * dE ≤ |b| := by
    refine le_of_sq_le_sq ?_ (abs_nonneg b)
    have : a ^ 2 ≤ (dE / 10 ^ 5) ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs]; nlinarith [sq_nonneg dE]
  refine ⟨?_, hb⟩
  by_contra hn
  have e1 : |b| * |g| = -(b * g) := by rw [← abs_mul, abs_of_nonpos (not_lt.1 hn)]
  have e2 : (99 / 100 * dE) * (dz / 100) ≤ |b| * |g| := mul_le_mul hb h4 (by positivity) (abs_nonneg _)
  have e3 : a * f ≤ (dE / 10 ^ 5) * dz := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
  have e4 := mul_pos hE hz
  linarith

theorem half_plane {e W Z : ℂ} (he : e ≠ 0) (hW : W ≠ 0) (hZ : Z ≠ 0) (h2 : |dt W e| ≤ ‖W‖ * ‖e‖ / 10 ^ 5)
    (h4 : ‖W‖ * ‖Z‖ / 100 ≤ |wd W Z|) (h5 : -(‖e‖ * ‖Z‖ / 10 ^ 4) < dt e Z) :
    0 < wd W e * wd W Z ∧ 99 / 100 * (‖W‖ * ‖e‖) ≤ |wd W e| := by
  have hW := norm_pos_iff.2 hW; have he := norm_pos_iff.2 he; have hZ := norm_pos_iff.2 hZ
  refine half_real (t := ‖W‖ ^ 2 * dt e Z) (by positivity) (mul_pos hW hZ) (dt_sq_add_wd_sq W e) h2
    (abs_dt_le W Z) h4 ?_ ?_
  · have := mul_lt_mul_of_pos_left h5 (pow_pos hW 2)
    linarith
  · rw [norm_sq]; unfold dt wd; ring

/-- The separation of selected contacts. -/
theorem contact_sep {p p' q q' z z' : ℂ} {d s : ℝ} (hd : 0 < d) (hs : 0 < s) (hsd : s ≤ 2 * d) (hpp : p ≠ p')
    (hq : ‖q - p‖ = d) (hq' : ‖q' - p'‖ = d) (hdir : ‖(q' - p') - (q - p)‖ ≤ d / 10 ^ 5)
    (hz : s / 100 ≤ ‖z - q‖) (hz' : s / 100 ≤ ‖z' - q'‖)
    (ht : d * ‖z - q‖ / 100 ≤ |wd (q - p) (z - q)|) (ht' : d * ‖z' - q'‖ / 100 ≤ |wd (q' - p') (z' - q')|)
    (hsgn : 0 ≤ wd (q - p) (z - q) * wd (q' - p') (z' - q'))
    (h1 : ‖q - p'‖ < ‖q - p‖) (h2 : ‖z - p'‖ < ‖z - p‖) (h3 : ‖q' - p‖ < ‖q' - p'‖)
    (h4 : ‖z' - p‖ < ‖z' - p'‖) : s / 10 ^ 6 ≤ ‖q - q'‖ := by
  by_contra hlt
  push Not at hlt
  set e := p' - p with he
  have he0 : e ≠ 0 := sub_ne_zero.2 hpp.symm
  have hE := norm_pos_iff.2 he0
  have hW0 : q - p ≠ 0 := norm_pos_iff.1 (by rw [hq]; exact hd)
  have hW0' : q' - p' ≠ 0 := norm_pos_iff.1 (by rw [hq']; exact hd)
  have hZ0 : z - q ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hz)
  have hZ0' : z' - q' ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hz')
  have hEle : ‖e‖ ≤ 12 / 10 ^ 6 * d := by
    have e1 : e = -((q' - p') - (q - p)) - (q - q') := by rw [he]; ring
    have := norm_sub_le (-((q' - p') - (q - p))) (q - q')
    rw [← e1, norm_neg] at this
    linarith
  have sq1 := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
  have sq2 := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
  have sq3 := pow_lt_pow_left₀ h3 (norm_nonneg _) two_ne_zero
  have sq4 := pow_lt_pow_left₀ h4 (norm_nonneg _) two_ne_zero
  have c0 := abs_dt_le e (q - q')
  have hee := norm_sq e
  rw [norm_sq, norm_sq] at sq1 sq2 sq3 sq4
  simp only [Complex.sub_re, Complex.sub_im] at sq1 sq2 sq3 sq4
  have hQ : ‖e‖ * ‖q - q'‖ ≤ ‖e‖ * (s / 10 ^ 6) := mul_le_mul_of_nonneg_left hlt.le hE.le
  have c0 := abs_le.1 (c0.trans hQ)
  have hEs := mul_pos hE hs
  have a1 : 0 < dt (q - p) e - ‖e‖ ^ 2 / 2 := by
    rw [hee]; simp only [dt, he, Complex.sub_re, Complex.sub_im]; linarith
  have a2 : dt (q' - p') e + ‖e‖ ^ 2 / 2 < 0 := by
    rw [hee]; simp only [dt, he, Complex.sub_re, Complex.sub_im]; linarith
  have a3 : (dt (q - p) e - ‖e‖ ^ 2 / 2) - (dt (q' - p') e + ‖e‖ ^ 2 / 2) = dt e (q - q') := by
    rw [hee]; simp only [dt, he, Complex.sub_re, Complex.sub_im]; ring
  have a4 : 0 < (dt (q - p) e - ‖e‖ ^ 2 / 2) + dt e (z - q) := by
    rw [hee]; simp only [dt, he, Complex.sub_re, Complex.sub_im]; linarith
  have a5 : (dt (q' - p') e + ‖e‖ ^ 2 / 2) + dt e (z' - q') < 0 := by
    rw [hee]; simp only [dt, he, Complex.sub_re, Complex.sub_im]; linarith
  have hE2 : ‖e‖ ^ 2 ≤ ‖e‖ * (12 / 10 ^ 6 * d) := by rw [sq]; exact mul_le_mul_of_nonneg_left hEle hE.le
  have hsE : ‖e‖ * (s / 10 ^ 6) ≤ ‖e‖ * (2 * d / 10 ^ 6) := by gcongr
  have hEd := mul_pos hE hd
  have g1 : |dt (q - p) e| ≤ ‖q - p‖ * ‖e‖ / 10 ^ 5 := by
    rw [hq, abs_le]; constructor <;> linarith [sq_nonneg ‖e‖]
  have g2 : |dt (q' - p') e| ≤ ‖q' - p'‖ * ‖e‖ / 10 ^ 5 := by
    rw [hq', abs_le]; constructor <;> linarith [sq_nonneg ‖e‖]
  have z1 := mul_le_mul_of_nonneg_left hz hE.le
  have z2 := mul_le_mul_of_nonneg_left hz' hE.le
  have r1 := half_plane he0 hW0 hZ0 g1 (by rw [hq]; exact ht) (by linarith)
  have r2 := half_plane (e := -e) (neg_ne_zero.2 he0) hW0' hZ0'
    (by have : dt (q' - p') (-e) = - dt (q' - p') e := by simp [dt]; ring
        rw [this, abs_neg, norm_neg]; exact g2) (by rw [hq']; exact ht')
    (by have : dt (-e) (z' - q') = - dt e (z' - q') := by simp [dt]; ring
        rw [this, norm_neg]; linarith)
  have hwn : wd (q' - p') (-e) = - wd (q' - p') e := by simp [wd]; ring
  rw [hwn, abs_neg, norm_neg, hq'] at r2
  rw [hq] at r1
  have b1 := abs_wd_le ((q' - p') - (q - p)) e
  have b2 : wd ((q' - p') - (q - p)) e = wd (q' - p') e - wd (q - p) e := by
    simp only [wd, Complex.sub_re, Complex.sub_im]; ring
  have b3 := b1.trans (mul_le_mul_of_nonneg_right hdir hE.le)
  rw [b2] at b3
  have b3 := abs_le.1 b3
  have pr : wd (q - p) e * wd (q' - p') e ≤ 0 := by
    by_contra hn
    push Not at hn
    have h5 := mul_pos r1.1 r2.1
    have h6 := mul_nonneg hsgn hn.le
    linarith
  rcases le_or_gt 0 (wd (q - p) e) with h | h
  · have h' : wd (q' - p') e ≤ 0 := by
      by_contra h7
      have h8 : 0 < wd (q - p) e := lt_of_le_of_ne h fun h0 => by rw [← h0] at r1; simp at r1
      exact absurd pr (not_le.2 (mul_pos h8 (not_le.1 h7)))
    have r1 := r1.2; have r2 := r2.2
    rw [abs_of_nonneg h] at r1; rw [abs_of_nonpos h'] at r2
    linarith
  · have h' : 0 ≤ wd (q' - p') e := by
      by_contra h7
      exact absurd pr (not_le.2 (mul_pos_of_neg_of_neg h (not_le.1 h7)))
    have r1 := r1.2; have r2 := r2.2
    rw [abs_of_neg h] at r1; rw [abs_of_nonneg h'] at r2
    linarith

/-- Chains of separated points with a common incident length have at most `X` points. -/
def ChainBd (P : Finset ℂ) (X : ℕ) : Prop := ∀ Q ⊆ P, Chain Q → ∀ s : ℝ, 0 < s →
  (∀ x ∈ Q, ∀ z ∈ Q, x ≠ z → s / 10 ^ 6 ≤ dist x z) → (∀ x ∈ Q, ∃ y ∈ P, dist x y = s) → Q.card ≤ X

theorem ChainBd.exposed {P : Finset ℂ} {X : ℕ} (h : ChainBd P X) {Q : Finset ℂ} (hQP : Q ⊆ P) (hQ : Exposed Q)
    {s : ℝ} (hs : 0 < s) (hsep : ∀ x ∈ Q, ∀ z ∈ Q, x ≠ z → s / 10 ^ 6 ≤ dist x z)
    (hy : ∀ x ∈ Q, ∃ y ∈ P, dist x y = s) : Q.card ≤ 6 * X := by
  obtain ⟨T, hT, hch, hc⟩ := hQ.exists_chain
  exact hc.trans (Nat.mul_le_mul_left _ (h T (hT.trans hQP) hch s hs (fun x hx z hz => hsep x (hT hx) z (hT hz))
    fun x hx => hy x (hT hx)))

/-- Two contacts of `p` are separated transversally by a multiple of a distance in `𝓛`. -/
def Exceptional (P : Finset ℂ) (Λ 𝓛 : Finset ℝ) (C : ℝ → Finset ℂ) (p : ℂ) : Prop :=
  ∃ q ∈ P, ∃ z ∈ P, ∃ y ∈ P, CoreAdj Λ C p q ∧ CoreAdj Λ C p z ∧ q ≠ y ∧ dist q y ∈ 𝓛 ∧
    dist q y / 100 ≤ ‖z - q‖ ∧ ‖q - p‖ * ‖z - q‖ / 100 ≤ |wd (q - p) (z - q)|

section
variable {P : Finset ℂ} {Λ : Finset ℝ} {r D : ℝ} {M : ℕ} {C : ℝ → Finset ℂ}

/-- The number of ordered long pairs. -/
theorem Long.sum_long (hL : Long P Λ r D M) (hC : Cores P C)
    (hE : ∀ d ∈ Λ, (opairs P d).card ≤ (opairs (C d) d).card + 2 * P.card) :
    ∑ x ∈ P, (P.filter fun y => r ≤ dist y x).card ≤ 10 * Λ.card ^ 2 * P.card := by
  have h1 : ∀ x ∈ P, (P.filter fun y => r ≤ dist y x).card ≤ ∑ d ∈ Λ, (nbr P d x).card := by
    intro x hx
    refine (card_le_card fun y hy => ?_).trans card_biUnion_le
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    rw [dist_comm] at h2
    exact mem_biUnion.2 ⟨_, hL.mem x hx y h1 h2, mem_filter.2 ⟨h1, rfl⟩⟩
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  have h2 : ∀ d ∈ Λ, ∑ x ∈ P, (nbr P d x).card ≤ (8 * Λ.card + 2) * P.card := by
    intro d hd
    rw [← card_opairs]
    refine (hE d hd).trans ?_
    have : (opairs (C d) d).card ≤ P.card * (8 * Λ.card) := by
      rw [card_opairs]
      refine (sum_le_sum fun v _ => hL.card_core hC hd v).trans ?_
      rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_le_card (hC.sub d))
    linarith
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, smul_eq_mul]
  rcases Nat.eq_zero_or_pos Λ.card with h0 | h0
  · rw [h0]; simp
  · have : Λ.card ≤ Λ.card ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right P.card this]

private theorem class_bound (hL : Long P Λ r D M) (hC : Cores P C) (hJ : 1 ≤ Λ.card)
    (hE : ∀ d ∈ Λ, (opairs P d).card ≤ (opairs (C d) d).card + 2 * P.card) {X T N : ℕ} (hX : ChainBd P X)
    (hT : 7692 * X * Λ.card ^ 4 * P.card ≤ T ^ 2) {cell : ℂ → Fin N}
    (hcell : ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → cell u = cell v → dist u v < 1 / 10 ^ 5) {A : Finset ℂ} {q z y : ℂ → ℂ}
    (hAP : ∀ p ∈ A, p ∈ P) (hq : ∀ p ∈ A, q p ∈ P) (hz : ∀ p ∈ A, z p ∈ P) (hy : ∀ p ∈ A, y p ∈ P)
    (h1 : ∀ p ∈ A, CoreAdj Λ C p (q p)) (h2 : ∀ p ∈ A, CoreAdj Λ C p (z p)) (h3 : ∀ p ∈ A, q p ≠ y p)
    (h5 : ∀ p ∈ A, dist (q p) (y p) / 100 ≤ ‖z p - q p‖)
    (h6 : ∀ p ∈ A, ‖q p - p‖ * ‖z p - q p‖ / 100 ≤ |wd (q p - p) (z p - q p)|)
    {s d : ℝ} {σ : Bool} {κ : Fin N} (hk : ∀ p ∈ A, dist (q p) (y p) = s ∧ dist p (q p) = d ∧
        decide (0 ≤ wd (q p - p) (z p - q p)) = σ ∧ cell (dir p (q p)) = κ) : A.card ≤ T := by
  have hdeg : ∀ f : ℂ → ℂ, (∀ p ∈ A, f p ∈ P) → (∀ p ∈ A, CoreAdj Λ C p (f p)) →
      ∑ x ∈ A, (P.filter fun y => r ≤ dist y (f x)).card ≤ 80 * Λ.card ^ 4 * P.card := by
    intro f hf hfc
    rw [← sum_fiberwise_of_maps_to (t := P) (g := f) fun p hp => hf p (hp)]
    have : ∀ e ∈ P, ∑ x ∈ A.filter (fun x => f x = e), (P.filter fun y => r ≤ dist y (f x)).card
        ≤ 8 * Λ.card ^ 2 * (P.filter fun y => r ≤ dist y e).card := by
      intro e _
      rw [sum_congr rfl (g := fun _ => (P.filter fun y => r ≤ dist y e).card)
        (fun x hx => by rw [(mem_filter.1 hx).2]), sum_const, smul_eq_mul]
      refine Nat.mul_le_mul_right _ ((card_le_card fun x hx => ?_).trans (hL.card_coreAdj hC e))
      obtain ⟨hx, hxe⟩ := mem_filter.1 hx
      have := (hfc x hx).symm
      rw [hxe] at this
      exact mem_filter.2 ⟨hAP x hx, this⟩
    refine (sum_le_sum this).trans ?_
    rw [← mul_sum]
    calc _ ≤ 8 * Λ.card ^ 2 * (10 * Λ.card ^ 2 * P.card) := Nat.mul_le_mul_left _ (hL.sum_long hC hE)
      _ = _ := by ring
  obtain ⟨I, hI, hind, hc⟩ := exists_indep_of_edges A (fun x u => r ≤ dist u (q x) ∨ r ≤ dist u (z x))
    (160 * Λ.card ^ 4 * P.card) (by
      have h7 := Nat.add_le_add (hdeg q hq h1) (hdeg z hz h2)
      rw [← sum_add_distrib] at h7
      refine (sum_le_sum fun x hx => ?_).trans (h7.trans (by linarith))
      refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
      simp only [mem_union, mem_filter] at hu ⊢
      exact hu.2.2.imp (fun h => ⟨hAP u hu.1, h⟩) fun h => ⟨hAP u hu.1, h⟩)
  have hqr : ∀ p ∈ I, r ≤ dist p (q p) := fun p hp => (hL.le _ (h1 p ((hI hp))).1).1
  have hzr : ∀ p ∈ I, r ≤ dist p (z p) := fun p hp => (hL.le _ (h2 p ((hI hp))).1).1
  have far : ∀ p ∈ I, ∀ p' ∈ I, p ≠ p' → dist p' (q p) < dist p (q p) ∧ dist p' (z p) < dist p (z p) := by
    intro p hp p' hp' hne
    have := hind p hp p' hp' hne
    push Not at this
    exact ⟨this.1.trans_le (hqr p hp), this.2.trans_le (hzr p hp)⟩
  have hIc : I.card ≤ 6 * X := by
    have inj : Set.InjOn q (I : Set ℂ) := by
      intro p hp p' hp' hpp
      by_contra hne
      have := (far p hp p' hp' hne).1
      have h' := (far p' hp' p hp (Ne.symm hne)).1
      rw [hpp] at this; exact lt_asymm this h'
    rw [← card_image_of_injOn inj]
    rcases I.eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
    · rw [h0]; simp
    have hs : 0 < s := by
      rw [← (hk p₀ (hI hp₀)).1]; exact dist_pos.2 (h3 p₀ (hI hp₀))
    have hd : d ∈ Λ := by rw [← (hk p₀ (hI hp₀)).2.1]; exact (h1 p₀ (hI hp₀)).1
    have hdr := (hL.le d hd).1
    have hd0 := hL.pos.trans_le hdr
    have hsd : s ≤ 2 * d := by
      have h8 := hI hp₀
      rw [← (hk p₀ (hI hp₀)).1]
      rcases le_or_gt r (dist (q p₀) (y p₀)) with h | h
      · have := (hL.le _ (hL.mem _ (hq p₀ h8) _ (hy p₀ h8) h)).2
        linarith [hL.half]
      · linarith
    refine hX.exposed ?_ ?_ hs ?_ ?_
    · intro v hv
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hv; exact hq p ((hI hp))
    · intro v hv
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
      refine ⟨q p - p, fun v' hv' hne => ?_⟩
      obtain ⟨p', hp', rfl⟩ := mem_image.1 hv'
      have hpp : p' ≠ p := fun h => hne (by rw [h])
      have h8 := (far p' hp' p hp hpp).1
      have h9 : dist p (q p') < dist p (q p) := by
        rw [(hk p (hI hp)).2.1, ← (hk p' (hI hp')).2.1]; exact h8
      rw [dist_lt_iff] at h9
      simp only [Complex.sub_re, Complex.sub_im]
      nlinarith [sq_nonneg ((q p').re - (q p).re), sq_nonneg ((q p').im - (q p).im)]
    · intro v hv v' hv' hne
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
      obtain ⟨p', hp', rfl⟩ := mem_image.1 hv'
      have hpp : p ≠ p' := fun h => hne (by rw [h])
      obtain ⟨k1, k2, k3, k4⟩ := hk p (hI hp)
      obtain ⟨k1', k2', k3', k4'⟩ := hk p' (hI hp')
      have f1 := far p hp p' hp' hpp
      have f2 := far p' hp' p hp hpp.symm
      have hpq : p ≠ q p := dist_pos.1 (by rw [k2]; exact hd0)
      have hpq' : p' ≠ q p' := dist_pos.1 (by rw [k2']; exact hd0)
      have g5 := h5 p ((hI hp)); have g6 := h6 p ((hI hp))
      have g5' := h5 p' ((hI hp')); have g6' := h6 p' ((hI hp'))
      rw [k1] at g5; rw [k1'] at g5'
      have n1 : ‖q p - p‖ = d := by rw [← dist_eq_norm, dist_comm]; exact k2
      have n2 : ‖q p' - p'‖ = d := by rw [← dist_eq_norm, dist_comm]; exact k2'
      rw [n1] at g6; rw [n2] at g6'
      have nd : ∀ a b : ℂ, ‖a - b‖ = dist b a := fun a b => by rw [dist_comm, dist_eq_norm]
      rw [dist_eq_norm]
      refine contact_sep hd0 hs hsd hpp n1 n2 ?_ g5 g5' g6 g6' ?_ (by rw [nd, nd]; exact f1.1)
        (by rw [nd, nd]; exact f1.2) (by rw [nd, nd]; exact f2.1) (by rw [nd, nd]; exact f2.2)
      · have u1 := norm_eq_one_of_sq (dir_sq hpq); have u2 := norm_eq_one_of_sq (dir_sq hpq')
        have := hcell _ _ u2.le u1.le (k4'.trans k4.symm)
        have e1 : (q p' - p') - (q p - p) = (d : ℂ) * (dir p' (q p') - dir p (q p)) := by
          have a1 := dir_re hpq; have a2 := dir_im hpq; have a3 := dir_re hpq'; have a4 := dir_im hpq'
          rw [k2] at a1 a2; rw [k2'] at a3 a4
          apply Complex.ext
          · simp; linarith
          · simp; linarith
        rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd0.le, ← dist_eq_norm]
        calc d * dist (dir p' (q p')) (dir p (q p)) ≤ d * (1 / 10 ^ 5) := mul_le_mul_of_nonneg_left this.le hd0.le
          _ = _ := by ring
      · have := decide_eq_decide.1 (k3.trans k3'.symm)
        by_cases h0 : 0 ≤ wd (q p - p) (z p - q p)
        · exact mul_nonneg h0 (this.1 h0)
        · exact (mul_pos_of_neg_of_neg (not_le.1 h0) (not_le.1 fun h => h0 (this.2 h))).le
    · intro v hv
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
      exact ⟨y p, hy p ((hI hp)), (hk p (hI hp)).1⟩
  have hA1 : A.card ≤ Λ.card ^ 4 * P.card :=
    (card_le_card fun p hp => hAP p hp).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have : A.card ^ 2 ≤ T ^ 2 := by
    refine hc.trans ((Nat.mul_le_mul hIc (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hA1) _)).trans (le_trans (le_of_eq ?_) hT))
    ring
  exact (Nat.pow_le_pow_iff_left two_ne_zero).1 this

/-- There are few exceptional points. -/
theorem exists_exceptional_bound : ∃ c : ℕ, ∀ (P : Finset ℂ) (Λ 𝓛 : Finset ℝ) (r D : ℝ) (M X T : ℕ)
    (C : ℝ → Finset ℂ), Long P Λ r D M → Cores P C → 1 ≤ Λ.card →
    (∀ d ∈ Λ, (opairs P d).card ≤ (opairs (C d) d).card + 2 * P.card) → ChainBd P X →
    7692 * X * Λ.card ^ 4 * P.card ≤ T ^ 2 →
    (P.filter (Exceptional P Λ 𝓛 C)).card ≤ c * (𝓛.card * Λ.card) * T := by
  obtain ⟨N, cell, hcell⟩ := exists_cells (show (0 : ℝ) < 1 / 10 ^ 5 by norm_num)
  refine ⟨2 * N, fun P Λ 𝓛 r D M X T C hL hC hJ hE hX hT => ?_⟩
  set S := P.filter (Exceptional P Λ 𝓛 C) with hS
  have hw : ∀ p ∈ S, Exceptional P Λ 𝓛 C p := fun p hp => (mem_filter.1 hp).2
  unfold Exceptional at hw
  choose! q hq z hz y hy h1 h2 h3 h4 h5 h6 using hw
  let key : ℂ → ℝ × ℝ × Bool × Fin N := fun p =>
    (dist (q p) (y p), dist p (q p), decide (0 ≤ wd (q p - p) (z p - q p)), cell (dir p (q p)))
  have hmap : ∀ p ∈ S, key p ∈ 𝓛 ×ˢ Λ ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset (Fin N)) := fun p hp => by
    simp only [key, mem_product, mem_univ, and_true]; exact ⟨h4 p hp, (h1 p hp).1⟩
  have hfib : ∀ k ∈ 𝓛 ×ˢ Λ ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset (Fin N)), (S.filter fun p => key p = k).card ≤ T := by
    rintro ⟨s, d, σ, κ⟩ _
    set A := S.filter fun p => key p = (s, d, σ, κ) with hA
    have hAS : ∀ p ∈ A, p ∈ S := fun p hp => (mem_filter.1 hp).1
    have hAP : ∀ p ∈ A, p ∈ P := fun p hp => (mem_filter.1 (hAS p hp)).1
    have hk : ∀ p ∈ A, dist (q p) (y p) = s ∧ dist p (q p) = d ∧
        decide (0 ≤ wd (q p - p) (z p - q p)) = σ ∧ cell (dir p (q p)) = κ := by
      intro p hp; have := (mem_filter.1 hp).2; simpa only [key, Prod.mk.injEq] using this
    exact class_bound hL hC hJ hE hX hT hcell hAP (fun p hp => hq p (hAS p hp)) (fun p hp => hz p (hAS p hp))
      (fun p hp => hy p (hAS p hp)) (fun p hp => h1 p (hAS p hp)) (fun p hp => h2 p (hAS p hp))
      (fun p hp => h3 p (hAS p hp)) (fun p hp => h5 p (hAS p hp)) (fun p hp => h6 p (hAS p hp)) hk
  have := card_le_mul_card_image_of_maps_to hmap T hfib
  refine this.trans (le_of_eq ?_)
  rw [card_product, card_product, card_product, card_univ, card_univ, Fintype.card_bool, Fintype.card_fin]; ring

end

end

end Erdos132RareDistances
