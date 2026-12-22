import Conjectures.BukhIndependentDistances.Pairing

/-!
# Bukh independent distances: averaging the two costs over scales and lattice points

End of Section 3 of `finite.md`: `E_{j,x} f ≤ ε + 2/J` and
`E_{j,x} g ≤ ε + √(2/m + ε) + 2/J`, for every individual frequency.
-/

namespace BukhIndependentDistances

open Complex Finset

variable {d : ℕ}

namespace Setup

variable (S : Setup d)

/-- Numerical hypotheses on the parameters of the construction. -/
structure Good (H a0 : ℝ) : Prop where
  nU_pos : 0 < S.nU
  m_pos : 0 < S.m
  N_pos : 0 < S.N
  L_pos : 1 ≤ S.L
  K_pos : 0 < S.K
  ε_nonneg : 0 ≤ S.ε
  ε_le : S.ε ≤ 1 / 2
  a0_pos : 0 < a0
  cancel : 1 / (S.nU : ℝ) + 1 / (2 * S.K) ≤ S.ε ^ 2
  hA : ∀ A ∈ S.famA, ∀ k l, |(A k l : ℝ)| ≤ H
  hBadj : ∀ B ∈ S.famB, ∀ k l, |(adjZ B k l : ℝ)| ≤ H
  hBent : ∀ B ∈ S.famB, ∀ k l, |(B k l : ℝ)| ≤ H
  hdet : ∀ B ∈ S.famB, B.det ≠ 0 ∧ B.det ∣ (S.L : ℤ)
  hsmall : 2 * Real.pi * (d * d * H * a0) ≤ S.ε
  hLa : d * H * S.K < S.L * a0
  hNbig : 2 * (d * H) * (S.L : ℝ) ^ S.J * (d * H * S.K) < S.N

lemma Au_mem_famA (u : Fin S.nU) : S.Au u ∈ S.famA := by
  unfold famA; rw [Finset.mem_union]; left; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma Au_sub_mem_famB (u u' : Fin S.nU) (h : u ≠ u') : S.Au u - S.Au u' ∈ S.famB := by
  unfold famB; rw [Finset.mem_union]; left
  rw [Finset.mem_image]
  exact ⟨(u, u'), by simp [h], rfl⟩

lemma Dl_sub_mem_famB (p p' q q' : Fin S.m) (hE : (hgt p p').natAbs ≠ (hgt q q').natAbs)
    (u u' : Fin S.nU) (h : u ≠ u') :
    S.Dl (hgt p p') (hgt q q') u - S.Dl (hgt p p') (hgt q q') u' ∈ S.famB := by
  unfold famB; rw [Finset.mem_union]; right
  rw [Finset.mem_image]
  exact ⟨(p, p', q, q', u, u'), by simp [hE, h], rfl⟩

lemma f_small {j : ℕ} {α : Fin d → ℝ} (hε : S.ε ≤ 1) (hs : Small S.ε S.L S.N j S.famA α)
    (y : Fin d → Fin S.N) : S.f j y α = 0 := by
  unfold f
  have hre : 0 ≤ (Pav S.L S.N j S.Au α y).re := by
    unfold Pav
    have h1 : (1 / (S.nU : ℂ)) = ((1 / (S.nU : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.re_ofReal_mul]
    refine mul_nonneg (by positivity) ?_
    rw [Complex.re_sum]
    refine Finset.sum_nonneg (fun u _ => ?_)
    have := hs (S.Au u) (S.Au_mem_famA u) y
    have h3 := Complex.abs_re_le_norm (e ((S.L : ℝ) ^ j * dotZ α ((S.Au u).mulVec (xv y))) - 1)
    rw [Complex.sub_re, Complex.one_re, abs_le] at h3
    linarith [h3.1]
  rw [max_eq_left (by linarith)]

lemma f_le_norm (j : ℕ) (y : Fin d → Fin S.N) (α : Fin d → ℝ) :
    S.f j y α ≤ ‖Pav S.L S.N j S.Au α y‖ := by
  unfold f
  refine max_le (norm_nonneg _) ?_
  have := Complex.abs_re_le_norm (Pav S.L S.N j S.Au α y)
  rw [abs_le] at this; linarith [this.1]

lemma f_le_one (hnU : 0 < S.nU) (j : ℕ) (y : Fin d → Fin S.N) (α : Fin d → ℝ) :
    S.f j y α ≤ 1 := (S.f_le_norm j y α).trans (norm_Pav_le_one _ _ _ hnU _ _ _)

/-- The number of collisions `|p - p'| = |q - q'|` is at most `2 m^3`. -/
lemma collision_count (m : ℕ) :
    ∑ p : Fin m, ∑ p' : Fin m, ∑ q : Fin m, ∑ q' : Fin m,
      (if (hgt p p').natAbs = (hgt q q').natAbs then (1 : ℝ) else 0) ≤ 2 * (m : ℝ) ^ 3 := by
  classical
  have hinner : ∀ p p' q : Fin m, ∑ q' : Fin m,
      (if (hgt p p').natAbs = (hgt q q').natAbs then (1 : ℝ) else 0) ≤ 2 := by
    intro p p' q
    rw [Finset.sum_boole]
    set n := hgt p p'
    have hsub : (Finset.univ.filter (fun q' : Fin m => n.natAbs = (hgt q q').natAbs)) ⊆
        (Finset.univ.filter (fun q' : Fin m => hgt q q' = n)) ∪
          (Finset.univ.filter (fun q' : Fin m => hgt q q' = -n)) := by
      intro q' hq'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hq' ⊢
      rcases Int.natAbs_eq_natAbs_iff.1 hq' with h | h
      · left; exact h.symm
      · right; rw [h]; ring
    have hone : ∀ t : ℤ, (Finset.univ.filter (fun q' : Fin m => hgt q q' = t)).card ≤ 1 := by
      intro t
      refine Finset.card_le_one.2 (fun a ha b hb => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      unfold hgt at ha hb
      apply Fin.ext; omega
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : ((Finset.univ.filter (fun q' : Fin m => n.natAbs = (hgt q q').natAbs)).card : ℝ)
        ≤ 2 := by
      have := this.trans (add_le_add (hone n) (hone (-n)))
      exact_mod_cast this
    exact h2
  calc ∑ p : Fin m, ∑ p' : Fin m, ∑ q : Fin m, ∑ q' : Fin m,
      (if (hgt p p').natAbs = (hgt q q').natAbs then (1 : ℝ) else 0)
      ≤ ∑ _p : Fin m, ∑ _p' : Fin m, ∑ _q : Fin m, (2 : ℝ) :=
        Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun p' _ =>
          Finset.sum_le_sum (fun q _ => hinner p p' q)))
    _ = 2 * (m : ℝ) ^ 3 := by simp; ring

lemma sum_Gf_le (hG : S.Good H a0) (j : ℕ) (β : Fin d → ℝ)
    (hnr : ¬ Resonant S.K S.L S.N j S.famB β) :
    ∑ y : Fin d → Fin S.N, S.Gf j y β ≤ (S.N : ℝ) ^ d * (2 / S.m + S.ε) := by
  have hmr : (0 : ℝ) < S.m := by exact_mod_cast hG.m_pos
  have hNd : (0 : ℝ) ≤ (S.N : ℝ) ^ d := by positivity
  unfold Gf
  rw [← Finset.mul_sum]
  have hswap : ∑ y : Fin d → Fin S.N, ∑ p : Fin S.m, ∑ p' : Fin S.m, ∑ q : Fin S.m,
      ∑ q' : Fin S.m, (if (hgt p p').natAbs = (hgt q q').natAbs then (1 : ℝ)
        else ‖Pav S.L S.N j (S.Dl (hgt p p') (hgt q q')) β y‖) =
      ∑ p : Fin S.m, ∑ p' : Fin S.m, ∑ q : Fin S.m, ∑ q' : Fin S.m, ∑ y : Fin d → Fin S.N,
        (if (hgt p p').natAbs = (hgt q q').natAbs then (1 : ℝ)
          else ‖Pav S.L S.N j (S.Dl (hgt p p') (hgt q q')) β y‖) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun p' _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.sum_comm]
  rw [hswap]
  have hterm : ∀ p p' q q' : Fin S.m, ∑ y : Fin d → Fin S.N,
      (if (hgt p p').natAbs = (hgt q q').natAbs then (1 : ℝ)
        else ‖Pav S.L S.N j (S.Dl (hgt p p') (hgt q q')) β y‖) ≤
      (S.N : ℝ) ^ d * (if (hgt p p').natAbs = (hgt q q').natAbs then (1 : ℝ) else 0) +
        (S.N : ℝ) ^ d * S.ε := by
    intro p p' q q'
    by_cases hE : (hgt p p').natAbs = (hgt q q').natAbs
    · simp only [hE, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
      have : 0 ≤ (S.N : ℝ) ^ d * S.ε := mul_nonneg hNd hG.ε_nonneg
      linarith
    · simp only [hE, ↓reduceIte, mul_zero, zero_add]
      exact cancel_mean S.K S.ε S.L S.N j S.famB hG.nU_pos _ β hG.K_pos hG.N_pos hG.ε_nonneg
        (hG.cancel.trans le_rfl) (fun u u' h => S.Dl_sub_mem_famB p p' q q' hE u u' h) hnr
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset (Fin S.m))) =>
    Finset.sum_le_sum (fun p' (_ : p' ∈ (Finset.univ : Finset (Fin S.m))) =>
      Finset.sum_le_sum (fun q (_ : q ∈ (Finset.univ : Finset (Fin S.m))) =>
        Finset.sum_le_sum (fun q' (_ : q' ∈ (Finset.univ : Finset (Fin S.m))) =>
          hterm p p' q q'))))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hc := collision_count S.m
  have hsum' := hsum.trans (add_le_add_left (mul_le_mul_of_nonneg_left hc hNd) _)
  calc 1 / (S.m : ℝ) ^ 4 * _ ≤ 1 / (S.m : ℝ) ^ 4 *
      ((S.N : ℝ) ^ d * (2 * (S.m : ℝ) ^ 3) +
        S.m * (S.m * (S.m * (S.m * ((S.N : ℝ) ^ d * S.ε))))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = (S.N : ℝ) ^ d * (2 / S.m + S.ε) := by field_simp

lemma sum_sqrt_le {Y : Type*} [Fintype Y] (G : Y → ℝ) (C : ℝ) (hG0 : ∀ y, 0 ≤ G y)
    (hC : ∑ y, G y ≤ Fintype.card Y * C) :
    ∑ y, Real.sqrt (G y) ≤ Fintype.card Y * Real.sqrt C := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y)
    (fun y => Real.sqrt (G y)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hCS
  simp_rw [Real.sq_sqrt (hG0 _)] at hCS
  have hY : (0 : ℝ) ≤ Fintype.card Y := by positivity
  have hC0 : 0 ≤ C ∨ Fintype.card Y = 0 := by
    rcases Nat.eq_zero_or_pos (Fintype.card Y) with h | h
    · exact Or.inr h
    · left
      have : 0 ≤ ∑ y, G y := Finset.sum_nonneg (fun y _ => hG0 y)
      have hYp : (0 : ℝ) < Fintype.card Y := by exact_mod_cast h
      by_contra hneg; push Not at hneg
      nlinarith
  rcases hC0 with hC0 | hY0
  · have h2 : (∑ y, Real.sqrt (G y)) ^ 2 ≤ ((Fintype.card Y : ℝ) * Real.sqrt C) ^ 2 := by
      calc (∑ y, Real.sqrt (G y)) ^ 2 ≤ (∑ y, G y) * Fintype.card Y := hCS
        _ ≤ (Fintype.card Y * C) * Fintype.card Y := by gcongr
        _ = ((Fintype.card Y : ℝ) * Real.sqrt C) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hC0]; ring
    exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
      (by positivity) two_ne_zero).1 h2
  · have : IsEmpty Y := Fintype.card_eq_zero_iff.1 hY0
    simp

lemma Gf_nonneg (j : ℕ) (y : Fin d → Fin S.N) (β : Fin d → ℝ) : 0 ≤ S.Gf j y β := by
  unfold Gf
  refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => ?_)))))
  split_ifs
  · exact zero_le_one
  · exact norm_nonneg _

open Classical in
/-- Average of the first cost. -/
theorem sum_f_le (hG : S.Good H a0) (α : Fin d → ℝ) :
    ∑ j ∈ Finset.range S.J, ∑ y : Fin d → Fin S.N, S.f j y α ≤
      (S.N : ℝ) ^ d * (S.J * S.ε + 2) := by
  have hNd : (0 : ℝ) ≤ (S.N : ℝ) ^ d := by positivity
  set exc := (Finset.range S.J).filter
    (fun j => ¬ Small S.ε S.L S.N j S.famA α ∧ Resonant S.K S.L S.N j S.famB α) with hexc
  have hcount : exc.card ≤ 2 :=
    scale_lemma S.ε S.K H a0 S.L S.N S.J S.famA S.famB α hG.K_pos hG.N_pos hG.L_pos hG.a0_pos
      hG.hA hG.hBadj hG.hBent hG.hdet hG.hsmall hG.hLa hG.hNbig
  have hj : ∀ j ∈ Finset.range S.J, ∑ y : Fin d → Fin S.N, S.f j y α ≤
      (S.N : ℝ) ^ d * S.ε + (S.N : ℝ) ^ d * (if j ∈ exc then 1 else 0) := by
    intro j hjr
    by_cases hs : Small S.ε S.L S.N j S.famA α
    · have : ∀ y, S.f j y α = 0 := fun y => S.f_small (by linarith [hG.ε_le]) hs y
      simp only [this, Finset.sum_const_zero]
      have : 0 ≤ (S.N : ℝ) ^ d * (if j ∈ exc then 1 else 0) := by
        split_ifs <;> simp [hNd]
      nlinarith [hG.ε_nonneg]
    · by_cases hr : Resonant S.K S.L S.N j S.famB α
      · have hje : j ∈ exc := by rw [hexc, Finset.mem_filter]; exact ⟨hjr, hs, hr⟩
        simp only [hje, ↓reduceIte, mul_one]
        have : ∑ y : Fin d → Fin S.N, S.f j y α ≤ ∑ _y : Fin d → Fin S.N, (1 : ℝ) :=
          Finset.sum_le_sum (fun y _ => S.f_le_one hG.nU_pos j y α)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_pow] at this
        nlinarith [hG.ε_nonneg]
      · have h1 : ∑ y : Fin d → Fin S.N, S.f j y α ≤
            ∑ y : Fin d → Fin S.N, ‖Pav S.L S.N j S.Au α y‖ :=
          Finset.sum_le_sum (fun y _ => S.f_le_norm j y α)
        have h2 := cancel_mean S.K S.ε S.L S.N j S.famB hG.nU_pos S.Au α hG.K_pos hG.N_pos
          hG.ε_nonneg hG.cancel (fun u u' h => S.Au_sub_mem_famB u u' h) hr
        have : 0 ≤ (S.N : ℝ) ^ d * (if j ∈ exc then 1 else 0) := by
          split_ifs <;> simp [hNd]
        linarith
  refine (Finset.sum_le_sum hj).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum,
    Finset.sum_boole]
  have : (((Finset.range S.J).filter (fun j => j ∈ exc)).card : ℝ) ≤ 2 := by
    have h1 : (Finset.range S.J).filter (fun j => j ∈ exc) = exc := by
      ext j; simp only [Finset.mem_filter, hexc]; tauto
    rw [h1]; exact_mod_cast hcount
  rw [nsmul_eq_mul]
  nlinarith

open Classical in
/-- Average of the second cost. -/
theorem sum_g_le (hG : S.Good H a0) (β : Fin d → ℝ) :
    ∑ j ∈ Finset.range S.J, ∑ y : Fin d → Fin S.N, S.g j y β ≤
      (S.N : ℝ) ^ d * (S.J * (S.ε + Real.sqrt (2 / S.m + S.ε)) + 2) := by
  have hNd : (0 : ℝ) ≤ (S.N : ℝ) ^ d := by positivity
  have hsq0 : 0 ≤ Real.sqrt (2 / S.m + S.ε) := Real.sqrt_nonneg _
  set exc := (Finset.range S.J).filter
    (fun j => ¬ Small S.ε S.L S.N j S.famA β ∧ Resonant S.K S.L S.N j S.famB β) with hexc
  have hcount : exc.card ≤ 2 :=
    scale_lemma S.ε S.K H a0 S.L S.N S.J S.famA S.famB β hG.K_pos hG.N_pos hG.L_pos hG.a0_pos
      hG.hA hG.hBadj hG.hBent hG.hdet hG.hsmall hG.hLa hG.hNbig
  have hcardY : (Fintype.card (Fin d → Fin S.N) : ℝ) = (S.N : ℝ) ^ d := by
    simp
  have hj : ∀ j ∈ Finset.range S.J, ∑ y : Fin d → Fin S.N, S.g j y β ≤
      (S.N : ℝ) ^ d * (S.ε + Real.sqrt (2 / S.m + S.ε)) +
        (S.N : ℝ) ^ d * (if j ∈ exc then 1 else 0) := by
    intro j hjr
    have hex0 : 0 ≤ (S.N : ℝ) ^ d * (if j ∈ exc then 1 else 0) := by
      split_ifs <;> simp [hNd]
    by_cases hs : Small S.ε S.L S.N j S.famA β
    · have : ∀ y, S.g j y β = S.ε := fun y => by simp only [g, hs, ↓reduceIte]
      simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hcardY]
      nlinarith
    · by_cases hr : Resonant S.K S.L S.N j S.famB β
      · have hje : j ∈ exc := by rw [hexc, Finset.mem_filter]; exact ⟨hjr, hs, hr⟩
        have : ∀ y, S.g j y β = 1 := fun y => by simp only [g, hs, hr, ↓reduceIte]
        simp only [this, hje, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        rw [hcardY]
        nlinarith [hG.ε_nonneg]
      · have : ∀ y, S.g j y β = Real.sqrt (S.Gf j y β) := fun y => by
          simp only [g, hs, hr, ↓reduceIte]
        simp only [this]
        have h1 := sum_sqrt_le (fun y => S.Gf j y β) (2 / S.m + S.ε)
          (fun y => S.Gf_nonneg j y β) (by rw [hcardY]; exact S.sum_Gf_le hG j β hr)
        rw [hcardY] at h1
        nlinarith [hG.ε_nonneg]
  refine (Finset.sum_le_sum hj).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum,
    Finset.sum_boole]
  have : (((Finset.range S.J).filter (fun j => j ∈ exc)).card : ℝ) ≤ 2 := by
    have h1 : (Finset.range S.J).filter (fun j => j ∈ exc) = exc := by
      ext j; simp only [Finset.mem_filter, hexc]; tauto
    rw [h1]; exact_mod_cast hcount
  rw [nsmul_eq_mul]
  nlinarith

end Setup

end BukhIndependentDistances
