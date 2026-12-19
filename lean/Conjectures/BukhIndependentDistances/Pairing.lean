import Conjectures.BukhIndependentDistances.Scale

/-!
# Bukh independent distances: the bound separating the two frequencies

Section 3 of `finite.md`: for each scale `j` and lattice point `y`, the real Fourier average
`Q` of one incidence is bounded below by `-f(α) - g(β)`, with costs depending on one frequency
each.
-/

namespace BukhIndependentDistances

open Complex Finset

lemma norm_sum_sq_le {α : Type*} (s : Finset α) (c : α → ℂ) :
    ‖∑ i ∈ s, c i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, c i‖ ≤ ∑ i ∈ s, ‖c i‖ := norm_sum_le _ _
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖c i‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h2
  calc ‖∑ i ∈ s, c i‖ ^ 2 ≤ (∑ i ∈ s, ‖c i‖) ^ 2 := by gcongr
    _ ≤ (∑ i ∈ s, ‖c i‖ ^ 2) * s.card := h2
    _ = _ := by ring

lemma sum_comm5 {U A B C D : Type*} [Fintype U] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (F : U → A → B → C → D → ℂ) :
    ∑ u, ∑ a, ∑ b, ∑ c, ∑ x, F u a b c x = ∑ a, ∑ b, ∑ c, ∑ x, ∑ u, F u a b c x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_comm]

lemma norm_sq_eq_re (w : ℂ) : ‖w‖ ^ 2 = (w * (starRingEnd ℂ) w).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The data of the finite construction (before the choice of distances). -/
structure Setup (d : ℕ) where
  nU : ℕ
  m : ℕ
  L : ℕ
  N : ℕ
  J : ℕ
  Au : Fin nU → Mat d
  Ac : ℤ → Fin nU → Mat d
  ε : ℝ
  K : ℝ

variable {d : ℕ}

/-- Height numerator `p - p'`. -/
def hgt {m : ℕ} (p p' : Fin m) : ℤ := (p : ℤ) - p'

namespace Setup

variable (S : Setup d)

/-- Difference family `u ↦ A_{i c_n u} - A_{i c_{n'} u}`. -/
def Dl (n n' : ℤ) : Fin S.nU → Mat d := fun u => S.Ac n u - S.Ac n' u

open Classical in
/-- Matrices whose phases must be small at a small scale. -/
noncomputable def famA : Finset (Mat d) :=
  Finset.univ.image S.Au ∪
    (Finset.univ : Finset (Fin S.nU × Fin S.m × Fin S.m)).image
      (fun w => S.Ac (hgt w.2.1 w.2.2) w.1)

open Classical in
/-- Difference matrices tested for resonance. -/
noncomputable def famB : Finset (Mat d) :=
  ((Finset.univ : Finset (Fin S.nU × Fin S.nU)).filter (fun w => w.1 ≠ w.2)).image
      (fun w => S.Au w.1 - S.Au w.2) ∪
    ((Finset.univ : Finset (Fin S.m × Fin S.m × Fin S.m × Fin S.m × Fin S.nU × Fin S.nU)).filter
        (fun w => (hgt w.1 w.2.1).natAbs ≠ (hgt w.2.2.1 w.2.2.2.1).natAbs ∧
          w.2.2.2.2.1 ≠ w.2.2.2.2.2)).image
      (fun w => S.Dl (hgt w.1 w.2.1) (hgt w.2.2.1 w.2.2.2.1) w.2.2.2.2.1 -
        S.Dl (hgt w.1 w.2.1) (hgt w.2.2.1 w.2.2.2.1) w.2.2.2.2.2)

/-- The real Fourier average `Q_{j,x}(α, β, z)` of Section 3. -/
noncomputable def Q (j : ℕ) (y : Fin d → Fin S.N) (α β : Fin d → ℝ) (z : ℝ) : ℝ :=
  ((1 / ((S.nU : ℂ) * S.m * S.m)) * ∑ u, ∑ p : Fin S.m, ∑ p' : Fin S.m,
    e ((S.L : ℝ) ^ j * dotZ α ((S.Au u).mulVec (xv y)) +
      (S.L : ℝ) ^ j * dotZ β ((S.Ac (hgt p p') u).mulVec (xv y)) + z * hgt p p')).re

/-- First cost `f_{j,x}(α)`. -/
noncomputable def f (j : ℕ) (y : Fin d → Fin S.N) (α : Fin d → ℝ) : ℝ :=
  max 0 (-(Pav S.L S.N j S.Au α y).re)

/-- The square of the cancellation-case second cost. -/
noncomputable def Gf (j : ℕ) (y : Fin d → Fin S.N) (β : Fin d → ℝ) : ℝ :=
  (1 / (S.m : ℝ) ^ 4) * ∑ p : Fin S.m, ∑ p' : Fin S.m, ∑ q : Fin S.m, ∑ q' : Fin S.m,
    (if (hgt p p').natAbs = (hgt q q').natAbs then 1
      else ‖Pav S.L S.N j (S.Dl (hgt p p') (hgt q q')) β y‖)

open Classical in
/-- Second cost `g_{j,x}(β)`. -/
noncomputable def g (j : ℕ) (y : Fin d → Fin S.N) (β : Fin d → ℝ) : ℝ :=
  if Small S.ε S.L S.N j S.famA β then S.ε
  else if Resonant S.K S.L S.N j S.famB β then 1 else Real.sqrt (S.Gf j y β)

lemma f_nonneg (j : ℕ) (y : Fin d → Fin S.N) (α : Fin d → ℝ) : 0 ≤ S.f j y α := le_max_left _ _

lemma Q_ge_neg_one (hnU : 0 < S.nU) (hm : 0 < S.m) (j : ℕ) (y : Fin d → Fin S.N)
    (α β : Fin d → ℝ) (z : ℝ) : -1 ≤ S.Q j y α β z := by
  unfold Q
  set X := (1 / ((S.nU : ℂ) * S.m * S.m)) * ∑ u, ∑ p : Fin S.m, ∑ p' : Fin S.m,
    e ((S.L : ℝ) ^ j * dotZ α ((S.Au u).mulVec (xv y)) +
      (S.L : ℝ) ^ j * dotZ β ((S.Ac (hgt p p') u).mulVec (xv y)) + z * hgt p p')
  have hX : ‖X‖ ≤ 1 := by
    simp only [X]
    rw [norm_mul]
    have h1 : ‖∑ u, ∑ p : Fin S.m, ∑ p' : Fin S.m, e ((S.L : ℝ) ^ j * dotZ α ((S.Au u).mulVec (xv y)) +
      (S.L : ℝ) ^ j * dotZ β ((S.Ac (hgt p p') u).mulVec (xv y)) + z * hgt p p')‖ ≤
        S.nU * S.m * S.m := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (fun u _ => norm_sum_le _ _)).trans ?_
      refine (Finset.sum_le_sum (fun u _ => Finset.sum_le_sum
        (fun p _ => norm_sum_le _ _))).trans ?_
      simp [norm_e]; ring_nf; rfl
    have hpos : (0 : ℝ) < S.nU * S.m * S.m := by positivity
    have : ‖(1 / ((S.nU : ℂ) * S.m * S.m))‖ = 1 / (S.nU * S.m * S.m) := by
      rw [norm_div, norm_one]; norm_cast
    rw [this]
    calc 1 / ((S.nU : ℝ) * S.m * S.m) * _ ≤ 1 / ((S.nU : ℝ) * S.m * S.m) * (S.nU * S.m * S.m) := by
          gcongr
      _ = 1 := by field_simp
  have := Complex.abs_re_le_norm X
  rw [abs_le] at this
  linarith [this.1]

lemma Q_small (hnU : 0 < S.nU) (hm : 0 < S.m) (j : ℕ) (y : Fin d → Fin S.N)
    (α β : Fin d → ℝ) (z : ℝ) (hs : Small S.ε S.L S.N j S.famA β) :
    -S.f j y α - S.ε ≤ S.Q j y α β z := by
  unfold Q
  set a : Fin S.nU → ℝ := fun u => (S.L : ℝ) ^ j * dotZ α ((S.Au u).mulVec (xv y)) with ha
  set b : Fin S.nU → Fin S.m → Fin S.m → ℝ :=
    fun u p p' => (S.L : ℝ) ^ j * dotZ β ((S.Ac (hgt p p') u).mulVec (xv y)) with hb
  have hbs : ∀ u p p', ‖e (b u p p') - 1‖ ≤ S.ε := by
    intro u p p'
    refine hs _ ?_ y
    unfold famA
    rw [Finset.mem_union]; right
    rw [Finset.mem_image]; exact ⟨(u, p, p'), Finset.mem_univ _, rfl⟩
  have hnUr : (0 : ℝ) < S.nU := by exact_mod_cast hnU
  have hmr : (0 : ℝ) < S.m := by exact_mod_cast hm
  set c : ℂ := 1 / ((S.nU : ℂ) * S.m * S.m) with hc
  have hcn : ‖c‖ = 1 / ((S.nU : ℝ) * S.m * S.m) := by
    rw [hc, norm_div, norm_one]; norm_cast
  set X := c * ∑ u, ∑ p : Fin S.m, ∑ p' : Fin S.m, e (a u + b u p p' + z * hgt p p') with hX
  set X0 := c * ∑ u, ∑ p : Fin S.m, ∑ p' : Fin S.m, e (a u + z * hgt p p') with hX0
  have hdiff : ‖X - X0‖ ≤ S.ε := by
    rw [hX, hX0, ← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    have hterm : ∀ u p p', ‖e (a u + b u p p' + z * hgt p p') - e (a u + z * hgt p p')‖ ≤ S.ε := by
      intro u p p'
      have : e (a u + b u p p' + z * hgt p p') - e (a u + z * hgt p p') =
          e (a u + z * hgt p p') * (e (b u p p') - 1) := by
        rw [mul_sub, mul_one, ← e_add]; ring_nf
      rw [this, norm_mul, norm_e, one_mul]; exact hbs u p p'
    rw [norm_mul, hcn]
    have hs1 : ‖∑ u, ∑ p : Fin S.m, ∑ p' : Fin S.m,
        (e (a u + b u p p' + z * hgt p p') - e (a u + z * hgt p p'))‖ ≤
          S.nU * S.m * S.m * S.ε := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (fun u _ => norm_sum_le _ _)).trans ?_
      refine (Finset.sum_le_sum (fun u _ => Finset.sum_le_sum
        (fun p _ => norm_sum_le _ _))).trans ?_
      refine (Finset.sum_le_sum (fun u _ => Finset.sum_le_sum
        (fun p _ => Finset.sum_le_sum (fun p' _ => hterm u p p')))).trans ?_
      simp; ring_nf; rfl
    calc 1 / ((S.nU : ℝ) * S.m * S.m) * _ ≤ 1 / ((S.nU : ℝ) * S.m * S.m) *
        (S.nU * S.m * S.m * S.ε) := by gcongr
      _ = S.ε := by field_simp
  -- factor X0
  set w : ℂ := (1 / (S.m : ℂ)) * ∑ p : Fin S.m, e (z * p) with hw
  have hX0f : X0 = Pav S.L S.N j S.Au α y * ((Complex.normSq w : ℝ) : ℂ) := by
    rw [← Complex.mul_conj, hw, map_mul, map_sum]
    have h1 : (starRingEnd ℂ) (1 / (S.m : ℂ)) = 1 / (S.m : ℂ) := by simp
    rw [h1, hX0, Pav]
    have hsplit : ∀ u (p p' : Fin S.m), e (a u + z * hgt p p') =
        e (a u) * (e (z * p) * (starRingEnd ℂ) (e (z * p'))) := by
      intro u p p'
      rw [← e_sub, ← e_add]; congr 1; simp only [hgt]; push_cast; ring
    simp_rw [hsplit]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hc]
    simp only [ha]
    field_simp
  have hwn : ‖w‖ ≤ 1 := by
    rw [hw, norm_mul]
    have : ‖∑ p : Fin S.m, e (z * p)‖ ≤ S.m := by
      refine (norm_sum_le _ _).trans ?_; simp [norm_e]
    have hm1 : ‖(1 / (S.m : ℂ))‖ = 1 / (S.m : ℝ) := by rw [norm_div, norm_one]; norm_cast
    rw [hm1]
    calc 1 / (S.m : ℝ) * _ ≤ 1 / (S.m : ℝ) * S.m := by gcongr
      _ = 1 := by field_simp
  have hr0 : 0 ≤ Complex.normSq w := Complex.normSq_nonneg w
  have hr1 : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have hre : X0.re = (Pav S.L S.N j S.Au α y).re * Complex.normSq w := by
    rw [hX0f, Complex.re_mul_ofReal]
  have hfP : -S.f j y α ≤ (Pav S.L S.N j S.Au α y).re := by
    unfold f; rw [neg_le]; exact le_max_right _ _
  have hf0 := S.f_nonneg j y α
  have hX0re : -S.f j y α ≤ X0.re := by
    rw [hre]
    rcases le_or_gt 0 (Pav S.L S.N j S.Au α y).re with h | h
    · nlinarith
    · nlinarith
  have hXre : X0.re - S.ε ≤ X.re := by
    have := Complex.abs_re_le_norm (X - X0)
    rw [Complex.sub_re, abs_le] at this
    linarith [this.1]
  show -S.f j y α - S.ε ≤ X.re
  linarith

lemma Q_sq_le (hnU : 0 < S.nU) (hm : 0 < S.m) (j : ℕ) (y : Fin d → Fin S.N)
    (α β : Fin d → ℝ) (z : ℝ) : -Real.sqrt (S.Gf j y β) ≤ S.Q j y α β z := by
  unfold Q
  set a : Fin S.nU → ℝ := fun u => (S.L : ℝ) ^ j * dotZ α ((S.Au u).mulVec (xv y)) with ha
  set b : Fin S.nU → Fin S.m → Fin S.m → ℝ :=
    fun u p p' => (S.L : ℝ) ^ j * dotZ β ((S.Ac (hgt p p') u).mulVec (xv y)) with hb
  set h : Fin S.m → Fin S.m → ℝ := fun p p' => z * hgt p p' with hh
  have hnUr : (0 : ℝ) < S.nU := by exact_mod_cast hnU
  have hmr : (0 : ℝ) < S.m := by exact_mod_cast hm
  set X := (1 / ((S.nU : ℂ) * S.m * S.m)) *
    ∑ u, ∑ p : Fin S.m, ∑ p' : Fin S.m, e (a u + b u p p' + h p p') with hX
  suffices hXs : ‖X‖ ^ 2 ≤ S.Gf j y β by
    have h1 : ‖X‖ ≤ Real.sqrt (S.Gf j y β) := by
      have := Real.abs_le_sqrt hXs; rwa [abs_of_nonneg (norm_nonneg _)] at this
    have h2 := Complex.abs_re_le_norm X
    rw [abs_le] at h2
    show -Real.sqrt (S.Gf j y β) ≤ X.re
    linarith [h2.1]
  set W : Fin S.nU → ℂ := fun u => (1 / ((S.m : ℂ) * S.m)) *
    ∑ p : Fin S.m, ∑ p' : Fin S.m, e (b u p p' + h p p') with hW
  have hXW : X = (1 / (S.nU : ℂ)) * ∑ u, e (a u) * W u := by
    rw [hX, hW]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun p _ =>
      Finset.sum_congr rfl (fun p' _ => ?_)))
    rw [show a u + b u p p' + h p p' = a u + (b u p p' + h p p') by ring, e_add]
    field_simp
  have hCS : ‖X‖ ^ 2 ≤ (1 / (S.nU : ℝ)) * ∑ u, ‖W u‖ ^ 2 := by
    rw [hXW, norm_mul, mul_pow]
    have h1 := norm_sum_sq_le (Finset.univ : Finset (Fin S.nU)) (fun u => e (a u) * W u)
    simp only [Finset.card_univ, Fintype.card_fin, norm_mul, norm_e, one_mul] at h1
    have hn1 : ‖(1 / (S.nU : ℂ))‖ = 1 / (S.nU : ℝ) := by rw [norm_div, norm_one]; norm_cast
    rw [hn1]
    calc (1 / (S.nU : ℝ)) ^ 2 * ‖∑ u, e (a u) * W u‖ ^ 2
        ≤ (1 / (S.nU : ℝ)) ^ 2 * (S.nU * ∑ u, ‖W u‖ ^ 2) := by gcongr
      _ = (1 / (S.nU : ℝ)) * ∑ u, ‖W u‖ ^ 2 := by field_simp
  -- expand |W u|^2
  set T : Fin S.nU → Fin S.m → Fin S.m → Fin S.m → Fin S.m → ℂ :=
    fun u p p' q q' => e (h p p' - h q q') * e (b u p p' - b u q q') with hT
  have hWsq : ∀ u, ‖W u‖ ^ 2 = ((1 / ((S.m : ℂ) ^ 4)) *
      ∑ p : Fin S.m, ∑ p' : Fin S.m, ∑ q : Fin S.m, ∑ q' : Fin S.m, T u p p' q q').re := by
    intro u
    have h1 : (starRingEnd ℂ) (1 / ((S.m : ℂ) * S.m)) = 1 / ((S.m : ℂ) * S.m) := by simp
    rw [norm_sq_eq_re, hW, map_mul, map_sum, h1, mul_mul_mul_comm]
    simp_rw [map_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul_sum]
    have hc : (1 / ((S.m : ℂ) * S.m)) * (1 / ((S.m : ℂ) * S.m)) = 1 / (S.m : ℂ) ^ 4 := by
      field_simp
    rw [hc]
    refine congrArg (fun t => ((1 / (S.m : ℂ) ^ 4) * t).re) ?_
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p' _ => Finset.sum_congr rfl (fun q _ =>
      Finset.sum_congr rfl (fun q' _ => ?_)))
    rw [← e_sub]; simp only [hT]; rw [← e_add]; congr 1; ring
  have hmain : (1 / (S.nU : ℝ)) * ∑ u, ‖W u‖ ^ 2 =
      ((1 / ((S.m : ℂ) ^ 4)) * ∑ p : Fin S.m, ∑ p' : Fin S.m, ∑ q : Fin S.m, ∑ q' : Fin S.m,
        e (h p p' - h q q') * ((1 / (S.nU : ℂ)) * ∑ u, e (b u p p' - b u q q'))).re := by
    simp_rw [hWsq]
    rw [← Complex.re_sum, ← Complex.re_ofReal_mul]
    congr 1
    push_cast
    simp only [Finset.mul_sum]
    rw [sum_comm5]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun p' _ =>
      Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun q' _ =>
        Finset.sum_congr rfl (fun u _ => ?_)))))
    rw [hT]; ring
  have hPav : ∀ p p' q q' : Fin S.m, (1 / (S.nU : ℂ)) * ∑ u, e (b u p p' - b u q q') =
      Pav S.L S.N j (S.Dl (hgt p p') (hgt q q')) β y := by
    intro p p' q q'
    unfold Pav
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    congr 1
    simp only [hb, Dl]
    rw [← mul_sub, ← dotZ_sub_right, ← Matrix.sub_mulVec]
  have hle : ((1 / ((S.m : ℂ) ^ 4)) * ∑ p : Fin S.m, ∑ p' : Fin S.m, ∑ q : Fin S.m,
      ∑ q' : Fin S.m, e (h p p' - h q q') * ((1 / (S.nU : ℂ)) * ∑ u, e (b u p p' - b u q q'))).re
        ≤ S.Gf j y β := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Gf]
    have hm4 : ‖(1 / ((S.m : ℂ) ^ 4))‖ = 1 / (S.m : ℝ) ^ 4 := by
      rw [norm_div, norm_one, norm_pow]; norm_cast
    rw [hm4]
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p _ => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p' _ => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun q _ => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun q' _ => ?_))
    rw [norm_mul, norm_e, one_mul, hPav]
    split_ifs
    · exact norm_Pav_le_one _ _ _ hnU _ _ _
    · exact le_rfl
  linarith

theorem Q_bound (hnU : 0 < S.nU) (hm : 0 < S.m) (j : ℕ) (y : Fin d → Fin S.N)
    (α β : Fin d → ℝ) (z : ℝ) : -S.f j y α - S.g j y β ≤ S.Q j y α β z := by
  unfold g
  have hf := S.f_nonneg j y α
  split_ifs with hs hr
  · exact S.Q_small hnU hm j y α β z hs
  · linarith [S.Q_ge_neg_one hnU hm j y α β z]
  · linarith [S.Q_sq_le hnU hm j y α β z]

end Setup

end BukhIndependentDistances
