import Conjectures.BukhIndependentDistances.Construct
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bukh independent distances: the map to three-space

Section 4 of `finite.md`, geometric part. For normalized squared lengths `t_i`, every sign
vector `s` with coordinate sum one has weight `w(s) = ∑ s_i t_i`. The lattice is mapped linearly
to `ℂ × ℝ = ℝ³` by sending the two blocks of each sign vector to `√(w(s)) [·]` in the complex
plane and each incidence coordinate to a vertical displacement. A random shift then moves every
point by the prescribed distance `D_i`, because the weights of `s` and `2 e_i - s` add up to
`2 t_i` and `c_t^2 + (t/m)^2 = 1`.
-/

namespace BukhIndependentDistances

open Complex Finset

variable {d : ℕ}

namespace Setup

variable (S : Setup d)

/-- Weight `∑ s_i t_i` of the sign vector with positive set `P`. -/
noncomputable def wt (t : S.Idx → ℝ) (P : Finset S.Idx) : ℝ :=
  ∑ i, if i ∈ P then t i else -t i

/-- Radius `r_i = L^j C |[x]|` of the step attached to `i = (j, x)`. -/
noncomputable def rad (bv : Fin d → ℂ) (C : ℕ) (i : S.Idx) : ℝ :=
  (S.L : ℝ) ^ (i.1 : ℕ) * C * ‖emb bv (xv i.2)‖

/-- Horizontal (complex) component of the linear map. -/
noncomputable def hz (bv : Fin d → ℂ) (t : S.Idx → ℝ) (v : S.Lat → ℤ) : ℂ :=
  ∑ P : Finset S.Idx, (Real.sqrt (S.wt t P) : ℂ) *
    (emb bv (fun k => v (Sum.inl (P, k))) + emb bv (fun k => v (Sum.inr (Sum.inl (P, k)))))

/-- Vertical component of the linear map. -/
noncomputable def vz (bv : Fin d → ℂ) (C : ℕ) (t : S.Idx → ℝ) (v : S.Lat → ℤ) : ℝ :=
  ∑ w : Finset S.Idx × S.Idx,
    S.rad bv C w.2 * Real.sqrt (S.wt t (S.Pstar w.1 w.2)) / S.m * v (Sum.inr (Sum.inr w))

/-- The point of `ℝ³` attached to a lattice point. -/
noncomputable def T (bv : Fin d → ℂ) (C : ℕ) (t : S.Idx → ℝ) (v : S.Lat → ℤ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(S.hz bv t v).re, (S.hz bv t v).im, S.vz bv C t v]

lemma hz_add (bv : Fin d → ℂ) (t : S.Idx → ℝ) (v w : S.Lat → ℤ) :
    S.hz bv t (v + w) = S.hz bv t v + S.hz bv t w := by
  unfold hz
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  have h1 : (fun k => (v + w) (Sum.inl (P, k))) =
      (fun k => v (Sum.inl (P, k))) + (fun k => w (Sum.inl (P, k))) := rfl
  have h2 : (fun k => (v + w) (Sum.inr (Sum.inl (P, k)))) =
      (fun k => v (Sum.inr (Sum.inl (P, k)))) + (fun k => w (Sum.inr (Sum.inl (P, k)))) := rfl
  rw [h1, h2, emb_add, emb_add]; ring

lemma vz_add (bv : Fin d → ℂ) (C : ℕ) (t : S.Idx → ℝ) (v w : S.Lat → ℤ) :
    S.vz bv C t (v + w) = S.vz bv C t v + S.vz bv C t w := by
  unfold vz
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  simp only [Pi.add_apply]; push_cast; ring

lemma emb_ite (bv : Fin d → ℂ) {P : Prop} [Decidable P] (x : Fin d → ℤ) :
    emb bv (fun k => if P then x k else 0) = if P then emb bv x else 0 := by
  split_ifs
  · rfl
  · unfold emb; simp

lemma wt_add_wt_Pstar (t : S.Idx → ℝ) (P : Finset S.Idx) (i : S.Idx) (hi : i ∈ P) :
    S.wt t P + S.wt t (S.Pstar P i) = 2 * t i := by
  classical
  unfold wt
  rw [← Finset.sum_add_distrib]
  have : ∀ i' : S.Idx, ((if i' ∈ P then t i' else -t i') +
      (if i' ∈ S.Pstar P i then t i' else -t i')) = if i = i' then 2 * t i else 0 := by
    intro i'
    unfold Pstar
    by_cases h : i' = i
    · subst h; simp [hi]; ring
    · by_cases hP : i' ∈ P
      · simp [h, hP, Ne.symm h]
      · simp [h, hP, Ne.symm h]
  rw [Finset.sum_congr rfl (fun i' _ => this i'), Finset.sum_ite_eq]
  simp

/-- **Step length.** Every random shift moves the point by `√(2 t_i) r_i`. -/
theorem dist_T_shift (bv : Fin d → ℂ) (C : ℕ) (t : S.Idx → ℝ) (b : ℕ)
    (hb : 2 * b = Fintype.card S.Idx + 1) (hm : 0 < S.m)
    (hRu : ∀ u, Realizes bv (S.Au u) ((C : ℂ) * zeta S.nU u))
    (hRc : ∀ (n : ℤ) (u : Fin S.nU), n.natAbs < S.m →
      Realizes bv (S.Ac n u) ((C : ℂ) * (Complex.I * (cc S.m n.natAbs : ℂ) * zeta S.nU u)))
    (hwt : ∀ P : Finset S.Idx, P.card = b → 0 ≤ S.wt t P)
    (v : S.Lat → ℤ) (ω : S.Om b) :
    dist (S.T bv C t v) (S.T bv C t (v + S.shift b ω)) ^ 2 =
      2 * t ω.1.1.2 * S.rad bv C ω.1.1.2 ^ 2 := by
  classical
  obtain ⟨⟨⟨P, i⟩, hw⟩, u, p, p'⟩ := ω
  have hw' := hw
  unfold IncF at hw'
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hw'
  obtain ⟨⟨⟨_, hPc⟩, _⟩, hi⟩ := hw'
  simp only at hPc hi
  obtain ⟨hPs, _, _⟩ := S.Pstar_facts b hb P i hPc hi
  set n := hgt p p' with hn
  have hnm : n.natAbs < S.m := natAbs_hgt_lt p p'
  set E := emb bv (xv i.2) with hE
  set Lj : ℝ := (S.L : ℝ) ^ (i.1 : ℕ) with hLj
  set g := S.shift b ⟨⟨(P, i), hw⟩, u, p, p'⟩ with hg
  -- the horizontal displacement
  have hhz : S.hz bv t g = ((Lj * C : ℝ) : ℂ) * zeta S.nU u * E *
      ((Real.sqrt (S.wt t P) : ℂ) +
        ((Real.sqrt (S.wt t (S.Pstar P i)) * cc S.m n.natAbs : ℝ) : ℂ) * Complex.I) := by
    unfold hz
    have hX : ∀ Q : Finset S.Idx, emb bv (fun k => g (Sum.inl (Q, k))) =
        if Q = P then (Lj : ℂ) * ((C : ℂ) * zeta S.nU u * E) else 0 := by
      intro Q
      have : (fun k => g (Sum.inl (Q, k))) = fun k => if Q = P then
          ((S.L : ℤ) ^ (i.1 : ℕ) • ((S.Au u).mulVec (xv i.2))) k else 0 := by
        funext k; simp only [hg, shift, Sum.elim_inl]; rfl
      rw [this, emb_ite, emb_smul, hRu u (xv i.2)]
      simp [hLj, hE]
    have hY : ∀ Q : Finset S.Idx, emb bv (fun k => g (Sum.inr (Sum.inl (Q, k)))) =
        if Q = S.Pstar P i then
          (Lj : ℂ) * ((C : ℂ) * (Complex.I * (cc S.m n.natAbs : ℂ) * zeta S.nU u) * E) else 0 := by
      intro Q
      have : (fun k => g (Sum.inr (Sum.inl (Q, k)))) = fun k => if Q = S.Pstar P i then
          ((S.L : ℤ) ^ (i.1 : ℕ) • ((S.Ac n u).mulVec (xv i.2))) k else 0 := by
        funext k; simp only [hg, shift, Sum.elim_inl, Sum.elim_inr]; rfl
      rw [this, emb_ite, emb_smul, hRc n u hnm (xv i.2)]
      simp [hLj, hE]
    simp only [hX, hY, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    push_cast; ring
  have hvz : S.vz bv C t g = S.rad bv C i * Real.sqrt (S.wt t (S.Pstar P i)) / S.m * n := by
    unfold vz
    have : ∀ w : Finset S.Idx × S.Idx, g (Sum.inr (Sum.inr w)) = if w = (P, i) then n else 0 := by
      intro w; simp only [hg, shift, Sum.elim_inr]; rfl
    simp_rw [this]
    simp
  have hT : dist (S.T bv C t v) (S.T bv C t (v + g)) ^ 2 =
      Complex.normSq (S.hz bv t g) + (S.vz bv C t g) ^ 2 := by
    unfold T
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), hz_add, vz_add]
    simp [Fin.sum_univ_three, Real.dist_eq, sq_abs, Complex.normSq_apply]
    ring
  rw [hT, hhz, hvz]
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_add_mul_I,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (zeta _ _), norm_zeta,
    Complex.normSq_eq_norm_sq E]
  have h1 := hwt P hPc
  have h2 := hwt (S.Pstar P i) hPs
  have hc := cc_sq S.m n.natAbs hm hnm.le
  have hmr : (S.m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hna : ((n.natAbs : ℕ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2, hc, div_pow, hna] at *
  have hsum := S.wt_add_wt_Pstar t P i hi
  unfold rad
  rw [← hE, ← hLj]
  change _ = 2 * t i * _
  have key : (Lj * C * ‖E‖ * Real.sqrt (S.wt t (S.Pstar P i)) / S.m * n) ^ 2 =
      (Lj * C * ‖E‖) ^ 2 * S.wt t (S.Pstar P i) / (S.m : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt h2]
  rw [key]
  field_simp
  have : S.wt t P = 2 * t i - S.wt t (S.Pstar P i) := by linarith
  rw [this]; ring

end Setup

end BukhIndependentDistances
