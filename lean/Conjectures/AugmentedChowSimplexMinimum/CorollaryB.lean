import Conjectures.AugmentedChowSimplexMinimum.TheoremA
import Conjectures.AugmentedChowSimplexMinimum.Polar
import Conjectures.AugmentedChowSimplexMinimum.Gamma

/-!
# Corollary B: the simplex minimises the γ-coefficients of the augmented Chow polynomials

The left and right augmented Chow polynomials of a polytope are the values of the augmented Chow functions
of its face lattice on the whole lattice. This file proves that they have γ-coefficients, that these are
nonnegative, and that the simplex minimises all of them. It also contains the stronger comparisons with
pyramids over vertex figures and facets, the minimisation of the `cd`-index, and the polar form of
Theorem A.
-/

namespace AugmentedChowSimplexMinimum

open Polynomial Finset W

/-- The left augmented Chow polynomial of a polytope. -/
noncomputable def leftAugChow {N : ℕ} (P : Polytope N) : ℝ[X] := leftAug (frank P) ⊥ ⊤

/-- The right augmented Chow polynomial of a polytope. -/
noncomputable def rightAugChow {N : ℕ} (P : Polytope N) : ℝ[X] := rightAug (frank P) ⊥ ⊤

lemma leftAugChow_eq_ev {N : ℕ} (P : Polytope N) : leftAugChow P = ev augW (cdIndex P) :=
  leftAug_eq_ev (isEulerian_face P) (face_bot_lt_top P)

section polar

variable {N M : ℕ} {P : Polytope N} {P' : Polytope M} (f : Face P → Face P') (hle : ∀ F G, f F ≤ f G ↔ G ≤ F)
  (hf : Function.Surjective f)
include hle hf

/-- The right augmented Chow polynomial is the left augmented Chow polynomial of a polar polytope. -/
theorem rightAugChow_polar : rightAugChow P = leftAugChow P' := by
  rw [rightAugChow, rightAug_eq_dual f hle (frank_polar f hle hf) hf (isEulerian_face P), polar_bot f hle hf,
    polar_top f hle hf, leftAugChow]

end polar

lemma rightAugChow_eq_ev {N : ℕ} (P : Polytope N) : rightAugChow P = ev augW (revCD (cdIndex P)) := by
  obtain ⟨M, P', f, h1, h2⟩ := exists_polar P
  rw [rightAugChow_polar f h1 h2, leftAugChow_eq_ev, (cdIndex_polar f h1 h2).1]

theorem isGamma_left {N : ℕ} (P : Polytope N) :
    IsGamma (P.dim + 1) (leftAugChow P) fun q => (ev gaug (cdIndex P)).coeff q := by
  rw [leftAugChow_eq_ev]; exact isGamma_ev_augW (Hom_cdIndex P)

theorem isGamma_right {N : ℕ} (P : Polytope N) :
    IsGamma (P.dim + 1) (rightAugChow P) fun q => (ev gaug (revCD (cdIndex P))).coeff q := by
  rw [rightAugChow_eq_ev]; exact isGamma_ev_augW (Hom_cdIndex P).revCD

/-- The `cd`-index of the interval below a face `F`, from a polytope with this face lattice. -/
lemma cdx_face {N : ℕ} (P : Polytope N) {F : Face P} {M : ℕ} (Q : Polytope M) (e : Face Q ≃o Set.Icc (⊥ : Face P) F) :
    cdx (frank P) ⊥ F = cdIndex Q ∧ Q.dim + 1 = frank P F ∧ F ≠ ⊥ := by
  have hE := isEulerian_face P
  have hF : ⊥ ≤ F := bot_le
  let f : Face Q ↪o Face P := e.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hf : ∀ (a b : Face Q) (c : Face P), f a ≤ c → c ≤ f b → c ∈ Set.range f := fun a b c _ h2 =>
    ⟨e.symm ⟨c, bot_le, h2.trans (e b).2.2⟩, by change (e (e.symm _)).1 = c; rw [e.apply_symm_apply]⟩
  have h1 : f ⊥ = ⊥ := by
    have : e ⊥ ≤ ⟨⊥, le_rfl, hF⟩ := by rw [← e.le_symm_apply]; exact bot_le
    exact le_bot_iff.1 this
  have h2 : f ⊤ = F := by
    have : (⟨F, hF, le_rfl⟩ : Set.Icc (⊥ : Face P) F) ≤ e ⊤ := by rw [← e.symm_apply_le]; exact le_top
    exact le_antisymm (e ⊤).2.2 this
  have h4 : IsEulerian fun G => frank P (f G) := IsEulerian.of_embed f (k := 0) (fun _ => rfl) hf hE
  have h5 : ∀ G, frank P (f G) = frank Q G := rank_unique h4 (isEulerian_face Q) (by simp [h1])
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1, ← h2, cdIndex]
    exact cdx_embed f (k := 0) h5 (fun a b c h6 h7 => hf a b c h6.le h7.le) ⊥ ⊤
  · rw [← h2, h5, frank_top]
  · rw [← h1, ← h2]; exact f.injective.ne (face_bot_lt_top Q).ne'

section main

variable (hK : KaruRHL)
include hK

/-- The γ-coefficients of the left and right augmented Chow polynomials exist and are nonnegative. -/
theorem gamma_nonneg {N : ℕ} (P : Polytope N) :
    (∃ γ, IsGamma (P.dim + 1) (leftAugChow P) γ ∧ ∀ q, 0 ≤ γ q) ∧
      ∃ γ, IsGamma (P.dim + 1) (rightAugChow P) γ ∧ ∀ q, 0 ≤ γ q := by
  refine ⟨⟨_, isGamma_left P, PNN_gaug (Hom_cdIndex P) (NN_cdIndex hK P)⟩, _, isGamma_right P, ?_⟩
  obtain ⟨M, P', f, h1, h2⟩ := exists_polar P
  rw [← (cdIndex_polar f h1 h2).1]
  exact PNN_gaug (Hom_cdIndex P') (NN_cdIndex hK P')

/-- **Corollary B**, left augmented Chow polynomial: the simplex minimises every γ-coefficient among the
polytopes of the same dimension. -/
theorem corollaryB_left {N : ℕ} (P : Polytope N) {M : ℕ} (D : Polytope M) (hD : IsSimplex D P.dim) {γP γD : ℕ → ℝ}
    (hP : IsGamma (P.dim + 1) (leftAugChow P) γP) (hγ : IsGamma (P.dim + 1) (leftAugChow D) γD) (q : ℕ) :
    γD q ≤ γP q := by
  obtain ⟨h1, h2⟩ := hD.cdIndex
  rw [hP.unique (isGamma_left P), hγ.unique (h2 ▸ isGamma_left D)]
  refine gaug_le (Hom_cdIndex P) ((Hom_cdIndex D).cast h2) (fun w => ?_) q
  rw [h1]; exact NN_simplex hK P w

/-- **Corollary B**, right augmented Chow polynomial: the simplex minimises every γ-coefficient among the
polytopes of the same dimension. -/
theorem corollaryB_right {N : ℕ} (P : Polytope N) {M : ℕ} (D : Polytope M) (hD : IsSimplex D P.dim) {γP γD : ℕ → ℝ}
    (hP : IsGamma (P.dim + 1) (rightAugChow P) γP) (hγ : IsGamma (P.dim + 1) (rightAugChow D) γD) (q : ℕ) :
    γD q ≤ γP q := by
  obtain ⟨h1, h2⟩ := hD.cdIndex
  obtain ⟨M', P', f, h3, h4⟩ := exists_polar P
  obtain ⟨h5, h6⟩ := cdIndex_polar f h3 h4
  rw [hP.unique (isGamma_right P), hγ.unique (h2 ▸ isGamma_right D), ← h5, h1, revCD_simplex, ← h6]
  refine gaug_le (Hom_cdIndex P') ?_ (NN_simplex hK P') q
  rw [h6, ← h1]; exact (Hom_cdIndex D).cast h2

/-- The γ-coefficients of the left augmented Chow polynomial of a polytope `P` are at least those of the
pyramid `R` over the vertex figure `Q` at any vertex `V`. -/
theorem left_ge_pyramid {N : ℕ} (P : Polytope N) {V : Face P} (hV : IsAtom V) {M : ℕ} (Q R : Polytope M)
    (e : Face Q ≃o Set.Icc V (⊤ : Face P)) (hR : IsPyramid R Q) {γP γR : ℕ → ℝ}
    (hP : IsGamma (P.dim + 1) (leftAugChow P) γP) (hγ : IsGamma (P.dim + 1) (leftAugChow R) γR) (q : ℕ) :
    γR q ≤ γP q := by
  have hV1 : frank P V = 1 := by rw [(isEulerian_face P).cov _ _ (bot_covBy_iff.2 hV), frank_bot]
  obtain ⟨h1, h2⟩ := cdx_vertex P hV1 Q e
  obtain ⟨h3, h4⟩ := hR.cdIndex
  have hVt : V < ⊤ := lt_of_le_of_ne le_top (by rintro rfl; rw [frank_top] at hV1; omega)
  have h5 : R.dim = P.dim := by omega
  rw [hP.unique (isGamma_left P), hγ.unique (h5 ▸ isGamma_left R)]
  refine gaug_le (Hom_cdIndex P) ((Hom_cdIndex R).cast h5) (fun w => ?_) q
  rw [h3, ← h1]; exact NN_first hK P hV1 hVt w

/-- The γ-coefficients of the right augmented Chow polynomial of a polytope `P` are at least those of the
pyramid `R` over any facet. The polytope `Q` has the face lattice of the facet `F`. -/
theorem right_ge_pyramid {N : ℕ} (P : Polytope N) {F : Face P} (hF : IsCoatom F) {M : ℕ} (Q R : Polytope M)
    (e : Face Q ≃o Set.Icc (⊥ : Face P) F) (hR : IsPyramid R Q) {γP γR : ℕ → ℝ}
    (hP : IsGamma (P.dim + 1) (rightAugChow P) γP) (hγ : IsGamma (P.dim + 1) (rightAugChow R) γR) (q : ℕ) :
    γR q ≤ γP q := by
  obtain ⟨M', P', f, h3, h4⟩ := exists_polar P
  obtain ⟨h5, h6⟩ := cdIndex_polar f h3 h4
  have hE := isEulerian_face P
  obtain ⟨h13, h16, hF0⟩ := cdx_face P Q e
  have h7 := frank_polar f h3 h4 F
  have h8 : frank P F + 1 = P.dim + 1 := by rw [← frank_top P, hE.cov _ _ (covBy_top_iff.2 hF)]
  have h9 : frank P' (f F) = 1 := by omega
  have h10 : f F < ⊤ := by
    rw [← polar_bot f h3 h4, dual_lt f h3 (frank_polar f h3 h4) h4]; exact bot_lt_iff_ne_bot.2 hF0
  obtain ⟨h11, h12⟩ := hR.cdIndex
  have h14 : R.dim = P.dim := by omega
  have h15 := NN_first hK P' h9 h10
  rw [← polar_bot f h3 h4, cdx_dual f h3 hE (frank_polar f h3 h4) h4 ⊥ F (bot_lt_iff_ne_bot.2 hF0), h13,
    ← revCD_pyrCD, ← h11] at h15
  rw [hP.unique (isGamma_right P), hγ.unique (h14 ▸ isGamma_right R), ← h5]
  exact gaug_le ((Hom_cdIndex P').cast h6) ((Hom_cdIndex R).cast h14).revCD h15 q

/-- The theorem of Billera and Ehrenborg, the case `m = 0`: the simplex minimises the `cd`-index. -/
theorem cdIndex_simplex_le {N : ℕ} (P : Polytope N) {M : ℕ} (D : Polytope M) (hD : IsSimplex D P.dim) (w : W) :
    (cdIndex D).coeff w ≤ (cdIndex P).coeff w := by
  obtain ⟨h1, h2⟩ := hD.cdIndex
  have h3 := (Hom_cdIndex P).sub ((Hom_cdIndex D).cast h2)
  have h4 := CNN_of_NN h3 (fun u => by rw [h1]; exact NN_simplex hK P u) w
  rwa [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_nonneg] at h4

/-- The polar form of Theorem A: the inequality for the reversed functional `(g_m^k)^*` with a word on the
left. -/
theorem theoremA_polar {N : ℕ} (P : Polytope N) {M : ℕ} (D : Polytope M) (hD : IsSimplex D P.dim)
    (w : W) (hw : w.deg ≤ P.dim) (m : ℕ) :
    pair (mon w * revCD (gpoly (P.dim - w.deg) m)) (cdIndex D) ≤
      pair (mon w * revCD (gpoly (P.dim - w.deg) m)) (cdIndex P) := by
  obtain ⟨M', P', f, h3, h4⟩ := exists_polar P
  obtain ⟨h5, h6⟩ := cdIndex_polar f h3 h4
  have h7 := theoremA_simplex hK P' D (h6 ▸ hD) (rev w) (by rw [deg_rev, h6]; exact hw) m
  have key : ∀ H φ : CD, pair (revCD H) φ = pair H (revCD φ) := fun H φ => by
    rw [pair, pair, ev_revCD]; simp only [coeff_revCD]
  have h8 : mon w * revCD (gpoly (P.dim - w.deg) m) = revCD (gpoly (P.dim - w.deg) m * mon (rev w)) := by
    rw [revCD_mul, revCD_mon, rev_rev]
  rw [deg_rev, h6, h5] at h7
  rw [h8, key, key]
  have h9 : revCD (cdIndex D) = cdIndex D := by rw [hD.cdIndex.1, revCD_simplex]
  rw [h9]; exact h7

end main

/-! ### The values for the simplex -/

lemma ev_simplex {N : Type*} [AddCommGroup N] [Module ℝ N] (B : W → N) (n : ℕ) :
    ev B (pyrCD^[n] 1) = (pyr^[n] B) W.one := by
  induction n generalizing B with
  | zero => exact ev_one B
  | succ n ih => rw [Function.iterate_succ_apply', ev_pyrCD, ih, Function.iterate_succ_apply]

lemma gam_d_of_odd {w : W} (h : ¬ Even w.deg) : gam (d w) = 0 := by rw [gam_d, actD_apply, ite_eq_right h]

lemma gam_d_of_even {w : W} {k : ℕ} (h : w.deg = 2 * k) {a : ℝ} (ha : (gam w).coeff k = a) :
    gam (d w) = C a * X ^ (k + 1) := by
  rw [gam_d, actD_apply, h, ite_eq_left (even_two_mul k), Nat.mul_div_cancel_left k two_pos, ha]

lemma gam_v1 : gam (d one) = X := by rw [gam_d_of_even (k := 0) (a := 1) rfl (by simp)]; simp
lemma gam_v2 : gam (d (c one)) = 0 := gam_d_of_odd (by simp)
lemma gam_v3 : gam (d (c (c one))) = -X ^ 2 := by
  rw [gam_d_of_even (k := 1) (a := -1) rfl (by rw [gam_c, gam_c, gam_v1, gam_v2]; simp [coeff_one, coeff_X])]
  simp
lemma gam_v4 : gam (d (d one)) = X ^ 2 := by rw [gam_d_of_even (k := 1) (a := 1) rfl (by rw [gam_v1]; simp)]; simp
lemma gam_v5 : gam (d (c (c (c one)))) = 0 := gam_d_of_odd (by decide)
lemma gam_v6 : gam (d (c (d one))) = 0 := gam_d_of_odd (by decide)
lemma gam_v7 : gam (d (d (c one))) = 0 := gam_d_of_odd (by decide)
lemma gam_v8 : gam (d (c (c (c (c one))))) = 2 * X ^ 3 := by
  have h : gam (c (c (c (c one)))) = 1 - 3 * X + C 2 * X ^ 2 := by
    rw [gam_c, gam_v5, gam_c, gam_v3, gam_c, gam_v2, gam_c, gam_v1, gam_one, map_ofNat]; ring
  rw [gam_d_of_even (k := 2) (a := 2) rfl (by
    rw [h, ← map_ofNat C 3]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X]; norm_num), map_ofNat]
lemma gam_v9 : gam (d (c (c (d one)))) = -X ^ 3 := by
  have h : gam (c (c (d one))) = X - X ^ 2 := by rw [gam_c, gam_v6, gam_c, gam_v4, gam_v1]; ring
  rw [gam_d_of_even (k := 2) (a := -1) rfl (by rw [h]; simp [coeff_X])]; simp
lemma gam_v10 : gam (d (c (d (c one)))) = 0 := by
  have h : gam (c (d (c one))) = 0 := by rw [gam_c, gam_v7, gam_v2]; ring
  rw [gam_d_of_even (k := 2) (a := 0) rfl (by rw [h]; simp)]; simp
lemma gam_v11 : gam (d (d (c (c one)))) = -X ^ 3 := by
  rw [gam_d_of_even (k := 2) (a := -1) rfl (by rw [gam_v3]; simp)]; simp
lemma gam_v12 : gam (d (d (d one))) = X ^ 3 := by
  rw [gam_d_of_even (k := 2) (a := 1) rfl (by rw [gam_v4]; simp)]; simp

lemma simplex_poly2 : ev gaug (pyrCD^[2] 1) = 1 + 4 * X := by
  rw [ev_simplex]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, pyr, gaug, gam_v1, gam_v2]
  ring

lemma simplex_poly3 : ev gaug (pyrCD^[3] 1) = 1 + 11 * X + 5 * X ^ 2 := by
  rw [ev_simplex]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, pyr, gaug, gam_v1, gam_v2, gam_v3, gam_v4]
  ring

lemma simplex_poly4 : ev gaug (pyrCD^[4] 1) = 1 + 26 * X + 43 * X ^ 2 := by
  rw [ev_simplex]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, pyr, gaug, gam_v1, gam_v2, gam_v3, gam_v4,
    gam_v5, gam_v6, gam_v7]
  ring

lemma simplex_poly5 : ev gaug (pyrCD^[5] 1) = 1 + 57 * X + 230 * X ^ 2 + 61 * X ^ 3 := by
  rw [ev_simplex]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, pyr, gaug, gam_v1, gam_v2, gam_v3, gam_v4,
    gam_v5, gam_v6, gam_v7, gam_v8, gam_v9, gam_v10, gam_v11, gam_v12]
  ring

/-- The γ-coefficients of both augmented Chow polynomials of a simplex are the coefficients of one polynomial. -/
lemma isGamma_simplex {N : ℕ} {D : Polytope N} {n : ℕ} (hD : IsSimplex D n) :
    IsGamma (n + 1) (leftAugChow D) (fun q => (ev gaug (pyrCD^[n] 1)).coeff q) ∧
      IsGamma (n + 1) (rightAugChow D) fun q => (ev gaug (pyrCD^[n] 1)).coeff q := by
  obtain ⟨h1, h2⟩ := hD.cdIndex
  have h3 := isGamma_left D
  have h4 := isGamma_right D
  rw [h2, h1] at h3 h4
  rw [revCD_simplex] at h4
  exact ⟨h3, h4⟩

/-- The sequence with the given first terms, followed by zeros. -/
def ofList (l : List ℝ) (q : ℕ) : ℝ := l.getD q 0

/-- **The table of γ-coefficients** of the simplices of dimension 2, 3, 4, 5, for both augmented Chow polynomials. -/
theorem simplex_table {N : ℕ} (D : Polytope N) :
    (IsSimplex D 2 → IsGamma 3 (leftAugChow D) (ofList [1, 4]) ∧ IsGamma 3 (rightAugChow D) (ofList [1, 4])) ∧
    (IsSimplex D 3 → IsGamma 4 (leftAugChow D) (ofList [1, 11, 5]) ∧ IsGamma 4 (rightAugChow D) (ofList [1, 11, 5])) ∧
    (IsSimplex D 4 → IsGamma 5 (leftAugChow D) (ofList [1, 26, 43]) ∧
      IsGamma 5 (rightAugChow D) (ofList [1, 26, 43])) ∧
    (IsSimplex D 5 → IsGamma 6 (leftAugChow D) (ofList [1, 57, 230, 61]) ∧
      IsGamma 6 (rightAugChow D) (ofList [1, 57, 230, 61])) := by
  have key : ∀ (a b e f : ℝ) (q : ℕ), (C a + C b * X + C e * X ^ 2 + C f * X ^ 3 : ℝ[X]).coeff q =
      ofList [a, b, e, f] q := by
    intro a b e f q
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, ofList]
    rcases q with _ | _ | _ | _ | q <;> simp
  have h2 : (fun q => (ev gaug (pyrCD^[2] 1)).coeff q) = ofList [1, 4] := by
    funext q
    have := key 1 4 0 0 q
    simp only [map_ofNat, map_one, map_zero, zero_mul, add_zero] at this
    rw [simplex_poly2, this]; rcases q with _ | _ | _ | _ | q <;> simp [ofList]
  have h3 : (fun q => (ev gaug (pyrCD^[3] 1)).coeff q) = ofList [1, 11, 5] := by
    funext q
    have := key 1 11 5 0 q
    simp only [map_ofNat, map_one, map_zero, zero_mul, add_zero] at this
    rw [simplex_poly3, this]; rcases q with _ | _ | _ | _ | q <;> simp [ofList]
  have h4 : (fun q => (ev gaug (pyrCD^[4] 1)).coeff q) = ofList [1, 26, 43] := by
    funext q
    have := key 1 26 43 0 q
    simp only [map_ofNat, map_one, map_zero, zero_mul, add_zero] at this
    rw [simplex_poly4, this]; rcases q with _ | _ | _ | _ | q <;> simp [ofList]
  have h5 : (fun q => (ev gaug (pyrCD^[5] 1)).coeff q) = ofList [1, 57, 230, 61] := by
    funext q
    have := key 1 57 230 61 q
    simp only [map_ofNat, map_one] at this
    rw [simplex_poly5, this]
  exact ⟨fun h => h2 ▸ isGamma_simplex h, fun h => h3 ▸ isGamma_simplex h, fun h => h4 ▸ isGamma_simplex h,
    fun h => h5 ▸ isGamma_simplex h⟩

end AugmentedChowSimplexMinimum
