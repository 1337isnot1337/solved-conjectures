import Conjectures.AugmentedChowSimplexMinimum.Compare

/-!
# The pairing of `cd`-polynomials and the functionals `g_m^k`
-/

namespace AugmentedChowSimplexMinimum

open Polynomial Finset W

/-- The pairing for which the words are orthonormal. -/
noncomputable def pair (H φ : CD) : ℝ := ev (fun w => H.coeff w) φ

lemma pair_mon (w : W) (φ : CD) : pair (mon w) φ = φ.coeff w := by
  refine CD.induction (P := fun φ => pair (mon w) φ = φ.coeff w) φ (fun u => ?_) (fun φ ψ h1 h2 => ?_) fun a φ h => ?_
  · rw [pair, ev_mon, coeff_mon, coeff_mon]; simp only [eq_comm]
  · rw [pair] at *; rw [map_add, h1, h2]; rfl
  · rw [pair] at *; rw [map_smul, h]; rfl

lemma pair_add (H φ ψ : CD) : pair H (φ + ψ) = pair H φ + pair H ψ := map_add _ _ _
lemma pair_sub (H φ ψ : CD) : pair H (φ - ψ) = pair H φ - pair H ψ := map_sub _ _ _
lemma pair_add_left (H K φ : CD) : pair (H + K) φ = pair H φ + pair K φ := ev_add_fun _ _ _
lemma pair_smul_left (a : ℝ) (H φ : CD) : pair (a • H) φ = a * pair H φ := ev_smul_fun _ _ _
open scoped Classical in
/-- The words of degree `n`. -/
noncomputable def words : ℕ → Finset W
  | 0 => {W.one}
  | 1 => {c W.one}
  | n + 2 => (words (n + 1)).image c ∪ (words n).image d

lemma mem_words (n : ℕ) (w : W) : w ∈ words n ↔ w.deg = n := by
  classical
  induction n using words.induct generalizing w with
  | case1 => cases w <;> simp [words]
  | case2 =>
    cases w with
    | one => simp [words]
    | c w => cases w <;> simp [words]
    | d w => simp [words]
  | case3 n ih1 ih2 =>
    rw [words, mem_union, mem_image, mem_image]
    cases w with
    | one => simp
    | c w => simp [ih1, ih2]
    | d w => simp [ih1, ih2]

/-- The `cd`-polynomial `g_m^k` of degree `k` whose pairing with the `cd`-index of a polytope of dimension
`k` is the toric `g`-number with index `m`. -/
noncomputable def gpoly (k m : ℕ) : CD := ∑ u ∈ words k, (gam u).coeff m • mon u

lemma Hom_gpoly (k m : ℕ) : Hom k (gpoly k m) :=
  Hom.sum _ _ fun u hu => ((Hom.mon u).cast ((mem_words k u).1 hu)).smul _

lemma coeff_ev (B : W → ℝ[X]) (φ : CD) (m : ℕ) : (ev B φ).coeff m = ev (fun w => (B w).coeff m) φ :=
  ev_map (Polynomial.lcoeff ℝ m) B φ

/-- The numbers of Theorem A are the coefficients of the polynomials `N_w`. -/
lemma pair_gpoly_mul {k : ℕ} (m : ℕ) (w : W) {φ : CD} (hφ : Hom (k + w.deg) φ) :
    pair (gpoly k m * mon w) φ = (NN w φ).coeff m := by
  rw [NN, coeff_ev, pair]
  refine hφ.congr fun v hv => ?_
  have h1 : gpoly k m * mon w = ∑ u ∈ words k, (gam u).coeff m • mon (u * w) := by
    rw [gpoly, sum_mul]
    exact sum_congr rfl fun u _ => by rw [smul_mul_assoc, mon_mul]
  rw [h1, ← pair_mon v]
  have h2 : pair (mon v) (∑ u ∈ words k, (gam u).coeff m • mon (u * w)) =
      ∑ u ∈ words k, (gam u).coeff m * (if u * w = v then 1 else 0) := by
    rw [pair, map_sum]
    refine sum_congr rfl fun u _ => ?_
    have := pair_mon v (mon (u * w))
    rw [pair] at this
    rw [map_smul, this, coeff_mon, smul_eq_mul]
  rw [h2]
  rcases sfx_cases gam w v with ⟨h3, h4⟩ | ⟨u, rfl, h4⟩
  · rw [h3, coeff_zero]
    exact sum_eq_zero fun u _ => by rw [ite_eq_right (fun h => h4 u h.symm), mul_zero]
  · rw [h4, sum_eq_single u]
    · simp
    · intro b _ hb
      rw [ite_eq_right (fun h => hb (W.mul_right_cancel h)), mul_zero]
    · intro h
      exact absurd ((mem_words k u).2 (by rw [deg_mul] at hv; omega)) h

lemma pair_gpoly {k : ℕ} (m : ℕ) {φ : CD} (hφ : Hom k φ) : pair (gpoly k m) φ = (ev gam φ).coeff m := by
  have := pair_gpoly_mul (k := k) m W.one (φ := φ) hφ
  rwa [mon_one, mul_one, NN_one] at this

/-- `g_0^k = c^k`. -/
lemma gpoly_zero (k : ℕ) : gpoly k 0 = lc ^ k := by
  have h1 : ∀ w : W, (gam w).coeff 0 = eps w := by
    intro w
    induction w with
    | one => simp
    | c w ih =>
      rw [gam_c', actC_apply, coeff_tr, ite_eq_left (by omega), coeff_one_sub_X_mul_zero, ih]; rfl
    | d w ih => rw [gam_d, coeff_actD, ite_eq_right (by omega)]; rfl
  have h2 : ∀ k, ∃ w : W, w.deg = k ∧ lc ^ k = mon w ∧ ∀ u : W, u.deg = k → eps u = if u = w then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨W.one, rfl, by rw [pow_zero, mon_one], fun u hu => ?_⟩
      cases u <;> simp at hu ⊢
    | succ k ih =>
      obtain ⟨w, h3, h4, h5⟩ := ih
      refine ⟨c w, by simp [h3], by rw [pow_succ, h4, mon_c], fun u hu => ?_⟩
      cases u with
      | one => simp at hu
      | c u => rw [eps_c, h5 u (by simpa using hu)]; simp
      | d u => simp
  obtain ⟨w, h3, h4, h5⟩ := h2 k
  rw [gpoly, h4, sum_eq_single w]
  · rw [h1, h5 w h3]; simp
  · intro b hb hbw
    rw [h1, h5 b ((mem_words k b).1 hb), ite_eq_right hbw, zero_smul]
  · intro h; exact absurd ((mem_words k w).2 h3) h

end AugmentedChowSimplexMinimum
