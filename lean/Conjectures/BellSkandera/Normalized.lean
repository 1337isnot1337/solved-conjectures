import Conjectures.BellSkandera.Dual
import Conjectures.BellSkandera.WindowCheck

/-!
# Bell–Skandera: normalized coefficients of an irreducible polynomial

For `f` with natural number coefficients, constant term `1` and only real zeros, of degree `d`,
the normalized coefficients `nb f j = a_j / C(d, j)` are log-concave (Newton). Together with
the arithmetic bounds of `arith_bounds` this gives the `Window` data at every rank
(`window_of_good`), and hence the shadow inequality at all ranks `2 ≤ p < d` when `f` is
irreducible of degree `d ≥ 4` (`shadow_of_irreducible`).
-/

namespace BellSkandera

open Polynomial Finset

/-! ### Log-concave sequences -/

section LogConcave

variable {b : ℕ → ℝ} {d : ℕ}

lemma lc_ratio (hpos : ∀ i ≤ d, 0 < b i) (hlc : ∀ i, i + 2 ≤ d → b i * b (i + 2) ≤ b (i + 1) ^ 2)
    {i : ℕ} : ∀ e, i + e + 1 ≤ d → b i * b (i + e + 1) ≤ b (i + 1) * b (i + e) := by
  intro e
  induction e with
  | zero => intro _; rw [add_zero, mul_comm]
  | succ e ih =>
    intro h
    have h1 := ih (by omega)
    have h2 := hlc (i + e) (by omega)
    have p0 := hpos (i + e) (by omega)
    have p1 := hpos (i + e + 1) (by omega)
    have p2 := hpos (i + e + 2) (by omega)
    have p3 := hpos i (by omega)
    rw [show i + (e + 1) + 1 = i + e + 2 by omega, show i + (e + 1) = i + e + 1 by omega]
    refine le_of_mul_le_mul_right ?_ (mul_pos p0 p1)
    calc b i * b (i + e + 2) * (b (i + e) * b (i + e + 1))
        = (b i * b (i + e + 1)) * (b (i + e) * b (i + e + 2)) := by ring
      _ ≤ (b (i + 1) * b (i + e)) * b (i + e + 1) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (mul_pos (hpos _ (by omega)) p0).le
      _ = _ := by ring

/-- All terms are bounded by the geometric sequence through `b p`, `b (p + 1)`. -/
lemma lc_tangent (hpos : ∀ i ≤ d, 0 < b i)
    (hlc : ∀ i, i + 2 ≤ d → b i * b (i + 2) ≤ b (i + 1) ^ 2) {p : ℕ} (hp : p + 1 ≤ d) {q : ℝ}
    (hq : b (p + 1) = q * b p) {i : ℕ} (hi : i ≤ d) : b i * q ^ p ≤ b p * q ^ i := by
  have hbp := hpos p (by omega)
  have hq0 : 0 < q := by
    have := hpos (p + 1) hp
    rw [hq] at this; exact pos_of_mul_pos_left this hbp.le
  rcases le_total p i with h | h
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    induction e with
    | zero => exact le_rfl
    | succ e ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := lc_ratio hpos hlc e (i := p) (by omega)
      rw [hq] at h2
      have h3 : b (p + e + 1) ≤ q * b (p + e) :=
        le_of_mul_le_mul_left (h2.trans (le_of_eq (by ring))) hbp
      calc b (p + (e + 1)) * q ^ p ≤ q * b (p + e) * q ^ p :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = q * (b (p + e) * q ^ p) := by ring
        _ ≤ q * (b p * q ^ (p + e)) := mul_le_mul_of_nonneg_left h1 hq0.le
        _ = _ := by rw [← add_assoc, pow_succ]; ring
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    -- downwards from `i + e` to `i`
    have down : ∀ e', e' ≤ e → b i * q ^ e' ≤ b (i + e') := by
      intro e'
      induction e' with
      | zero => intro _; simp
      | succ e' ih =>
        intro he'
        have h1 := ih (by omega)
        have h2 := lc_ratio hpos hlc (e - e') (i := i + e') (by omega)
        rw [show i + e' + (e - e') = i + e by omega, hq] at h2
        have h3 : q * b (i + e') ≤ b (i + e' + 1) :=
          le_of_mul_le_mul_right ((le_of_eq (by ring)).trans h2) hbp
        calc b i * q ^ (e' + 1) = q * (b i * q ^ e') := by ring
          _ ≤ q * b (i + e') := mul_le_mul_of_nonneg_left h1 hq0.le
          _ ≤ _ := h3
    have := mul_le_mul_of_nonneg_right (down e le_rfl) (pow_nonneg hq0.le i)
    calc b i * q ^ (i + e) = b i * q ^ e * q ^ i := by rw [pow_add]; ring
      _ ≤ _ := this

/-- Interior terms are at least a common lower bound for `b 1` and `b (d - 1)`. -/
lemma lc_interior (hpos : ∀ i ≤ d, 0 < b i)
    (hlc : ∀ i, i + 2 ≤ d → b i * b (i + 2) ≤ b (i + 1) ^ 2) {R : ℝ} (h1 : R ≤ b 1)
    (h2 : R ≤ b (d - 1)) {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 ≤ d) : R ≤ b j := by
  have hbj := hpos j (by omega)
  have hq : b (j + 1) = b (j + 1) / b j * b j := by field_simp
  set q := b (j + 1) / b j
  have hq0 : 0 < q := div_pos (hpos _ hj) hbj
  rcases le_total 1 q with h | h
  · refine h1.trans ?_
    have h3 := lc_tangent hpos hlc hj hq (i := 1) (by omega)
    have h4 : q ^ 1 ≤ q ^ j := pow_le_pow_right₀ h hj1
    refine le_of_mul_le_mul_right (h3.trans ?_) (pow_pos hq0 j)
    exact mul_le_mul_of_nonneg_left h4 hbj.le
  · refine h2.trans ?_
    have h3 := lc_tangent hpos hlc hj hq (i := d - 1) (by omega)
    have h4 : q ^ (d - 1) ≤ q ^ j := pow_le_pow_of_le_one hq0.le h (by omega)
    refine le_of_mul_le_mul_right (h3.trans ?_) (pow_pos hq0 j)
    exact mul_le_mul_of_nonneg_left h4 hbj.le

end LogConcave

/-! ### Normalized coefficients -/

/-- The normalized coefficient `a_j / C(d, j)`. -/
noncomputable def nb (f : ℕ[X]) (j : ℕ) : ℝ := f.coeff j / f.natDegree.choose j

lemma nb_mul {f : ℕ[X]} {j : ℕ} (hj : j ≤ f.natDegree) :
    (f.coeff j : ℝ) = nb f j * f.natDegree.choose j := by
  have : (0 : ℝ) < f.natDegree.choose j := by exact_mod_cast Nat.choose_pos hj
  unfold nb; field_simp

lemma nb_pos {f : ℕ[X]} (hf : Good f) {j : ℕ} (hj : j ≤ f.natDegree) : 0 < nb f j := by
  have h1 : (0 : ℝ) < f.natDegree.choose j := by exact_mod_cast Nat.choose_pos hj
  have h2 : (0 : ℝ) < f.coeff j := by
    exact_mod_cast coeff_pos_of_real_zeros f hf.coeff_zero hf.real j hj
  exact div_pos h2 h1

/-- Newton's inequalities in normalized form. -/
lemma nb_logConcave {f : ℕ[X]} (hf : Good f) (i : ℕ) (hi : i + 2 ≤ f.natDegree) :
    nb f i * nb f (i + 2) ≤ nb f (i + 1) ^ 2 := by
  have hN := newton_nat f hf.real (coeff_pos_of_real_zeros f hf.coeff_zero hf.real) (j := i + 1)
    (by omega) (by omega)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hi
  have c1 := Nat.choose_succ_right_eq f.natDegree i
  have c2 := Nat.choose_succ_right_eq f.natDegree (i + 1)
  rw [show f.natDegree - i = e + 2 by omega] at c1
  rw [show f.natDegree - (i + 1) = e + 1 by omega] at c2
  rw [show f.natDegree - (i + 1) = e + 1 by omega, show i + 1 - 1 = i by omega,
    show i + 1 + 1 = i + 2 by omega] at hN
  have p0 : (0 : ℝ) < f.natDegree.choose i := by exact_mod_cast Nat.choose_pos (by omega)
  have p1 : (0 : ℝ) < f.natDegree.choose (i + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have p2 : (0 : ℝ) < f.natDegree.choose (i + 2) := by exact_mod_cast Nat.choose_pos hi
  have c1' : (f.natDegree.choose (i + 1) : ℝ) * (i + 1) = f.natDegree.choose i * (e + 2) := by
    exact_mod_cast c1
  have c2' : (f.natDegree.choose (i + 2) : ℝ) * (i + 1 + 1) =
      f.natDegree.choose (i + 1) * (e + 1) := by exact_mod_cast c2
  have hN' : (f.coeff i : ℝ) * f.coeff (i + 2) * ((i + 2) * (e + 1 + 1)) ≤
      f.coeff (i + 1) ^ 2 * ((i + 1) * (e + 1)) := by exact_mod_cast hN
  unfold nb
  set C0 : ℝ := ((f.natDegree.choose i : ℕ) : ℝ)
  set C1 : ℝ := ((f.natDegree.choose (i + 1) : ℕ) : ℝ)
  set C2 : ℝ := ((f.natDegree.choose (i + 2) : ℕ) : ℝ)
  set x : ℝ := ((f.coeff i : ℕ) : ℝ)
  set y : ℝ := ((f.coeff (i + 1) : ℕ) : ℝ)
  set z : ℝ := ((f.coeff (i + 2) : ℕ) : ℝ)
  rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpos : (0 : ℝ) < (i + 1) * (e + 1) := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  have e1 : C0 * C2 * ((i + 2) * (e + 2)) = C1 ^ 2 * ((i + 1) * (e + 1)) := by
    linear_combination (C0 * (e + 2)) * c2' - (C1 * (e + 1)) * c1'
  have h := mul_le_mul_of_nonneg_left hN' (mul_pos p0 p2).le
  calc x * z * C1 ^ 2 * ((i + 1) * (e + 1)) = C0 * C2 * (x * z * ((i + 2) * (e + 1 + 1))) := by
        linear_combination (-(x * z)) * e1
    _ ≤ _ := h
    _ = _ := by ring

/-- `f(1)` as a sum over normalized coefficients. -/
lemma eval_one_eq_sum (f : ℕ[X]) :
    aeval (1 : ℝ) f = ∑ i ∈ range (f.natDegree + 1), nb f i * f.natDegree.choose i := by
  rw [aeval_eq_sum_range]
  refine sum_congr rfl fun i hi => ?_
  rw [one_pow, nsmul_eq_mul, mul_one, nb_mul (Nat.lt_succ_iff.1 (mem_range.1 hi))]

/-- The window data at rank `p`. -/
theorem window_of_good {f : ℕ[X]} (hf : Good f) {p k : ℕ} (hk : 1 ≤ k) (hd : f.natDegree = p + k)
    (h1 : 87 * f.natDegree ≤ 50 * f.coeff 1)
    (hF : (1159 / 500 : ℝ) ^ f.natDegree ≤ aeval (1 : ℝ) f) :
    Window p k (f.coeff p) (f.coeff (p + 1)) (nb f p) (nb f (p + 1) / nb f p) := by
  have hpos : ∀ i ≤ f.natDegree, 0 < nb f i := fun i hi => nb_pos hf hi
  have hlc := nb_logConcave hf
  have hbp := hpos p (by omega)
  have hbp1 := hpos (p + 1) (by omega)
  have hq : nb f (p + 1) = nb f (p + 1) / nb f p * nb f p := by field_simp
  set q := nb f (p + 1) / nb f p
  have hq0 : 0 < q := div_pos hbp1 hbp
  have tan := fun i hi => lc_tangent hpos hlc (p := p) (by omega) hq (i := i) hi
  refine ⟨?_, ?_, hbp, hq0, ?_, ?_, ?_⟩
  · rw [nb_mul (show p ≤ f.natDegree by omega), hd]
  · rw [nb_mul (show p + 1 ≤ f.natDegree by omega), nb_mul (show p ≤ f.natDegree by omega), hq]
    have c := Nat.choose_succ_right_eq f.natDegree p
    rw [show f.natDegree - p = k by omega] at c
    have c' : (f.natDegree.choose (p + 1) : ℝ) * (p + 1) = f.natDegree.choose p * k := by
      exact_mod_cast c
    linear_combination (q * nb f p) * c'
  · have := tan 0 (by omega)
    have h0 : nb f 0 = 1 := by simp [nb, hf.coeff_zero]
    simpa [h0] using this
  · have h := tan 1 (by omega)
    have hd0 : (0 : ℝ) < f.natDegree := by
      have : 0 < f.natDegree := by omega
      exact_mod_cast this
    have hb1 : 87 / 50 ≤ nb f 1 := by
      unfold nb
      rw [Nat.choose_one_right, div_le_div_iff₀ (by norm_num) hd0]
      have : (87 * f.natDegree : ℝ) ≤ 50 * f.coeff 1 := by exact_mod_cast h1
      linarith
    rw [pow_one] at h
    exact (mul_le_mul_of_nonneg_right hb1 (by positivity)).trans h
  · rw [← hd]
    refine (mul_le_mul_of_nonneg_right hF (by positivity)).trans ?_
    rw [eval_one_eq_sum, sum_mul, add_comm (1 : ℝ) q, add_pow, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h := tan i (Nat.lt_succ_iff.1 (mem_range.1 hi))
    calc nb f i * f.natDegree.choose i * q ^ p = nb f i * q ^ p * f.natDegree.choose i := by ring
      _ ≤ nb f p * q ^ i * f.natDegree.choose i := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by rw [one_pow]; ring

/-- Small ratios for `k ≥ 2`, by rounding a fractional simplex. -/
lemma window_small {p k m n : ℕ} {B q : ℝ} (w : Window p k m n B q) (hp : 2 ≤ p) (hk : 2 ≤ k)
    (hb : 87 / 50 ≤ q * B) (hq : q ≤ 839 / 1000) : minShadow (p + 1) n ≤ m := by
  have h := rounding (N := p + k) hp (by omega) n
  have hU : (0 : ℝ) < (p + k).choose p := by exact_mod_cast Nat.choose_pos (by omega)
  have hV : (0 : ℝ) < (p + k).choose (p + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have c := Nat.choose_succ_right_eq (p + k) p
  rw [Nat.add_sub_cancel_left] at c
  have c' : ((p + k).choose (p + 1) : ℝ) * (p + 1) = (p + k).choose p * k := by exact_mod_cast c
  have h' : 3 * ((p + k).choose (p + 1) : ℝ) * minShadow (p + 1) n ≤
      3 * n * (p + k).choose p + (p + k).choose p * (p + k).choose (p + 1) := by exact_mod_cast h
  have hm := w.hm
  have hn := w.hn
  have hq0 := w.hq
  have hB0 := w.hB
  set U : ℝ := (((p + k).choose p : ℕ) : ℝ)
  set V : ℝ := (((p + k).choose (p + 1) : ℕ) : ℝ)
  have hnV : (n : ℝ) = q * B * V := by
    have hp1 : (0 : ℝ) < p + 1 := by positivity
    refine mul_left_cancel₀ hp1.ne' ?_
    rw [hn, hm]; linear_combination (-(q * B)) * c'
  have hgap : 3 * (q * B) + 1 ≤ 3 * B := by nlinarith
  have h2 : 3 * V * (minShadow (p + 1) n : ℝ) ≤ 3 * V * m := by
    refine h'.trans ?_
    rw [hnV, hm]
    calc 3 * (q * B * V) * U + U * V = (3 * (q * B) + 1) * (U * V) := by ring
      _ ≤ 3 * B * (U * V) := mul_le_mul_of_nonneg_right hgap (by positivity)
      _ = _ := by ring
  exact_mod_cast le_of_mul_le_mul_left h2 (by positivity)

/-- **The shadow inequalities at the ranks `2 ≤ p < d`** for an irreducible polynomial of degree
`d ≥ 4`. -/
theorem shadow_of_irreducible {f : ℕ[X]} (hf : Good f) (hirr : Irreducible (toZ f))
    (hd : 4 ≤ f.natDegree) {p : ℕ} (hp : 2 ≤ p) (hpd : p + 1 ≤ f.natDegree) :
    minShadow (p + 1) (f.coeff (p + 1)) ≤ f.coeff p := by
  obtain ⟨h1, h2, h3⟩ := arith_bounds hf hirr hd
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show p ≤ f.natDegree by omega)
  have hk1 : 1 ≤ k := by omega
  have w := window_of_good hf hk1 hk h1 h3
  have hq : nb f (p + 1) = nb f (p + 1) / nb f p * nb f p := by
    have := w.hB; field_simp
  set q := nb f (p + 1) / nb f p
  rcases Nat.eq_or_lt_of_le hk1 with hk1' | hk2
  · subst hk1'
    rcases le_total q 1 with hq1 | hq1
    · refine (minShadow_le_mul p _).trans ?_
      have := w.hn
      have h5 : ((p + 1 : ℝ)) * f.coeff (p + 1) ≤ f.coeff p := by
        rw [this]
        have h6 := mul_le_mul_of_nonneg_right hq1 (Nat.cast_nonneg (α := ℝ) (f.coeff p))
        push_cast; linarith
      exact_mod_cast h5
    · by_cases h9 : p ≤ 9
      · exact window_terminal w (by omega) h9 hq1
      · exact window_large w hp le_rfl (by linarith) fun _ => ⟨hq1, by omega⟩
  · rcases le_total q (839 / 1000) with hq1 | hq1
    · refine window_small w hp hk2 ?_ hq1
      rw [← hq]
      have hd0 : (0 : ℝ) < f.natDegree := by
        have : 0 < f.natDegree := by omega
        exact_mod_cast this
      refine lc_interior (d := f.natDegree) (fun i hi => nb_pos hf hi) (nb_logConcave hf) ?_ ?_
        (by omega) (by omega)
      · unfold nb
        rw [Nat.choose_one_right, div_le_div_iff₀ (by norm_num) hd0]
        have : (87 * f.natDegree : ℝ) ≤ 50 * f.coeff 1 := by exact_mod_cast h1
        linarith
      · unfold nb
        rw [Nat.choose_symm_of_eq_add (show f.natDegree = f.natDegree - 1 + 1 by omega),
          Nat.choose_one_right, div_le_div_iff₀ (by norm_num) hd0]
        have : (87 * f.natDegree : ℝ) ≤ 50 * f.coeff (f.natDegree - 1) := by exact_mod_cast h2
        linarith
    · exact window_large w hp hk1 hq1 fun h => absurd h (by omega)

end BellSkandera
