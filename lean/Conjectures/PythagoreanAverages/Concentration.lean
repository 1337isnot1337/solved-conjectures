import Conjectures.PythagoreanAverages.Inequivalent

/-!
# Pythagorean averages: concentration of additive functions

A Turán–Kubilius estimate for weighted sums of the exponents of a ratio of two forms, and the
resulting concentration of `(ξ/γ)(A_{>M})` for equivalent phases `ξ`, `γ`.
-/

noncomputable section

namespace PythagoreanAverages

open Finset MeasureTheory
open scoped ComplexConjugate

/-- The model mean of an exponent. -/
def meanExp (q : Fin 3 → Quad) (e : Fin 4 → ℤ) (p : ℕ) : ℝ := ∑ j, freq q p j * (e j : ℝ)

/-- The centered and weighted exponent. -/
def centered (q : Fin 3 → Quad) (e : Fin 4 → ℤ) (u : ℕ → ℝ) (p : ℕ) (j : Fin 4) : ℝ :=
  u p * ((e j : ℝ) - meanExp q e p)

section

variable {q : Fin 3 → Quad} (hq : Function.Injective q) {e : Fin 4 → ℤ}
  (he : ∀ j, |e j| ≤ 1) (he0 : e 0 = 0) {u : ℕ → ℝ} (hu : ∀ p, |u p| ≤ 4) {p : ℕ}
  (hp : p.Prime) (hp7 : 7 ≤ p)

include he hp in
theorem abs_meanExp_le : |meanExp q e p| ≤ 1 := by
  rw [← sum_freq q hp.pos]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (freq_nonneg q p j)]
  exact mul_le_of_le_one_right (freq_nonneg q p j) (by exact_mod_cast he j)

include he hp hu in
theorem abs_centered_le (j : Fin 4) : |centered q e u p j| ≤ 8 := by
  have h1 := abs_meanExp_le (q := q) he hp
  have h2 : |(e j : ℝ)| ≤ 1 := by exact_mod_cast he j
  rw [centered, abs_mul]
  have h3 : |(e j : ℝ) - meanExp q e p| ≤ 2 := (abs_sub _ _).trans (by linarith)
  calc _ ≤ 4 * 2 := mul_le_mul (hu p) h3 (abs_nonneg _) (by norm_num)
    _ = 8 := by norm_num

include hp in
theorem resAvg_centered : resAvg p (fun x => centered q e u p (label q p x)) = 0 := by
  rw [resAvg_label]
  have h : ∑ j, freq q p j * centered q e u p j =
      u p * (meanExp q e p - (∑ j, freq q p j) * meanExp q e p) := by
    rw [mul_sub, sum_mul, meanExp, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [centered, meanExp]; ring
  rw [h, sum_freq q hp.pos]; ring

include hq he he0 hp hp7 in
theorem resAvg_centered_sq :
    resAvg p (fun x => centered q e u p (label q p x) ^ 2) ≤ 12 * (u p ^ 2 / p) := by
  rw [resAvg_label q p fun j => centered q e u p j ^ 2]
  have hs := sum_freq q hp.pos
  have h : ∑ j, freq q p j * centered q e u p j ^ 2 =
      u p ^ 2 * (∑ j, freq q p j * (e j : ℝ) ^ 2 - meanExp q e p ^ 2) := by
    have h1 : ∑ j, freq q p j * centered q e u p j ^ 2 = u p ^ 2 *
        (∑ j, freq q p j * (e j : ℝ) ^ 2 - 2 * meanExp q e p * (∑ j, freq q p j * (e j : ℝ)) +
          (∑ j, freq q p j) * meanExp q e p ^ 2) := by
      rw [mul_sum (a := 2 * meanExp q e p), sum_mul, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun j _ => by rw [centered]; ring
    rw [h1, hs]; change _ * (_ - 2 * meanExp q e p * meanExp q e p + _) = _; ring
  rw [h]
  have h2 : ∑ j, freq q p j * (e j : ℝ) ^ 2 ≤ nz q p := by
    have h3 : nz q p = ∑ j : Fin 3, freq q p j.succ := by
      rw [nz, ← hs, Fin.sum_univ_succ]; ring
    rw [h3, Fin.sum_univ_succ, he0]
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add]
    refine sum_le_sum fun j _ => mul_le_of_le_one_right (freq_nonneg q p _) ?_
    rw [← sq_abs, ← one_pow 2]
    exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast he _) 2
  calc _ ≤ u p ^ 2 * (12 / p) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        linarith [nz_le hq hp hp7, sq_nonneg (meanExp q e p)]
    _ = _ := by ring

include hp he hu in
theorem resAvg_abs_centered : resAvg p (fun x => |centered q e u p (label q p x)|) ≤ 8 := by
  rw [resAvg_label q p fun j => |centered q e u p j|]
  calc _ ≤ ∑ j, freq q p j * 8 := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (abs_centered_le he hu hp j) (freq_nonneg q p j)
    _ = 8 := by rw [← sum_mul, sum_freq q hp.pos, one_mul]

include hq he he0 hu in
/-- **The Turán–Kubilius estimate** for the exponents in the sieving range. -/
theorem variance_le {M Y N : ℕ} (hM : 7 ≤ M) (hY : Y ^ 2 ≤ N) :
    ∑ x ∈ box N, (∑ p ∈ primesIn M Y, centered q e u p (label q p x)) ^ 2 ≤
      48 * (N : ℝ) ^ 2 * ∑ p ∈ primesIn M Y, u p ^ 2 / p + 192 * (Y : ℝ) ^ 4 * N := by
  classical
  set S := primesIn M Y
  have hS : ∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p ≤ Y := fun p hp => by
    have := mem_primesIn.mp hp; exact ⟨this.1, by omega, this.2.2⟩
  have hYN : Y ≤ N := (Nat.le_self_pow (by norm_num) Y).trans hY
  have hpair : ∀ p ∈ S, ∀ p' ∈ S,
      ∑ x ∈ box N, centered q e u p (label q p x) * centered q e u p' (label q p' x) ≤
        (if p = p' then 48 * (N : ℝ) ^ 2 * (u p ^ 2 / p) else 0) + 192 * (Y : ℝ) ^ 2 * N := by
    intro p hp p' hp'
    obtain ⟨h1, h2, h3⟩ := hS p hp
    obtain ⟨h1', h2', h3'⟩ := hS p' hp'
    split_ifs with h
    · subst h
      have hper : Per p fun x => centered q e u p (label q p x) ^ 2 :=
        per_label q p fun j => centered q e u p j ^ 2
      have h4 := box_sum_approx N p h1.pos (h3.trans hYN) hper
      have h5 : resAvg p (fun x => |centered q e u p (label q p x) ^ 2|) =
          resAvg p fun x => centered q e u p (label q p x) ^ 2 := by
        congr 1; funext x; exact abs_of_nonneg (sq_nonneg _)
      rw [h5] at h4
      have h6 := resAvg_centered_sq (u := u) hq he he0 h1 h2
      have h7 : 0 ≤ resAvg p fun x => centered q e u p (label q p x) ^ 2 :=
        resAvg_nonneg p fun x => sq_nonneg _
      have h8 := (abs_le.mp h4).2
      have h9 : 3 * (p : ℝ) * N * (resAvg p fun x => centered q e u p (label q p x) ^ 2) ≤
          3 * (N : ℝ) ^ 2 * resAvg p fun x => centered q e u p (label q p x) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ h7
        have : (p : ℝ) ≤ N := by exact_mod_cast h3.trans hYN
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have h10 : 0 ≤ 192 * (Y : ℝ) ^ 2 * N := by positivity
      simp only [← sq]
      nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg (N : ℝ))]
    · have h4 := box_prod_approx N {p, p'} (by
        intro r hr; rcases mem_insert.mp hr with rfl | hr
        · exact h1
        · rw [mem_singleton.mp hr]; exact h1') (by
        rw [prod_pair h]; calc p * p' ≤ Y * Y := Nat.mul_le_mul h3 h3'
          _ = Y ^ 2 := (sq Y).symm
          _ ≤ N := hY) (fun r x => centered q e u r (label q r x))
        fun r _ => per_label q r (centered q e u r)
      simp only [prod_pair h] at h4
      rw [resAvg_centered h1, zero_mul, mul_zero, sub_zero] at h4
      have h5 := resAvg_abs_centered (q := q) he hu h1
      have h5' := resAvg_abs_centered (q := q) he hu h1'
      have h6 : 0 ≤ resAvg p' fun x => |centered q e u p' (label q p' x)| :=
        resAvg_nonneg _ fun _ => abs_nonneg _
      rw [zero_add]
      refine ((le_abs_self _).trans h4).trans ?_
      have h7 : ((p * p' : ℕ) : ℝ) ≤ (Y : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast Nat.mul_le_mul h3 h3'
      calc _ ≤ 3 * (Y : ℝ) ^ 2 * N * (8 * 8) := by
            refine mul_le_mul (by gcongr) (mul_le_mul h5 h5' h6 (by norm_num))
              (mul_nonneg (resAvg_nonneg _ fun _ => abs_nonneg _) h6) (by positivity)
        _ = _ := by ring
  have hcard : (S.card : ℝ) ≤ Y := by
    have : S ⊆ Icc 1 Y := fun p hp => mem_Icc.mpr ⟨(hS p hp).1.pos, (hS p hp).2.2⟩
    have := card_le_card this
    rw [Nat.card_Icc] at this
    exact_mod_cast this
  calc _ = ∑ p ∈ S, ∑ p' ∈ S, ∑ x ∈ box N,
        centered q e u p (label q p x) * centered q e u p' (label q p' x) := by
        simp only [sq, sum_mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun p _ => sum_comm
    _ ≤ ∑ p ∈ S, ∑ p' ∈ S, ((if p = p' then 48 * (N : ℝ) ^ 2 * (u p ^ 2 / p) else 0) +
          192 * (Y : ℝ) ^ 2 * N) := sum_le_sum fun p hp => sum_le_sum fun p' hp' => hpair p hp p' hp'
    _ = 48 * (N : ℝ) ^ 2 * ∑ p ∈ S, u p ^ 2 / p + (S.card : ℝ) ^ 2 * (192 * (Y : ℝ) ^ 2 * N) := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
        rw [mul_sum]
        congr 1
        · refine sum_congr rfl fun p hp => ?_
          rw [sum_ite_eq, ite_eq_left hp]
        · ring
    _ ≤ _ := by
        have h1 : (S.card : ℝ) ^ 2 ≤ (Y : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
        have h2 : (S.card : ℝ) ^ 2 * (192 * (Y : ℝ) ^ 2 * N) ≤
            (Y : ℝ) ^ 2 * (192 * (Y : ℝ) ^ 2 * N) := by gcongr
        calc _ ≤ _ := add_le_add le_rfl h2
          _ = _ := by ring

end

theorem norm_exp_sub_exp_le (a b : ℝ) :
    ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ ≤ |a - b| := by
  have h : Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) =
      Complex.exp (b * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (Real.norm_eq_abs _)

/-- The value of a phase quotient at a product of primes, in terms of angles. -/
theorem phase_prod_ang (ξ γ : Phase) (T : Finset ℕ) (v : ℕ → ℤ) :
    ((ξ / γ) (∏ p ∈ T, pr p ^ v p) : ℂ) =
      Complex.exp (((∑ p ∈ T, ang ξ γ p * v p : ℝ) : ℂ) * Complex.I) := by
  rw [map_prod, coe_circle_prod, Complex.ofReal_sum, sum_mul, Complex.exp_sum]
  refine prod_congr rfl fun p _ => ?_
  rw [map_zpow, Circle.coe_zpow, ← exp_ang, ← Complex.exp_int_mul]
  congr 1; push_cast; ring

/-- The contribution of the large primes. -/
theorem large_part_le (q : Fin 3 → Quad) {c : ℕ} (hc : ∀ j, (q j).slope ≤ c) (j : Fin 3)
    {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) {N : ℕ} {l : ℝ} (hl0 : 0 ≤ l)
    (hl : ∀ a, 0 < a → a ≤ 2 * N ^ 2 → ∑ p ∈ T, (a.factorization p : ℝ) ≤ l) (u : ℕ → ℝ) :
    ∑ x ∈ tri c N, (∑ p ∈ T, u p * valDiff q j x p) ^ 2 ≤
      640 * l ^ 2 * (N : ℝ) ^ 2 * ∑ p ∈ T, u p ^ 2 / p := by
  have h1 : ∀ x ∈ tri c N, ∀ p, |(valDiff q j x p : ℝ)| ≤
      (((q j).val x.1 x.2).factorization p : ℝ) + ((q 2).val x.1 x.2).factorization p := by
    intro x _ p
    have : |valDiff q j x p| ≤ ((q j).val x.1 x.2).factorization p +
        ((q 2).val x.1 x.2).factorization p := by unfold valDiff; rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  have h2 : ∀ x ∈ tri c N, ∀ i, ∑ p ∈ T, (((q i).val x.1 x.2).factorization p : ℝ) ≤ l := by
    intro x hx i
    have hx' := mem_tri.mp hx
    exact hl _ ((q i).val_pos (hc i) hx'.2 hx'.1.2.1) ((q i).val_le hx'.1.1.2 hx'.1.2.2)
  have h3 : ∀ x ∈ tri c N, ∑ p ∈ T, |(valDiff q j x p : ℝ)| ≤ 2 * l := by
    intro x hx
    refine (sum_le_sum fun p _ => h1 x hx p).trans ?_
    rw [sum_add_distrib]; linarith [h2 x hx j, h2 x hx 2]
  have h4 : ∀ x ∈ tri c N, (∑ p ∈ T, u p * valDiff q j x p) ^ 2 ≤
      2 * l * ∑ p ∈ T, u p ^ 2 * |(valDiff q j x p : ℝ)| := by
    intro x hx
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul T (f := fun p => |(valDiff q j x p : ℝ)|)
      (g := fun p => u p ^ 2 * |(valDiff q j x p : ℝ)|) (fun _ _ => abs_nonneg _)
      (fun _ _ => by positivity) fun p _ => ?_).trans ?_
    · rw [mul_pow, ← sq_abs (valDiff q j x p : ℝ)]; exact le_of_eq (by ring)
    · exact mul_le_mul_of_nonneg_right (h3 x hx) (sum_nonneg fun _ _ => by positivity)
  have h5 : ∀ p ∈ T, ∑ x ∈ tri c N, |(valDiff q j x p : ℝ)| ≤ 2 * l * (160 * (N : ℝ) ^ 2 / p) := by
    intro p hp
    have h6 : ∀ x ∈ tri c N, |(valDiff q j x p : ℝ)| ≤
        2 * l * if p ∣ (q j).val x.1 x.2 ∨ p ∣ (q 2).val x.1 x.2 then 1 else 0 := by
      intro x hx
      split_ifs with h
      · rw [mul_one]
        exact (single_le_sum (f := fun p => |(valDiff q j x p : ℝ)|) (fun _ _ => abs_nonneg _)
          hp).trans (h3 x hx)
      · have h7 := not_or.mp h
        rw [valDiff, Nat.factorization_eq_zero_of_not_dvd h7.1,
          Nat.factorization_eq_zero_of_not_dvd h7.2]
        simp
    refine (sum_le_sum h6).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h7 := cnt_or_le (tri c N) (fun x => p ∣ (q j).val x.1 x.2) fun x => p ∣ (q 2).val x.1 x.2
    have h8 := cnt_dvd_tri_le (q j) (hc j) (hT p hp) (N := N)
    have h9 := cnt_dvd_tri_le (q 2) (hc 2) (hT p hp) (N := N)
    rw [sum_boole]
    change cnt (tri c N) _ ≤ _
    refine h7.trans ((add_le_add h8 h9).trans (le_of_eq ?_))
    ring
  calc _ ≤ ∑ x ∈ tri c N, 2 * l * ∑ p ∈ T, u p ^ 2 * |(valDiff q j x p : ℝ)| := sum_le_sum h4
    _ = 2 * l * ∑ p ∈ T, u p ^ 2 * ∑ x ∈ tri c N, |(valDiff q j x p : ℝ)| := by
        rw [← mul_sum, sum_comm]
        congr 1; exact sum_congr rfl fun p _ => by rw [mul_sum]
    _ ≤ 2 * l * ∑ p ∈ T, u p ^ 2 * (2 * l * (160 * (N : ℝ) ^ 2 / p)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp =>
          mul_le_mul_of_nonneg_left (h5 p hp) (sq_nonneg _)) (by positivity)
    _ = _ := by
        rw [mul_sum, mul_sum]; exact sum_congr rfl fun p _ => by ring

/-- **Concentration of a phase quotient** at the part of a ratio composed of the primes above `M`:
a mean square bound for the distance to a value that does not depend on the point. -/
theorem phase_concentration {q : Fin 3 → Quad} (hq : Function.Injective q) {c : ℕ}
    (hc : ∀ j, (q j).slope ≤ c) (j : Fin 3) {e : Fin 4 → ℤ}
    (he : ∀ l, e l = (if l = j.succ then 1 else 0) - if l = (2 : Fin 3).succ then 1 else 0)
    {M Y X N : ℕ} (hM : 7 ≤ M) (hMY : M ≤ Y) (hYX : Y ≤ X) (hY : Y ^ 2 ≤ N) {l : ℝ} (hl0 : 0 ≤ l)
    (hl : ∀ a, 0 < a → a ≤ 2 * N ^ 2 → ∑ p ∈ primesIn Y X, (a.factorization p : ℝ) ≤ l)
    (ξ γ : Phase) : ∃ z : ℂ, ∑ x ∈ tri c N,
      ‖((ξ / γ) (ratPart ((q j).val x.1 x.2) ((q 2).val x.1 x.2) (primesIn M X)) : ℂ) - z‖ ^ 2 ≤
      52 * (N : ℝ) ^ 2 / M + 384 * (Y : ℝ) ^ 4 * N +
        (384 + 5120 * l ^ 2) * (N : ℝ) ^ 2 * ∑ p ∈ primesIn M X, sqTerm ξ γ p := by
  classical
  have he1 : ∀ i, |e i| ≤ 1 := fun i => by
    rw [he]; split_ifs <;> simp
  have he0 : e 0 = 0 := by
    rw [he, ite_eq_right (Fin.succ_ne_zero _).symm, ite_eq_right (Fin.succ_ne_zero _).symm, sub_zero]
  set u := ang ξ γ with hu
  have hu4 : ∀ p, |u p| ≤ 4 := abs_ang_le ξ γ
  set S := primesIn M Y
  set T := primesIn Y X
  set m : ℝ := ∑ p ∈ S, u p * meanExp q e p
  refine ⟨Complex.exp (m * Complex.I), ?_⟩
  set a : ℕ × ℕ → ℝ := fun x => ∑ p ∈ S, centered q e u p (label q p x)
  set b : ℕ × ℕ → ℝ := fun x => ∑ p ∈ T, u p * valDiff q j x p
  have hpt : ∀ x ∈ tri c N,
      ‖((ξ / γ) (ratPart ((q j).val x.1 x.2) ((q 2).val x.1 x.2) (primesIn M X)) : ℂ) -
        Complex.exp (m * Complex.I)‖ ^ 2 ≤
      4 * (if SieveBad q M Y x then 1 else 0) + (2 * a x ^ 2 + 2 * b x ^ 2) := by
    intro x hx
    split_ifs with hbad
    · have h1 : ‖((ξ / γ) (ratPart ((q j).val x.1 x.2) ((q 2).val x.1 x.2) (primesIn M X)) : ℂ) -
          Complex.exp (m * Complex.I)‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_phase, Complex.norm_exp_ofReal_mul_I]; norm_num
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have : 0 ≤ 2 * a x ^ 2 + 2 * b x ^ 2 := by positivity
      linarith
    · rw [mul_zero, zero_add, ratPart_eq, phase_prod_ang, primesIn_split hMY hYX,
        sum_union (primesIn_disjoint _ _ _)]
      have h1 : ∑ p ∈ S, u p * (valDiff q j x p : ℝ) = a x + m := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun p hp => ?_
        have hp' := mem_primesIn.mp hp
        have hb : ¬ BadAt q p x := fun h => hbad ⟨p, hp, h⟩
        have h2 : valDiff q j x p = e (label q p x) := by
          rw [valDiff, factorization_eq_label hq hc hp'.1 (by omega) hx hb j,
            factorization_eq_label hq hc hp'.1 (by omega) hx hb 2, he]
          push_cast; rfl
        rw [h2, centered]; ring
      rw [h1]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_exp_sub_exp_le _ _) 2).trans ?_
      rw [sq_abs]
      have : a x + m + b x - m = a x + b x := by ring
      change (a x + m + b x - m) ^ 2 ≤ _
      rw [this]
      nlinarith [sq_nonneg (a x - b x)]
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_boole]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have h1 : (((tri c N).filter (SieveBad q M Y)).card : ℝ) ≤ 13 * (N : ℝ) ^ 2 / M :=
    (cnt_mono (tri_subset_box c N) fun _ _ h => h).trans (cnt_bad_le q hM hY)
  have h2 : ∑ x ∈ tri c N, a x ^ 2 ≤
      48 * (N : ℝ) ^ 2 * ∑ p ∈ S, u p ^ 2 / p + 192 * (Y : ℝ) ^ 4 * N :=
    (sum_le_sum_of_subset_of_nonneg (tri_subset_box c N) fun _ _ _ => sq_nonneg _).trans
      (variance_le hq he1 he0 hu4 hM hY)
  have h3 : ∑ x ∈ tri c N, b x ^ 2 ≤ 640 * l ^ 2 * (N : ℝ) ^ 2 * ∑ p ∈ T, u p ^ 2 / p :=
    large_part_le q hc j (fun p hp => (mem_primesIn.mp hp).1) hl0 hl u
  have h4 : ∀ T' : Finset ℕ, T' ⊆ primesIn M X →
      ∑ p ∈ T', u p ^ 2 / p ≤ 4 * ∑ p ∈ primesIn M X, sqTerm ξ γ p := by
    intro T' hT'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hT'
      fun p _ _ => sqTerm_nonneg ξ γ p) (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [sqTerm, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (ang_sq_le ξ γ p) (Nat.cast_nonneg p)
  have h5 := h4 S (by rw [primesIn_split hMY hYX]; exact subset_union_left)
  have h6 := h4 T (by rw [primesIn_split hMY hYX]; exact subset_union_right)
  set Z := ∑ p ∈ primesIn M X, sqTerm ξ γ p
  have h7 : 48 * (N : ℝ) ^ 2 * ∑ p ∈ S, u p ^ 2 / p ≤ 48 * (N : ℝ) ^ 2 * (4 * Z) := by gcongr
  have h8 : 640 * l ^ 2 * (N : ℝ) ^ 2 * ∑ p ∈ T, u p ^ 2 / p ≤
      640 * l ^ 2 * (N : ℝ) ^ 2 * (4 * Z) := by gcongr
  have h9 : 4 * (13 * (N : ℝ) ^ 2 / M) = 52 * (N : ℝ) ^ 2 / M := by ring
  have h10 : 2 * (48 * (N : ℝ) ^ 2 * (4 * Z)) + 2 * (640 * l ^ 2 * (N : ℝ) ^ 2 * (4 * Z)) =
      (384 + 5120 * l ^ 2) * (N : ℝ) ^ 2 * Z := by ring
  linarith

end PythagoreanAverages

end
