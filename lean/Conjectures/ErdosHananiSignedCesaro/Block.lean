import Conjectures.ErdosHananiSignedCesaro.BlockNumbers
import Mathlib.Algebra.Order.Round

/-!
# The block lemma (§§3–4)

For `D ≥ 10` there are arbitrarily large even `M` and nonzero integers `c₀, …, c_{M+1}` of size at
most `32 M / D` with total zero, with `∑_{j<M} ‖j c_j / M‖ ≤ 1 / D` and with every
`x_k = M⁻¹ ∑_{j<k} (k - j) c_j`, `k ≤ M`, at most `56 / D` (`block_lemma`).
-/

namespace ErdosHananiSignedCesaro

open Finset

/-- A nonzero integer in a residue class within one modulus of a target. -/
lemma exists_near (τ : ℝ) (b c0 : ℤ) (hb : 0 < b) :
    ∃ c : ℤ, c ≠ 0 ∧ b ∣ c - c0 ∧ |(c : ℝ) - τ| ≤ b := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  set m := round ((τ - c0) / b) with hm
  have h1 : |((c0 + b * m : ℤ) : ℝ) - τ| ≤ (b : ℝ) / 2 := by
    have h2 := abs_sub_round ((τ - c0) / b)
    rw [← hm] at h2
    have e : ((c0 + b * m : ℤ) : ℝ) - τ = -((b : ℝ) * ((τ - c0) / b - m)) := by
      push_cast; field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hbR]
    have := mul_le_mul_of_nonneg_left h2 hbR.le
    linarith
  by_cases h0 : c0 + b * m = 0
  · rw [h0, Int.cast_zero, zero_sub, abs_neg] at h1
    have h2 := abs_le.mp h1
    rcases le_total 0 τ with hτ | hτ
    · refine ⟨b, hb.ne', ⟨m + 1, by linear_combination -h0⟩, ?_⟩
      rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
    · refine ⟨-b, by omega, ⟨m - 1, by linear_combination -h0⟩, ?_⟩
      rw [abs_le]; push_cast; constructor <;> linarith [h2.1, h2.2]
  · exact ⟨c0 + b * m, h0, ⟨m, by ring⟩, by linarith⟩

open Classical in
/-- A chosen nonzero integer in the class of `c0` mod `b` within `b` of `τ`. -/
noncomputable def near (τ : ℝ) (b c0 : ℤ) : ℤ :=
  if h : ∃ c : ℤ, c ≠ 0 ∧ b ∣ c - c0 ∧ |(c : ℝ) - τ| ≤ b then h.choose else 0

lemma near_spec (τ : ℝ) (b c0 : ℤ) (hb : 0 < b) :
    near τ b c0 ≠ 0 ∧ b ∣ near τ b c0 - c0 ∧ |(near τ b c0 : ℝ) - τ| ≤ b := by
  have h := exists_near τ b c0 hb
  simp only [near, dite_eq_left h]
  exact h.choose_spec

/-! ### The running sums -/

/-- `v_k = M⁻¹ ∑_{j<k} c_j`. -/
noncomputable def vsum (M : ℕ) (c : ℕ → ℤ) (k : ℕ) : ℝ := (∑ j ∈ range k, (c j : ℝ)) / M

/-- `x_k = M⁻¹ ∑_{j<k} (k - j) c_j`. -/
noncomputable def xsum (M : ℕ) (c : ℕ → ℤ) (k : ℕ) : ℝ :=
  (∑ j ∈ range k, ((k : ℝ) - j) * c j) / M

lemma vsum_succ (M : ℕ) (c : ℕ → ℤ) (k : ℕ) : vsum M c (k + 1) = vsum M c k + c k / M := by
  rw [vsum, vsum, sum_range_succ, add_div]

lemma xsum_succ (M : ℕ) (c : ℕ → ℤ) (k : ℕ) :
    xsum M c (k + 1) = xsum M c k + vsum M c (k + 1) := by
  rw [xsum, xsum, vsum, ← add_div]
  congr 1
  rw [sum_range_succ, sum_range_succ, ← add_assoc, ← sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun j _ => by push_cast; ring
  · push_cast; ring

/-- `x_{k+t}` from the state at `k`. -/
lemma xsum_add (M : ℕ) (c : ℕ → ℤ) (k t : ℕ) :
    xsum M c (k + t) = xsum M c k + t * vsum M c k
      + (∑ l ∈ Ico k (k + t), (((k + t : ℕ) : ℝ) - l) * c l) / M := by
  unfold xsum vsum
  rw [← mul_div_assoc, ← add_div, ← add_div, mul_sum, ← sum_add_distrib,
    ← sum_range_add_sum_Ico _ (Nat.le_add_right k t)]
  congr 2
  exact sum_congr rfl fun j _ => by push_cast; ring

/-! ### The greedy choice -/

section Greedy

variable (D M : ℕ)

/-- The first site selected or set aside after the pair containing `i`. -/
noncomputable def nextk (i : ℕ) : ℕ := by
  classical
  exact if Aside D M (2 * (i / 2) + 2) then 2 * (i / 2) + 2 else sel D M (i / 2 + 1)

/-- The sum of the inputs of the unselected sites between `i` and `nextk i`. -/
noncomputable def Ysum (i : ℕ) : ℝ :=
  (∑ l ∈ Ioo i (nextk D M i), (((nextk D M i : ℕ) : ℝ) - l) * qsite D M l) / M

/-- The value chosen at a selected site. -/
noncomputable def cSel (c : ℕ → ℤ) (i : ℕ) : ℤ :=
  near (-(M : ℝ) * (vsum M c i + (xsum M c i + Ysum D M i) / ((nextk D M i - i : ℕ) : ℝ)))
    (qsite D M i) 0

/-- The predicted numerator `A` at the center `z`. -/
noncomputable def Anum (c : ℕ → ℤ) (l z : ℕ) : ℤ :=
  (z / Nat.gcd z M : ℕ) * ∑ i ∈ range l, c i
    - (M / Nat.gcd z M : ℕ) * ∑ i ∈ range l, round ((i : ℝ) * c i / M)

/-- The value chosen at the entrance of the interval around `z`. -/
noncomputable def cCross (c : ℕ → ℤ) (l z : ℕ) : ℤ :=
  near (-(Anum M c l z : ℝ) * M / ((M / Nat.gcd z M : ℕ) * (4 * D : ℝ)))
    (M / Nat.gcd z M : ℕ) (-∑ i ∈ range l, c i)

/-- The value at the site `i`, computed from the earlier values. -/
noncomputable def step (i : ℕ) (c : ℕ → ℤ) : ℤ := by
  classical
  exact
    if i < 4 * D then (-1) ^ i
    else if h : Aside D M i then
      if i = h.choose - 4 * D then cCross D M c i h.choose
      else (-1) ^ (i - (h.choose - 4 * D) - 1) * (M / Nat.gcd h.choose M : ℕ)
    else if sel D M (i / 2) = i then cSel D M c i
    else qsite D M i

lemma step_congr (i : ℕ) (c c' : ℕ → ℤ) (h : ∀ j < i, c j = c' j) :
    step D M i c = step D M i c' := by
  have h1 : ∑ j ∈ range i, c j = ∑ j ∈ range i, c' j :=
    sum_congr rfl fun j hj => h j (mem_range.mp hj)
  have hv : vsum M c i = vsum M c' i := by
    unfold vsum
    congr 1
    exact sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]
  have hx : xsum M c i = xsum M c' i := by
    unfold xsum
    congr 1
    exact sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]
  have hs : cSel D M c i = cSel D M c' i := by rw [cSel, cSel, hv, hx]
  have hA : ∀ z, cCross D M c i z = cCross D M c' i z := by
    intro z
    have hr : ∑ j ∈ range i, round ((j : ℝ) * c j / M)
        = ∑ j ∈ range i, round ((j : ℝ) * c' j / M) :=
      sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]
    unfold cCross Anum
    rw [h1, hr]
  unfold step
  simp only [hs, hA]

/-- The values defined by recursion from left to right. -/
noncomputable def cseq (i : ℕ) : ℤ :=
  step D M i fun l => if _h : l < i then cseq l else 0
termination_by i

lemma cseq_eq (i : ℕ) : cseq D M i = step D M i (cseq D M) := by
  rw [cseq]
  exact step_congr D M i _ _ fun j hj => by rw [dite_eq_left hj]

end Greedy

/-! ### Geometry of the intervals set aside -/

section Geometry

variable {D M : ℕ} (hD : 10 ≤ D) (hM : 100 * D ^ 3 ≤ M)
  (hbM : ∀ b, 0 < b → b ≤ 2 * D → 2 * b ∣ M)

include hD hM

lemma M_large : 1000 * D ≤ M := by
  refine le_trans ?_ hM
  have h1 : 10 * 10 ≤ D * D := Nat.mul_le_mul hD hD
  have h2 := Nat.mul_le_mul_right D h1
  have h3 : D ^ 3 = D * D * D := by ring
  omega

omit hM in
lemma center_zero : IsCenter D M 0 := by
  refine ⟨Nat.zero_le _, ?_⟩
  rw [Nat.gcd_zero_left]
  rcases Nat.eq_zero_or_pos M with h | h
  · simp [h]
  · rw [Nat.div_self h]; omega

omit hM in
lemma center_M : IsCenter D M M := by
  refine ⟨le_rfl, ?_⟩
  rw [Nat.gcd_self]
  rcases Nat.eq_zero_or_pos M with h | h
  · simp [h]
  · rw [Nat.div_self h]; omega

lemma center_den {z : ℕ} (hz : IsCenter D M z) :
    0 < M / Nat.gcd z M ∧ M / Nat.gcd z M ≤ 2 * D ∧ 0 < Nat.gcd z M ∧
      M / Nat.gcd z M * Nat.gcd z M = M ∧ z / Nat.gcd z M * Nat.gcd z M = z := by
  have hMpos : 0 < M := by have := M_large hD hM; omega
  have hg : 0 < Nat.gcd z M := Nat.gcd_pos_of_pos_right _ hMpos
  refine ⟨Nat.div_pos (Nat.le_of_dvd hMpos (Nat.gcd_dvd_right _ _)) hg, hz.2, hg,
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _), Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)⟩

include hbM

lemma center_even {z : ℕ} (hz : IsCenter D M z) : Even z := by
  obtain ⟨hb, hb2, hg, hmul, _⟩ := center_den hD hM hz
  have h1 := hbM _ hb hb2
  have h2 : 2 ∣ Nat.gcd z M := by
    have h3 : M / Nat.gcd z M * 2 ∣ M / Nat.gcd z M * Nat.gcd z M := by
      rw [hmul, Nat.mul_comm]; exact h1
    exact Nat.dvd_of_mul_dvd_mul_left hb h3
  exact even_iff_two_dvd.mpr (h2.trans (Nat.gcd_dvd_left _ _))

/-- Distinct centers are more than `16 D` apart. -/
lemma center_sep {z z' : ℕ} (hz : IsCenter D M z) (hz' : IsCenter D M z') (h : z < z') :
    z + 16 * D < z' := by
  obtain ⟨hb, hb2, hg, hmul, _⟩ := center_den hD hM hz
  obtain ⟨hb', hb2', hg', hmul', _⟩ := center_den hD hM hz'
  set b := M / Nat.gcd z M with hbd
  set b' := M / Nat.gcd z' M with hbd'
  set l := Nat.lcm b b' with hl
  have hl0 : 0 < l := Nat.lcm_pos hb hb'
  have hlM : l ∣ M :=
    Nat.lcm_dvd ((dvd_mul_left b 2).trans (hbM b hb hb2))
      ((dvd_mul_left b' 2).trans (hbM b' hb' hb2'))
  have hdiv : ∀ (w c : ℕ), c ∣ l → c * Nat.gcd w M = M → M / l ∣ w := by
    intro w c hc e
    have h1 : M / l ∣ Nat.gcd w M := by
      obtain ⟨t, ht⟩ := hc
      have h2 : M / l * t = Nat.gcd w M := by
        have hc0 : 0 < c := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, Nat.zero_mul] at ht; omega
        refine Nat.eq_of_mul_eq_mul_left hc0 ?_
        calc c * (M / l * t) = M / l * (c * t) := by ring
          _ = M := by rw [← ht, Nat.div_mul_cancel hlM]
          _ = c * Nat.gcd w M := e.symm
      exact ⟨t, h2.symm⟩
    exact h1.trans (Nat.gcd_dvd_left _ _)
  have h1 : M / l ∣ z' - z :=
    Nat.dvd_sub (hdiv z' b' (Nat.dvd_lcm_right _ _) hmul')
      (hdiv z b (Nat.dvd_lcm_left _ _) hmul)
  have h2 : M / l ≤ z' - z := Nat.le_of_dvd (by omega) h1
  have h3 : l ≤ 4 * D ^ 2 := by
    calc l ≤ b * b' := Nat.le_of_dvd (Nat.mul_pos hb hb') (Nat.lcm_dvd_mul _ _)
      _ ≤ (2 * D) * (2 * D) := Nat.mul_le_mul hb2 hb2'
      _ = 4 * D ^ 2 := by ring
  have h4 : 16 * D < M / l := by
    have h5 : (16 * D + 1) * l ≤ M := by
      have h6 : (16 * D + 1) * l ≤ (25 * D) * (4 * D ^ 2) := Nat.mul_le_mul (by omega) h3
      have h7 : (25 * D) * (4 * D ^ 2) = 100 * D ^ 3 := by ring
      omega
    exact (Nat.le_div_iff_mul_le hl0).mpr h5
  omega

lemma center_unique {z z' i : ℕ} (hz : IsCenter D M z) (hz' : IsCenter D M z')
    (h : z ≤ i + 4 * D ∧ i < z + 4 * D) (h' : z' ≤ i + 4 * D ∧ i < z' + 4 * D) : z = z' := by
  rcases lt_trichotomy z z' with c | c | c
  · have := center_sep hD hM hbM hz hz' c; omega
  · exact c
  · have := center_sep hD hM hbM hz' hz c; omega

lemma aside_pair (j : ℕ) : Aside D M (2 * j + 1) ↔ Aside D M (2 * j) := by
  constructor
  all_goals
    rintro ⟨z, hz, h1, h2⟩
    have := Nat.even_iff.mp (center_even hD hM hbM hz)
    exact ⟨z, hz, by omega, by omega⟩

/-- A site of the interval around `z`, outside the initial interval, has the prescribed form. -/
lemma cseq_aside {z i : ℕ} (hz : IsCenter D M z) (h : z ≤ i + 4 * D ∧ i < z + 4 * D)
    (hi : 4 * D ≤ i) :
    cseq D M i = if i = z - 4 * D then cCross D M (cseq D M) i z
      else (-1) ^ (i - (z - 4 * D) - 1) * (M / Nat.gcd z M : ℕ) := by
  have ha : Aside D M i := ⟨z, hz, h⟩
  have hc : ha.choose = z := by
    obtain ⟨h1, h2⟩ := ha.choose_spec
    exact center_unique hD hM hbM h1 hz h2 h
  rw [cseq_eq]
  unfold step
  rw [ite_eq_right (not_lt.mpr hi), dite_eq_left ha, hc]

end Geometry

/-! ### The induction -/

/-- The error bound charged to the site `i`. -/
noncomputable def beta (D M i : ℕ) : ℝ := by
  classical
  exact
    if Aside D M i then 8 * (D : ℝ) ^ 2 / M
    else if sel D M (i / 2) = i then
      if Nat.gcd i M < D then 32 / (qsite D M i : ℝ) else 0
    else if Nat.gcd i M < D then (D : ℝ) / M else 0

/-- `‖i c_i / M‖`. -/
noncomputable def err (M : ℕ) (c : ℕ → ℤ) (i : ℕ) : ℝ :=
  |(i : ℝ) * c i / M - round ((i : ℝ) * c i / M)|

lemma err_le_of_int (M : ℕ) (c : ℕ → ℤ) (i : ℕ) (n : ℤ) (e : ℝ)
    (h : |(i : ℝ) * c i / M - n| ≤ e) : err M c i ≤ e :=
  (round_le _ n).trans h

section Induction

variable {D M : ℕ} (hD : 10 ≤ D) (hM : 100 * D ^ 3 ≤ M)
  (hbM : ∀ b, 0 < b → b ≤ 2 * D → 2 * b ∣ M)
  (hβ : ∑ i ∈ range M, beta D M i ≤ 1 / D)

/-- Everything proved before the position `n`. -/
def Past (D M n : ℕ) : Prop :=
  (∀ i < n, err M (cseq D M) i ≤ beta D M i ∧ |(cseq D M i : ℝ)| ≤ 32 * M / D ∧
      cseq D M i ≠ 0) ∧
    ∀ m ≤ n, |xsum M (cseq D M) m| ≤ 56 / D

/-- The state at an even position. -/
def Boundary (D M n : ℕ) : Prop :=
  (n = M ∧ |vsum M (cseq D M) n| ≤ 1 / D) ∨
  (n < M ∧ (∃ z, IsCenter D M z ∧ z = n + 4 * D) ∧ |xsum M (cseq D M) n| ≤ 3 / D ∧
      |vsum M (cseq D M) n| ≤ 16 / D) ∨
  (n < M ∧ ¬ Aside D M n ∧ |xsum M (cseq D M) (sel D M (n / 2))| ≤ 8 / D ∧
      |vsum M (cseq D M) (sel D M (n / 2))| ≤ 16 / D)

lemma q_bounds (hD : 10 ≤ D) (hM : 100 * D ^ 3 ≤ M)
    (hbM : ∀ b, 0 < b → b ≤ 2 * D → 2 * b ∣ M) {i : ℕ} (hi : i < M) :
    1 ≤ qsite D M i ∧ (qsite D M i : ℝ) ≤ M / D := by
  have hDM : D ∣ M := (dvd_mul_left D 2).trans (hbM D (by omega) (by omega))
  have hML := M_large hD hM
  have h := qsite_pos_le (D := D) (M := M) (i := i) (by omega) hDM (by omega) hi
  refine ⟨h.1, ?_⟩
  refine le_trans (Nat.cast_le.mpr h.2) ?_
  exact Nat.cast_div_le

include hD hM hbM

/-- Unselected sites get the step size and are charged correctly. -/
lemma unsel_step {i : ℕ} (hi : i < M) (h4 : 4 * D ≤ i) (ha : ¬ Aside D M i)
    (hs : sel D M (i / 2) ≠ i) :
    cseq D M i = qsite D M i ∧ err M (cseq D M) i ≤ beta D M i ∧
      |(cseq D M i : ℝ)| ≤ 32 * M / D ∧ cseq D M i ≠ 0 := by
  have hML := M_large hD hM
  have hMR : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hDM : D ∣ M := (dvd_mul_left D 2).trans (hbM D (by omega) (by omega))
  have hc : cseq D M i = qsite D M i := by
    rw [cseq_eq]
    unfold step
    rw [ite_eq_right (not_lt.mpr h4), dite_eq_right ha, ite_eq_right hs]
  have hq := q_bounds hD hM hbM hi
  refine ⟨hc, ?_, ?_, ?_⟩
  · unfold beta
    rw [ite_eq_right ha, ite_eq_right hs]
    split_ifs with hg
    · obtain ⟨_, _, k, _, _, hr⟩ := qsite_small (by omega) hDM (by omega) hi hg
      refine err_le_of_int M _ i k _ ?_
      have e : (i : ℝ) * (cseq D M i : ℝ) / M - ((k : ℤ) : ℝ)
          = (((i * qsite D M i : ℤ) - k * M : ℤ) : ℝ) / M := by
        rw [hc]; push_cast; field_simp
      rw [e, abs_div, abs_of_pos hMR]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hr) hMR.le
    · obtain ⟨a, ha'⟩ := dvd_qsite_mul (D := D) (M := M) (i := i) (not_lt.mp hg)
      refine err_le_of_int M _ i a _ (le_of_eq ?_)
      have e : (i : ℝ) * (cseq D M i : ℝ) = M * a := by rw [hc]; exact_mod_cast ha'
      rw [e, mul_div_cancel_left₀ _ hMR.ne', Int.cast_natCast, sub_self, abs_zero]
  · rw [hc, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    refine hq.2.trans (div_le_div_of_nonneg_right ?_ hDR.le)
    linarith
  · rw [hc]; exact_mod_cast (show qsite D M i ≠ 0 by omega)

include hβ

omit hβ in
/-- Leaving an interval: the bounds give the state at the next pair. -/
lemma exit_state {r : ℕ} (hr : r + 2 ≤ M) (hre : Even r) (h4 : 4 * D ≤ r) (ha : ¬ Aside D M r)
    (hx : |xsum M (cseq D M) r| ≤ 6 / D) (hv : |vsum M (cseq D M) r| ≤ 1 / D)
    (hP : Past D M r) : Past D M r ∧ Boundary D M r := by
  refine ⟨hP, Or.inr (Or.inr ⟨by omega, ha, ?_⟩)⟩
  have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hMR : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h2 : 2 * (r / 2) = r := Nat.two_mul_div_two_of_even hre
  have e1 : 1 / (D : ℝ) = 1 * (1 / D) := by ring
  have hu : (0 : ℝ) ≤ 1 / D := by positivity
  have e6 : 6 / (D : ℝ) = 6 * (1 / D) := by ring
  have e8 : 8 / (D : ℝ) = 8 * (1 / D) := by ring
  have e16 : 16 / (D : ℝ) = 16 * (1 / D) := by ring
  rcases sel_eq D M (r / 2) with hs | hs <;> rw [h2] at hs
  · rw [hs]
    constructor
    · linarith
    · linarith
  · have hus := unsel_step hD hM hbM (show r < M by omega) h4 ha (by rw [hs]; omega)
    have hq := (q_bounds hD hM hbM (show r < M by omega)).2
    have hcq : |(cseq D M r : ℝ) / M| ≤ 1 / D := by
      rw [hus.1, Int.cast_natCast, abs_of_nonneg (by positivity), div_le_iff₀ hMR]
      exact hq.trans_eq (by ring)
    have hv1 : |vsum M (cseq D M) (r + 1)| ≤ 2 * (1 / D) := by
      rw [vsum_succ]
      exact (abs_add_le _ _).trans (by linarith)
    have hx1 : |xsum M (cseq D M) (r + 1)| ≤ 8 * (1 / D) := by
      rw [xsum_succ]
      exact (abs_add_le _ _).trans (by linarith)
    rw [hs]
    exact ⟨by linarith, by linarith⟩

/-- Crossing a center. -/
lemma cross_step {n z : ℕ} (hz : IsCenter D M z) (hzn : z = n + 4 * D) (h4 : 4 * D ≤ n)
    (hn : n < M) (hP : Past D M n) (hx : |xsum M (cseq D M) n| ≤ 3 / D)
    (hv : |vsum M (cseq D M) n| ≤ 16 / D) :
    ∃ r, n < r ∧ r ≤ M ∧ Even r ∧ 4 * D ≤ r ∧ Past D M r ∧ Boundary D M r := by
  have hML := M_large hD hM
  have hMR : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  obtain ⟨hb0, hb2, hg0, hbg, hpg⟩ := center_den hD hM hz
  set g := Nat.gcd z M with hg
  set b := M / g with hb
  set p := z / g with hp
  set c := cseq D M with hc
  have hzM : z ≤ M := hz.1
  have hze := Nat.even_iff.mp (center_even hD hM hbM hz)
  set r := min (z + 4 * D) M with hr
  have hnr : n < r := lt_min (by omega) hn
  have hrM : r ≤ M := min_le_right _ _
  have hlen : r - n ≤ 8 * D := by
    have := min_le_left (z + 4 * D) M
    omega
  -- the quantities of (11)
  set S : ℤ := ∑ i ∈ range n, c i with hS
  set T : ℤ := ∑ i ∈ range n, round ((i : ℝ) * c i / M) with hT
  set A : ℤ := Anum M c n z with hA
  set ρ : ℝ := ∑ i ∈ range n, ((i : ℝ) * c i / M - round ((i : ℝ) * c i / M)) with hρ
  have hρb : |ρ| ≤ 1 / D := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => ?_).trans
      ((sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hn.le) fun i _ _ => ?_).trans hβ))
    · exact (hP.1 i (mem_range.mp hi)).1
    · unfold beta
      split_ifs <;> positivity
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have hbD : (b : ℝ) ≤ 2 * D := by exact_mod_cast hb2
  have hzpb : (z : ℝ) * b = p * M := by
    have : z * b = p * M := by
      calc z * b = (p * g) * b := by rw [hpg]
        _ = p * (b * g) := by ring
        _ = p * M := by rw [hbg]
    exact_mod_cast this
  have h11 : xsum M c n + 4 * D * vsum M c n = (A : ℝ) / b - ρ := by
    have h1 : xsum M c n + 4 * D * vsum M c n
        = (∑ i ∈ range n, ((z : ℝ) - i) * c i) / M := by
      unfold xsum vsum
      rw [← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [hzn]; push_cast; ring
    have h2 : (∑ i ∈ range n, ((z : ℝ) - i) * c i) / M
        = (z : ℝ) / M * S - ∑ i ∈ range n, (i : ℝ) * c i / M := by
      rw [hS, Int.cast_sum, mul_sum, ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun i _ => by ring
    have h3 : ∑ i ∈ range n, (i : ℝ) * c i / M = ρ + T := by
      rw [hρ, hT, Int.cast_sum, sum_sub_distrib]; ring
    have h4' : (A : ℝ) = p * S - b * T := by
      rw [hA, Anum, ← hg, ← hb, ← hp, ← hS, ← hT]; push_cast; ring
    have h5 : (z : ℝ) / M = p / b := by
      rw [div_eq_div_iff hMR.ne' hbR.ne']; exact hzpb
    rw [h1, h2, h3, h4', h5]
    field_simp
    ring
  -- the value at the entrance
  have hcn : c n = cCross D M c n z := by
    rw [hc, cseq_aside hD hM hbM hz (by omega) h4, ite_eq_left (show n = z - 4 * D by omega)]
  set τ : ℝ := -(A : ℝ) * M / (b * (4 * D)) with hτ
  have hcn' : c n = near τ b (-S) := by
    rw [hcn, cCross, ← hg, ← hb, ← hA, ← hS, hτ]
  obtain ⟨hne, hdvd, hθ⟩ := near_spec τ b (-S) (by exact_mod_cast hb0)
  rw [← hcn'] at hne hdvd hθ
  set θ : ℝ := (c n : ℝ) - τ with hθd
  have hθb : |θ| ≤ b := by exact_mod_cast hθ
  have hcθ : (c n : ℝ) = τ + θ := by rw [hθd]; ring
  -- the error at the entrance
  have herr0 : err M c n ≤ b * (4 * D) / M := by
    have hbdvd : (b : ℤ) ∣ (p : ℤ) * c n + A := by
      have e : (p : ℤ) * c n + A = (p : ℤ) * (c n - -S) - b * T := by
        rw [hA, Anum, ← hg, ← hb, ← hp, ← hS, ← hT]; ring
      rw [e]
      exact dvd_sub (hdvd.mul_left _) (dvd_mul_right _ _)
    obtain ⟨m, hm⟩ := hbdvd
    have hmR : (p : ℝ) * c n + A = b * m := by exact_mod_cast hm
    refine err_le_of_int M c n m _ ?_
    have e : (n : ℝ) * c n / M - m = -(4 * D * θ / M) := by
      have h1 : (n : ℝ) = z - 4 * D := by rw [hzn]; push_cast; ring
      have h2 : (z : ℝ) = p * M / b := by rw [eq_div_iff hbR.ne']; exact hzpb
      have h3 : (m : ℝ) = (p * c n + A) / b := by
        rw [hmR]; field_simp
      rw [h1, h2, h3, hcθ, hτ]
      field_simp
      ring
    rw [e, abs_neg, abs_div, abs_of_pos hMR, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ 4 * D by positivity), mul_comm (b : ℝ)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθb (by positivity)) hMR.le
  have hv1 : vsum M c (n + 1) = -(xsum M c n + ρ) / (4 * D) + θ / M := by
    rw [vsum_succ, hcθ, hτ]
    have h1 : (A : ℝ) = b * (xsum M c n + 4 * D * vsum M c n + ρ) := by
      rw [h11]; field_simp; ring
    rw [h1]
    field_simp
    ring
  -- the alternating inputs
  have hsites : ∀ t, 1 ≤ t → n + t < r → c (n + t) = (-1) ^ (t - 1) * (b : ℤ) := by
    intro t ht1 ht2
    have h1 := min_le_left (z + 4 * D) M
    rw [hc, cseq_aside hD hM hbM hz (i := n + t) (by omega) (by omega),
      ite_eq_right (show n + t ≠ z - 4 * D by omega),
      show n + t - (z - 4 * D) - 1 = t - 1 by omega]
  have hform : ∀ t, 1 ≤ t → n + t ≤ r →
      vsum M c (n + t) = vsum M c (n + 1) + (if t % 2 = 0 then (b : ℝ) / M else 0) ∧
      xsum M c (n + t) = xsum M c n + t * vsum M c (n + 1) + ((t / 2 : ℕ) : ℝ) * (b / M) := by
    intro t ht1
    induction t, ht1 using Nat.le_induction with
    | base =>
      intro _
      refine ⟨by simp, ?_⟩
      rw [xsum_succ]
      simp
    | succ t ht1 ih =>
      intro ht2
      obtain ⟨ihv, ihx⟩ := ih (by omega)
      have hct := hsites t ht1 (by omega)
      have hv' : vsum M c (n + (t + 1))
          = vsum M c (n + 1) + (if (t + 1) % 2 = 0 then (b : ℝ) / M else 0) := by
        rw [show n + (t + 1) = n + t + 1 by ring, vsum_succ, ihv, hct]
        rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
        · have e1 : (2 * k) % 2 = 0 := by omega
          have e2 : (2 * k + 1) % 2 ≠ 0 := by omega
          have e3 : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
          rw [ite_eq_left e1, ite_eq_right e2, e3.neg_one_pow]
          push_cast; ring
        · have e1 : (2 * k + 1) % 2 ≠ 0 := by omega
          have e2 : (2 * k + 1 + 1) % 2 = 0 := by omega
          have e3 : Even (2 * k + 1 - 1) := ⟨k, by omega⟩
          rw [ite_eq_right e1, ite_eq_left e2, e3.neg_one_pow]
          push_cast; ring
      refine ⟨hv', ?_⟩
      rw [show n + (t + 1) = n + t + 1 by ring, xsum_succ, ihx,
        show n + t + 1 = n + (t + 1) by ring, hv']
      rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
      · have e2 : (2 * k + 1) % 2 ≠ 0 := by omega
        rw [ite_eq_right e2, show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega]
        push_cast; ring
      · have e2 : (2 * k + 1 + 1) % 2 = 0 := by omega
        rw [ite_eq_left e2, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
          show (2 * k + 1) / 2 = k by omega]
        push_cast; ring
  -- sizes
  set u : ℝ := 1 / D with hu
  have hu0 : 0 < u := by positivity
  have hbM' : (b : ℝ) / M ≤ u / 4 := by
    rw [hu, div_le_iff₀ hMR, div_div, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    have h1 : b * (D * 4) ≤ M := by
      have : b * (D * 4) ≤ (2 * D) * (D * 4) := Nat.mul_le_mul_right _ hb2
      have h2 : (2 * D) * (D * 4) = 8 * D ^ 2 := by ring
      have h3 : 8 * D ^ 2 ≤ 100 * D ^ 3 := by
        have : D ^ 2 ≤ D ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega
      omega
    exact_mod_cast h1
  have h3bH : 3 * ((b : ℝ) * (4 * D)) / M ≤ u := by
    rw [hu, div_le_div_iff₀ hMR hDR, one_mul]
    have h1 : 3 * (b * (4 * D)) * D ≤ M := by
      have : 3 * (b * (4 * D)) * D ≤ 3 * ((2 * D) * (4 * D)) * D :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb2))
      have h2 : 3 * ((2 * D) * (4 * D)) * D = 24 * D ^ 3 := by ring
      omega
    exact_mod_cast h1
  have hx' : |xsum M c n| ≤ 3 * u := hx.trans_eq (by rw [hu]; ring)
  have hv' : |vsum M c n| ≤ 16 * u := hv.trans_eq (by rw [hu]; ring)
  have hρ' : |ρ| ≤ u := hρb
  have hH : (40 : ℝ) ≤ 4 * D := by
    have : (10 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hθM : |θ / M| ≤ b / M := by
    rw [abs_div, abs_of_pos hMR]
    exact div_le_div_of_nonneg_right hθb hMR.le
  have hv1b : |vsum M c (n + 1)| ≤ u / 2 := by
    rw [hv1]
    have h1 : |-(xsum M c n + ρ) / (4 * D)| ≤ u / 4 := by
      rw [abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < 4 * D by positivity),
        div_le_iff₀ (by positivity)]
      have h2 : |xsum M c n + ρ| ≤ 4 * u := (abs_add_le _ _).trans (by linarith)
      have h3 := mul_le_mul_of_nonneg_left hH (show 0 ≤ u / 4 by positivity)
      linarith
    exact (abs_add_le _ _).trans (by linarith)
  have hstate : ∀ t, 1 ≤ t → n + t ≤ r →
      |vsum M c (n + t)| ≤ u ∧ |xsum M c (n + t)| ≤ 6 * u := by
    intro t ht1 ht2
    obtain ⟨ev, ex⟩ := hform t ht1 ht2
    constructor
    · rw [ev]
      refine (abs_add_le _ _).trans ?_
      have : |(if t % 2 = 0 then (b : ℝ) / M else 0)| ≤ u / 4 := by
        split_ifs
        · rwa [abs_of_nonneg (by positivity)]
        · rw [abs_zero]; positivity
      linarith
    · set s : ℝ := (t : ℝ) / (4 * D) with hs
      have hs0 : 0 ≤ s := by positivity
      have hs2 : s ≤ 2 := by
        rw [hs, div_le_iff₀ (by positivity)]
        have : (t : ℝ) ≤ 8 * D := by exact_mod_cast (show t ≤ 8 * D by omega)
        linarith
      have e : xsum M c (n + t) = (xsum M c n * (1 - s) - ρ * s)
          + (t * (θ / M) + ((t / 2 : ℕ) : ℝ) * (b / M)) := by
        rw [ex, hv1, hs]
        field_simp
        ring
      have h1 : |xsum M c n * (1 - s) - ρ * s| ≤ 5 * u := by
        have a : |xsum M c n * (1 - s)| ≤ 3 * u * 1 := by
          rw [abs_mul]
          exact mul_le_mul hx' (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
            (by positivity)
        have d : |ρ * s| ≤ u * 2 := by
          rw [abs_mul, abs_of_nonneg hs0]
          exact mul_le_mul hρ' hs2 hs0 hu0.le
        exact (abs_sub _ _).trans (by linarith)
      have h2 : |(t : ℝ) * (θ / M) + ((t / 2 : ℕ) : ℝ) * (b / M)| ≤ u := by
        have t1 : (t : ℝ) ≤ 2 * (4 * D) := by
          exact_mod_cast (show t ≤ 2 * (4 * D) by omega)
        have t2 : ((t / 2 : ℕ) : ℝ) ≤ 4 * D := by
          exact_mod_cast (show t / 2 ≤ 4 * D by omega)
        have a : |(t : ℝ) * (θ / M)| ≤ 2 * (4 * D) * (b / M) := by
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul t1 hθM (abs_nonneg _) (by positivity)
        have d : |((t / 2 : ℕ) : ℝ) * (b / M)| ≤ (4 * D) * (b / M) := by
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right t2 (by positivity)
        have e2 : 2 * (4 * (D : ℝ)) * (b / M) + 4 * D * (b / M)
            = 3 * ((b : ℝ) * (4 * D)) / M := by ring
        exact (abs_add_le _ _).trans (by linarith)
      rw [e]
      exact (abs_add_le _ _).trans (by linarith)
  -- the facts for the sites of the interval
  have hbsmall : (b : ℝ) ≤ 32 * M / D := by
    rw [le_div_iff₀ hDR]
    have h1 : b * D ≤ 32 * M := by
      have h2 : b * D ≤ (2 * D) * D := Nat.mul_le_mul_right _ hb2
      have h3 : (2 * D) * D = 2 * D ^ 2 := by ring
      have h4' : D ^ 2 ≤ D ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    exact_mod_cast h1
  have haside : ∀ i, n ≤ i → i < r → Aside D M i ∧ beta D M i = 8 * (D : ℝ) ^ 2 / M := by
    intro i h1 h2
    have := min_le_left (z + 4 * D) M
    have ha : Aside D M i := ⟨z, hz, by omega, by omega⟩
    exact ⟨ha, by unfold beta; rw [ite_eq_left ha]⟩
  have hbH : (b : ℝ) * (4 * D) / M ≤ 8 * (D : ℝ) ^ 2 / M := by
    refine div_le_div_of_nonneg_right ?_ hMR.le
    have := mul_le_mul_of_nonneg_right hbD (show (0 : ℝ) ≤ 4 * D by positivity)
    linarith
  have hnew : ∀ i, n ≤ i → i < r →
      err M c i ≤ beta D M i ∧ |(c i : ℝ)| ≤ 32 * M / D ∧ c i ≠ 0 := by
    intro i h1 h2
    rw [(haside i h1 h2).2]
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · refine ⟨herr0.trans hbH, ?_, hne⟩
      have e : (c n : ℝ) = M * (vsum M c (n + 1) - vsum M c n) := by
        rw [vsum_succ]; field_simp; ring
      rw [e, abs_mul, abs_of_pos hMR]
      have h3 : |vsum M c (n + 1) - vsum M c n| ≤ 32 * u :=
        (abs_sub _ _).trans (by linarith)
      refine (mul_le_mul_of_nonneg_left h3 hMR.le).trans_eq ?_
      rw [hu]; ring
    · obtain ⟨t, rfl⟩ : ∃ t, i = n + t := ⟨i - n, by omega⟩
      have ht1 : 1 ≤ t := by omega
      have hct := hsites t ht1 h2
      have habs : |(c (n + t) : ℝ)| = b := by
        rw [hct]; push_cast
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
      refine ⟨?_, habs.trans_le hbsmall, ?_⟩
      · refine le_trans ?_ hbH
        refine err_le_of_int M c (n + t) ((-1) ^ (t - 1) * (p : ℤ)) _ ?_
        have e : ((n + t : ℕ) : ℝ) * c (n + t) / M - (((-1) ^ (t - 1) * (p : ℤ) : ℤ) : ℝ)
            = (-1) ^ (t - 1) * ((((n + t : ℕ) : ℝ) - z) * b / M) := by
          have h2' : (p : ℝ) = z * b / M := by rw [eq_div_iff hMR.ne']; exact hzpb.symm
          rw [hct]; push_cast; rw [h2']; field_simp
        rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div, abs_of_pos hMR,
          abs_mul, Nat.abs_cast, mul_comm (b : ℝ)]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hMR.le
        have h3 := min_le_left (z + 4 * D) M
        have h5 : ((n + t : ℕ) : ℝ) ≤ z + 4 * D := by
          exact_mod_cast (show n + t ≤ z + 4 * D by omega)
        have h6 : (z : ℝ) ≤ ((n + t : ℕ) : ℝ) + 4 * D := by
          exact_mod_cast (show z ≤ n + t + 4 * D by omega)
        rw [abs_le]; constructor <;> linarith
      · rw [hct]
        exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast hb0.ne')
  have hPr : Past D M r := by
    refine ⟨fun i hi => ?_, fun m hm => ?_⟩
    · rcases lt_or_ge i n with h | h
      · exact hP.1 i h
      · exact hnew i h hi
    · rcases le_or_gt m n with h | h
      · exact hP.2 m h
      · obtain ⟨t, rfl⟩ : ∃ t, m = n + t := ⟨m - n, by omega⟩
        refine (hstate t (by omega) hm).2.trans ?_
        rw [hu, mul_one_div]
        exact div_le_div_of_nonneg_right (by norm_num) hDR.le
  have hfin := hstate (r - n) (by omega) (by omega)
  rw [show n + (r - n) = r by omega] at hfin
  have hre : Even r := by
    have hMe : M % 2 = 0 := Nat.even_iff.mp (center_even hD hM hbM (center_M hD))
    rw [Nat.even_iff, hr]
    rcases min_choice (z + 4 * D) M with h | h <;> rw [h] <;> omega
  refine ⟨r, hnr, hrM, hre, by omega, ?_⟩
  rcases Nat.eq_or_lt_of_le hrM with h | h
  · exact ⟨hPr, Or.inl ⟨h, hfin.1⟩⟩
  · have hrz : r = z + 4 * D := by
      rcases min_choice (z + 4 * D) M with h1 | h1
      · rw [hr, h1]
      · omega
    have hna : ¬ Aside D M r := by
      rintro ⟨z', hz', h1, h2⟩
      rcases lt_trichotomy z z' with c' | c' | c'
      · have := center_sep hD hM hbM hz hz' c'; omega
      · omega
      · have := center_sep hD hM hbM hz' hz c'; omega
    have hr2 : r + 2 ≤ M := by
      have h1 := Nat.even_iff.mp hre
      have h2 := Nat.even_iff.mp (center_even hD hM hbM (center_M (M := M) hD))
      omega
    refine exit_state hD hM hbM hr2 hre (by omega) hna ?_ ?_ hPr
    · exact hfin.2.trans_eq (by rw [hu]; ring)
    · exact hfin.1
omit hβ in
/-- Processing one pair of a run. -/
lemma run_step {n : ℕ} (hne : Even n) (h4 : 4 * D ≤ n) (hn : n < M) (ha : ¬ Aside D M n)
    (hP : Past D M n) (hx : |xsum M (cseq D M) (sel D M (n / 2))| ≤ 8 / D)
    (hv : |vsum M (cseq D M) (sel D M (n / 2))| ≤ 16 / D)
    (hxs : ∀ m ≤ sel D M (n / 2), |xsum M (cseq D M) m| ≤ 56 / D) :
    Past D M (n + 2) ∧ Boundary D M (n + 2) := by
  classical
  have hML := M_large hD hM
  have hMR : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hDM : D ∣ M := (dvd_mul_left D 2).trans (hbM D (by omega) (by omega))
  have hMe := Nat.even_iff.mp (center_even hD hM hbM (center_M (M := M) hD))
  have hne2 := Nat.even_iff.mp hne
  have hn2 : n + 2 ≤ M := by omega
  have h2n : 2 * (n / 2) = n := Nat.two_mul_div_two_of_even hne
  set c := cseq D M with hc
  set s := sel D M (n / 2) with hs
  have hsn : s = n ∨ s = n + 1 := by
    have := sel_eq D M (n / 2)
    rw [← hs, h2n] at this
    exact this
  have hs2 : s / 2 = n / 2 := by omega
  have ha1 : ¬ Aside D M (n + 1) := by
    have h := aside_pair hD hM hbM (n / 2)
    rw [h2n] at h
    exact fun h' => ha (h.mp h')
  have has : ¬ Aside D M s := by
    rcases hsn with h | h <;> rw [h]
    · exact ha
    · exact ha1
  have hsM : s < M := by omega
  have hsel : sel D M (s / 2) = s := by rw [hs2]
  -- the next selected site
  set k := nextk D M s with hk
  have hk2 : k = if Aside D M (n + 2) then n + 2 else sel D M (n / 2 + 1) := by
    rw [hk, nextk, hs2, show 2 * (n / 2) + 2 = n + 2 by omega]
  have hksel : ¬ Aside D M (n + 2) → (k = n + 2 ∨ k = n + 3) ∧ k = sel D M ((n + 2) / 2) := by
    intro h
    rw [ite_eq_right h] at hk2
    have e : (n + 2) / 2 = n / 2 + 1 := by omega
    refine ⟨?_, by rw [e]; exact hk2⟩
    have := sel_eq D M (n / 2 + 1)
    rw [← hk2] at this
    omega
  have hkrange : n + 2 ≤ k ∧ k ≤ n + 3 ∧ k ≤ M := by
    by_cases h : Aside D M (n + 2)
    · rw [ite_eq_left h] at hk2; omega
    · obtain ⟨h1, _⟩ := hksel h
      have : n + 2 < M := by
        by_contra h'
        exact h ⟨M, center_M hD, by omega, by omega⟩
      omega
  have hsk : s < k := by omega
  set t := k - s with ht
  have ht1 : 1 ≤ t := by omega
  have ht3 : t ≤ 3 := by omega
  have hkt : s + t = k := by omega
  -- the sites strictly between are unselected
  have hbetween : ∀ l, s < l → l < k →
      c l = qsite D M l ∧ (c l : ℝ) / M ≤ 1 / D ∧ 0 ≤ (c l : ℝ) / M := by
    intro l h1 h2
    have hl : ¬ Aside D M l ∧ sel D M (l / 2) ≠ l ∧ l < M := by
      by_cases h : Aside D M (n + 2)
      · rw [ite_eq_left h] at hk2
        have e : l = n + 1 := by omega
        have e2 : l / 2 = n / 2 := by omega
        exact ⟨e ▸ ha1, by rw [e2, ← hs]; omega, by omega⟩
      · obtain ⟨_, h3⟩ := hksel h
        have hn3 : n + 2 < M := by
          by_contra h'
          exact h ⟨M, center_M hD, by omega, by omega⟩
        rcases (show l = n + 1 ∨ l = n + 2 by omega) with e | e
        · have e2 : l / 2 = n / 2 := by omega
          exact ⟨e ▸ ha1, by rw [e2, ← hs]; omega, by omega⟩
        · have e2 : l / 2 = (n + 2) / 2 := by omega
          exact ⟨e ▸ h, by rw [e2, ← h3]; omega, by omega⟩
    have hus := unsel_step hD hM hbM hl.2.2 (show 4 * D ≤ l by omega) hl.1 hl.2.1
    have hq := (q_bounds hD hM hbM hl.2.2).2
    refine ⟨hus.1, ?_, ?_⟩
    · rw [hc, hus.1, Int.cast_natCast, div_le_iff₀ hMR]
      exact hq.trans_eq (by ring)
    · rw [hc, hus.1, Int.cast_natCast]; positivity
  -- the selected value
  have hq := q_bounds hD hM hbM hsM
  have hqZ : (0 : ℤ) < qsite D M s := by exact_mod_cast hq.1
  set Y := Ysum D M s with hY
  set τ : ℝ := -(M : ℝ) * (vsum M c s + (xsum M c s + Y) / t) with hτ
  have hcs : c s = near τ (qsite D M s) 0 := by
    have h : cseq D M s = cSel D M (cseq D M) s := by
      rw [cseq_eq]
      unfold step
      rw [ite_eq_right (show ¬ s < 4 * D by omega), dite_eq_right has, ite_eq_left hsel]
    rw [hc, h, cSel]
  obtain ⟨hcne, hcdvd, hcnear⟩ := near_spec τ (qsite D M s) 0 hqZ
  rw [← hcs] at hcne hcdvd hcnear
  rw [sub_zero] at hcdvd
  have hcnear' : |(c s : ℝ) - τ| ≤ qsite D M s := by exact_mod_cast hcnear
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have htR3 : (t : ℝ) ≤ 3 := by exact_mod_cast ht3
  set u : ℝ := 1 / D with hu
  have hu0 : 0 < u := by positivity
  -- the sum of the intermediate inputs
  have hYeq : Y = ∑ l ∈ Ioo s k, ((k : ℝ) - l) * ((c l : ℝ) / M) := by
    rw [hY, Ysum, ← hk, sum_div]
    refine sum_congr rfl fun l hl => ?_
    rw [mem_Ioo] at hl
    rw [(hbetween l hl.1 hl.2).1, Int.cast_natCast]
    ring
  have hweights : ∀ m, s < m → m ≤ k →
      0 ≤ ∑ l ∈ Ioo s m, ((m : ℝ) - l) * ((c l : ℝ) / M) ∧
      ∑ l ∈ Ioo s m, ((m : ℝ) - l) * ((c l : ℝ) / M) ≤ 3 * u := by
    intro m h1 h2
    have hterm : ∀ l ∈ Ioo s m, 0 ≤ ((m : ℝ) - l) * ((c l : ℝ) / M) ∧
        ((m : ℝ) - l) * ((c l : ℝ) / M) ≤ ((m : ℝ) - l) * u := by
      intro l hl
      rw [mem_Ioo] at hl
      have h3 := hbetween l hl.1 (by omega)
      have h4' : (0 : ℝ) ≤ (m : ℝ) - l := sub_nonneg.mpr (by exact_mod_cast hl.2.le)
      exact ⟨mul_nonneg h4' h3.2.2, mul_le_mul_of_nonneg_left h3.2.1 h4'⟩
    refine ⟨sum_nonneg fun l hl => (hterm l hl).1, (sum_le_sum fun l hl => (hterm l hl).2).trans ?_⟩
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hu0.le
    have hm3 : m ≤ s + 3 := by omega
    have hsub : Ioo s m ⊆ Ioo s (s + 3) := Ioo_subset_Ioo_right hm3
    have e : Ioo s (s + 3) = {s + 1, s + 2} := by
      ext x; simp only [mem_Ioo, mem_insert, mem_singleton]; omega
    have hmR : (m : ℝ) ≤ s + 3 := by exact_mod_cast hm3
    refine (sum_le_sum (g := fun l : ℕ => (s : ℝ) + 3 - l) fun l _ => by linarith).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg hsub fun l hl _ => ?_).trans ?_
    · rw [mem_Ioo] at hl
      have : (l : ℝ) ≤ s + 3 := by exact_mod_cast hl.2.le
      linarith
    · rw [e, sum_pair (by omega)]
      push_cast
      linarith
  -- `x` after the selected site
  have hxm : ∀ m, s < m → m ≤ k → xsum M c m = xsum M c s + ((m - s : ℕ) : ℝ) * vsum M c (s + 1)
      + ∑ l ∈ Ioo s m, ((m : ℝ) - l) * ((c l : ℝ) / M) := by
    intro m h1 h2
    have h3 := xsum_add M c s (m - s)
    rw [show s + (m - s) = m by omega] at h3
    have h4' : Ico s m = insert s (Ioo s m) := (Ioo_insert_left h1).symm
    rw [h3, h4', sum_insert (by simp), vsum_succ, Nat.cast_sub h1.le, add_div, sum_div]
    have : ∑ l ∈ Ioo s m, ((m : ℝ) - l) * (c l : ℝ) / M
        = ∑ l ∈ Ioo s m, ((m : ℝ) - l) * ((c l : ℝ) / M) :=
      sum_congr rfl fun l _ => by ring
    rw [this]
    ring
  have hxk := hxm k hsk le_rfl
  rw [← ht, ← hYeq] at hxk
  have hxk3 : |xsum M c k| ≤ 3 * u := by
    have e : xsum M c k = t * (((c s : ℝ) - τ) / M) := by
      rw [hxk, vsum_succ, hτ]
      have : (t : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [e, abs_mul, Nat.abs_cast, abs_div, abs_of_pos hMR]
    have h1 : |(c s : ℝ) - τ| / M ≤ u := by
      rw [div_le_iff₀ hMR]
      refine hcnear'.trans (hq.2.trans_eq ?_)
      rw [hu]; ring
    exact mul_le_mul htR3 h1 (by positivity) (by norm_num)
  have hx' : |xsum M c s| ≤ 8 * u := hx.trans_eq (by rw [hu]; ring)
  have hv' : |vsum M c s| ≤ 16 * u := hv.trans_eq (by rw [hu]; ring)
  have hv1 : |vsum M c (s + 1)| ≤ 14 * u := by
    have hY3 := hweights k hsk le_rfl
    rw [← hYeq] at hY3
    have e : (t : ℝ) * vsum M c (s + 1) = xsum M c k - xsum M c s - Y := by rw [hxk]; ring
    have h1 : |(t : ℝ) * vsum M c (s + 1)| ≤ 14 * u := by
      rw [e]
      have a := abs_le.mp hxk3
      have b := abs_le.mp hx'
      rw [abs_le]
      constructor <;> linarith [a.1, a.2, b.1, b.2, hY3.1, hY3.2]
    rw [abs_mul, Nat.abs_cast] at h1
    exact (le_mul_of_one_le_left (abs_nonneg _) htR).trans h1
  have hvm : ∀ m, s < m → m ≤ k → |vsum M c m| ≤ 16 * u := by
    intro m h1 h2
    have h3 : vsum M c m = vsum M c (s + 1) + ∑ l ∈ Ico (s + 1) m, (c l : ℝ) / M := by
      unfold vsum
      rw [← sum_range_add_sum_Ico _ (show s + 1 ≤ m by omega), add_div, sum_div (Ico _ _)]
    have h4' : |∑ l ∈ Ico (s + 1) m, (c l : ℝ) / M| ≤ 2 * u := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => u) fun l hl => ?_).trans ?_)
      · rw [mem_Ico] at hl
        have h5 := hbetween l (by omega) (by omega)
        rw [abs_of_nonneg h5.2.2]; exact h5.2.1
      · rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hu0.le
        exact_mod_cast (show m - (s + 1) ≤ 2 by omega)
    rw [h3]
    exact (abs_add_le _ _).trans (by linarith)
  have hxbig : ∀ m, s < m → m ≤ k → |xsum M c m| ≤ 56 * u := by
    intro m h1 h2
    rw [hxm m h1 h2]
    have h3 := hweights m h1 h2
    have h4' : |((m - s : ℕ) : ℝ) * vsum M c (s + 1)| ≤ 3 * (14 * u) := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul (by exact_mod_cast (show m - s ≤ 3 by omega)) hv1 (abs_nonneg _)
        (by norm_num)
    have h5 : |∑ l ∈ Ioo s m, ((m : ℝ) - l) * ((c l : ℝ) / M)| ≤ 3 * u := by
      rw [abs_of_nonneg h3.1]; exact h3.2
    exact (abs_add_three _ _ _).trans (by linarith)
  -- the size and the error at the selected site
  have hcsize : |(c s : ℝ)| ≤ 30 * M / D := by
    have e : (c s : ℝ) = M * (vsum M c (s + 1) - vsum M c s) := by
      rw [vsum_succ]; field_simp; ring
    rw [e, abs_mul, abs_of_pos hMR]
    have h3 : |vsum M c (s + 1) - vsum M c s| ≤ 30 * u := (abs_sub _ _).trans (by linarith)
    refine (mul_le_mul_of_nonneg_left h3 hMR.le).trans_eq ?_
    rw [hu]; ring
  have hcsize' : |(c s : ℝ)| ≤ 32 * M / D :=
    hcsize.trans (div_le_div_of_nonneg_right (by linarith) hDR.le)
  have herr : err M c s ≤ beta D M s := by
    unfold beta
    rw [ite_eq_right has, ite_eq_left hsel]
    split_ifs with hg
    · obtain ⟨_, _, j, _, _, hr⟩ := qsite_small (by omega) hDM (by omega) hsM hg
      obtain ⟨m, hm⟩ := hcdvd
      have hqR : (0 : ℝ) < qsite D M s := by exact_mod_cast hq.1
      refine err_le_of_int M c s (m * j) _ ?_
      have e : (s : ℝ) * c s / M - ((m * j : ℤ) : ℝ)
          = m * ((((s * qsite D M s : ℤ) - j * M : ℤ) : ℝ)) / M := by
        rw [hm]; push_cast; field_simp
      have hmb : |(m : ℝ)| * qsite D M s ≤ 30 * M / D := by
        have : |(c s : ℝ)| = |(m : ℝ)| * qsite D M s := by
          rw [hm]; push_cast
          rw [abs_mul, Nat.abs_cast, mul_comm]
        rwa [this] at hcsize
      have hrb : |((((s * qsite D M s : ℤ) - j * M : ℤ) : ℝ))| ≤ D := by exact_mod_cast hr
      rw [e, abs_div, abs_of_pos hMR, abs_mul, div_le_div_iff₀ hMR hqR]
      have h1 := mul_le_mul_of_nonneg_left hrb
        (mul_nonneg (abs_nonneg (m : ℝ)) hqR.le)
      have h2 := mul_le_mul_of_nonneg_right hmb hDR.le
      rw [div_mul_cancel₀ _ hDR.ne'] at h2
      linarith
    · obtain ⟨a, ha'⟩ := dvd_qsite_mul (D := D) (M := M) (i := s) (not_lt.mp hg)
      obtain ⟨m, hm⟩ := hcdvd
      refine err_le_of_int M c s (a * m) _ (le_of_eq ?_)
      have e : (s : ℝ) * (c s : ℝ) = M * ((a * m : ℤ) : ℝ) := by
        have h1 : ((s * qsite D M s : ℕ) : ℝ) = ((M * a : ℕ) : ℝ) := by rw [ha']
        push_cast at h1 ⊢
        rw [hm]; push_cast; linear_combination (m : ℝ) * h1
      rw [e, mul_div_cancel_left₀ _ hMR.ne', sub_self, abs_zero]
  have hfacts : ∀ i, n ≤ i → i < n + 2 →
      err M c i ≤ beta D M i ∧ |(c i : ℝ)| ≤ 32 * M / D ∧ c i ≠ 0 := by
    intro i h1 h2
    by_cases h : i = s
    · rw [h]; exact ⟨herr, hcsize', hcne⟩
    have e2 : i / 2 = n / 2 := by omega
    have hai : ¬ Aside D M i := by
      rcases (show i = n ∨ i = n + 1 by omega) with h | h <;> rw [h]
      · exact ha
      · exact ha1
    exact (unsel_step hD hM hbM (show i < M by omega) (by omega) hai
      (by rw [e2, ← hs]; exact fun e => h e.symm)).2
  have hxall : ∀ m ≤ k, |xsum M c m| ≤ 56 / D := by
    intro m hm
    rcases le_or_gt m s with h | h
    · exact hxs m h
    · exact (hxbig m h hm).trans_eq (by rw [hu]; ring)
  have hPn : Past D M (n + 2) := by
    refine ⟨fun i hi => ?_, fun m hm => hxall m (by omega)⟩
    rcases lt_or_ge i n with h | h
    · exact hP.1 i h
    · exact hfacts i h hi
  have hx3 : |xsum M c k| ≤ 3 / D := hxk3.trans_eq (by rw [hu]; ring)
  have hv16 : |vsum M c k| ≤ 16 / D := (hvm k hsk le_rfl).trans_eq (by rw [hu]; ring)
  refine ⟨hPn, ?_⟩
  by_cases h : Aside D M (n + 2)
  · have hke : k = n + 2 := by rw [ite_eq_left h] at hk2; exact hk2
    obtain ⟨z, hz, h1, h2⟩ := h
    have hze := Nat.even_iff.mp (center_even hD hM hbM hz)
    have hzn : z = n + 2 + 4 * D := by
      by_contra hne'
      exact ha ⟨z, hz, by omega, by omega⟩
    have := hz.1
    refine Or.inr (Or.inl ⟨by omega, ⟨z, hz, hzn⟩, ?_, ?_⟩)
    · rw [← hc, ← hke]; exact hx3
    · rw [← hc, ← hke]; exact hv16
  · obtain ⟨_, h3⟩ := hksel h
    have hn3 : n + 2 < M := by
      by_contra h'
      exact h ⟨M, center_M hD, by omega, by omega⟩
    refine Or.inr (Or.inr ⟨hn3, h, ?_, ?_⟩)
    · rw [← hc, ← h3]; exact hx3.trans (div_le_div_of_nonneg_right (by norm_num) hDR.le)
    · rw [← hc, ← h3]; exact hv16

/-- From a boundary state the construction runs to the end. -/
lemma finish : ∀ d n : ℕ, M - n = d → Even n → 4 * D ≤ n → n ≤ M → Past D M n → Boundary D M n →
    Past D M M ∧ |vsum M (cseq D M) M| ≤ 1 / D := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro n hd hne h4 hnM hP hB
    rcases hB with ⟨h, hv⟩ | ⟨hn, ⟨z, hz, hzn⟩, hx, hv⟩ | ⟨hn, ha, hx, hv⟩
    · subst h; exact ⟨hP, hv⟩
    · obtain ⟨r, h1, h2, h3, h5, h6, h7⟩ := cross_step hD hM hbM hβ hz hzn h4 hn hP hx hv
      exact ih (M - r) (by omega) r rfl h3 h5 h2 h6 h7
    · have hMe := Nat.even_iff.mp (center_even hD hM hbM (center_M (M := M) hD))
      have hne2 := Nat.even_iff.mp hne
      have hsn : n ≤ sel D M (n / 2) := by
        have := sel_eq D M (n / 2)
        rw [Nat.two_mul_div_two_of_even hne] at this
        omega
      have hxs : ∀ m ≤ sel D M (n / 2), |xsum M (cseq D M) m| ≤ 56 / D := by
        intro m hm
        have h56 : 8 / (D : ℝ) ≤ 56 / D :=
          div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
        have hs := sel_eq D M (n / 2)
        rw [Nat.two_mul_div_two_of_even hne] at hs
        rcases le_or_gt m n with h | h
        · exact hP.2 m h
        · have : m = sel D M (n / 2) := by omega
          rw [this]; exact hx.trans h56
      obtain ⟨h1, h2⟩ := run_step hD hM hbM hne h4 hn ha hP hx hv hxs
      exact ih (M - (n + 2)) (by omega) (n + 2) rfl (hne.add even_two) (by omega) (by omega) h1 h2

omit hβ hbM in
/-- The initial interval `[0, 4 D)` with alternating signs. -/
lemma initial : Past D M (4 * D) ∧ |xsum M (cseq D M) (4 * D)| ≤ 6 / D ∧
    |vsum M (cseq D M) (4 * D)| ≤ 1 / D := by
  have hML := M_large hD hM
  have hMR : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  set c := cseq D M with hc
  have hval : ∀ i < 4 * D, c i = (-1) ^ i := by
    intro i hi
    rw [hc, cseq_eq]
    unfold step
    rw [ite_eq_left hi]
  have hstate : ∀ k ≤ 4 * D, vsum M c k = (if k % 2 = 0 then 0 else 1) / M ∧
      xsum M c k = (((k + 1) / 2 : ℕ) : ℝ) / M := by
    intro k
    induction k with
    | zero => intro _; simp [vsum, xsum]
    | succ k ih =>
      intro hk
      obtain ⟨ihv, ihx⟩ := ih (by omega)
      have hv : vsum M c (k + 1) = (if (k + 1) % 2 = 0 then 0 else 1) / M := by
        rw [vsum_succ, ihv, hval k (by omega)]
        rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
        · have e1 : (2 * j) % 2 = 0 := by omega
          have e2 : (2 * j + 1) % 2 ≠ 0 := by omega
          rw [ite_eq_left e1, ite_eq_right e2]
          push_cast
          rw [pow_mul, neg_one_sq, one_pow]
          ring
        · have e1 : (2 * j + 1) % 2 ≠ 0 := by omega
          have e2 : (2 * j + 1 + 1) % 2 = 0 := by omega
          rw [ite_eq_right e1, ite_eq_left e2]
          push_cast
          rw [pow_succ, pow_mul, neg_one_sq, one_pow]
          ring
      refine ⟨hv, ?_⟩
      rw [xsum_succ, ihx, hv]
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · have e2 : (2 * j + 1) % 2 ≠ 0 := by omega
        rw [ite_eq_right e2, show (2 * j + 1 + 1) / 2 = j + 1 by omega,
          show (2 * j + 1) / 2 = j by omega]
        push_cast; ring
      · have e2 : (2 * j + 1 + 1) % 2 = 0 := by omega
        rw [ite_eq_left e2, show (2 * j + 1 + 1 + 1) / 2 = j + 1 by omega,
          show (2 * j + 1 + 1) / 2 = j + 1 by omega]
        ring
  have hxbound : ∀ m ≤ 4 * D, |xsum M c m| ≤ 6 / D := by
    intro m hm
    rw [(hstate m hm).2, abs_of_nonneg (by positivity), div_le_div_iff₀ hMR hDR]
    have h1 : (m + 1) / 2 * D ≤ 6 * M := by
      have h2 : (m + 1) / 2 ≤ 4 * D := by omega
      have h3 : (m + 1) / 2 * D ≤ (4 * D) * D := Nat.mul_le_mul_right _ h2
      have h4 : (4 * D) * D = 4 * D ^ 2 := by ring
      have h5 : D ^ 2 ≤ D ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    exact_mod_cast h1
  refine ⟨⟨fun i hi => ?_, fun m hm => ?_⟩, hxbound _ le_rfl, ?_⟩
  · have ha : Aside D M i := ⟨0, center_zero hD, Nat.zero_le _, by omega⟩
    have habs : |(c i : ℝ)| = 1 := by
      rw [hval i hi]; push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
    refine ⟨?_, ?_, ?_⟩
    · unfold beta
      rw [ite_eq_left ha]
      refine err_le_of_int M c i 0 _ ?_
      rw [Int.cast_zero, sub_zero, abs_div, abs_mul, habs, mul_one, Nat.abs_cast, abs_of_pos hMR]
      refine div_le_div_of_nonneg_right ?_ hMR.le
      have h1 : i ≤ 8 * D ^ 2 := by
        have : D ≤ D ^ 2 := Nat.le_self_pow two_ne_zero D
        omega
      exact_mod_cast h1
    · rw [habs, le_div_iff₀ hDR, one_mul]
      have : D ^ 1 ≤ D ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h1 : D ≤ 32 * M := by omega
      exact_mod_cast h1
    · change c i ≠ 0
      rw [hval i hi]; exact pow_ne_zero _ (by norm_num)
  · exact (hxbound m hm).trans (div_le_div_of_nonneg_right (by norm_num) hDR.le)
  · rw [(hstate _ le_rfl).1, ite_eq_left (show 4 * D % 2 = 0 by omega), zero_div, abs_zero]
    positivity

/-- All bounds hold up to `M`. -/
lemma complete : Past D M M ∧ |vsum M (cseq D M) M| ≤ 1 / D := by
  have hML := M_large hD hM
  have hMe := Nat.even_iff.mp (center_even hD hM hbM (center_M (M := M) hD))
  obtain ⟨hP, hx, hv⟩ := initial hD hM
  have h4e : Even (4 * D) := ⟨2 * D, by ring⟩
  have hr2 : 4 * D + 2 ≤ M := by omega
  have ha : ¬ Aside D M (4 * D) := by
    rintro ⟨z, hz, h1, h2⟩
    rcases Nat.eq_zero_or_pos z with h | h
    · omega
    · have := center_sep hD hM hbM (center_zero hD) hz h
      omega
  obtain ⟨h1, h2⟩ := exit_state hD hM hbM hr2 h4e le_rfl ha hx hv hP
  exact finish hD hM hbM hβ _ _ rfl h4e le_rfl (by omega) h1 h2

end Induction

/-! ### The choice of `M` and the block lemma -/

lemma sum_beta_le {D M : ℕ} (hD : 10 ≤ D) (hM : 100 * D ^ 3 ≤ M)
    (hbM : ∀ b, 0 < b → b ≤ 2 * D → 2 * b ∣ M) :
    ∑ i ∈ range M, beta D M i
      ≤ 32 * Bsum D M + D * Zcount D M / M + 320 * (D : ℝ) ^ 5 / M := by
  classical
  have hML := M_large hD hM
  have hMR : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hMe := Nat.even_iff.mp (center_even hD hM hbM (center_M (M := M) hD))
  have hDM : D ∣ M := (dvd_mul_left D 2).trans (hbM D (by omega) (by omega))
  -- the sites set aside
  set centers := ((Icc 1 (2 * D)) ×ˢ (range (2 * D + 1))).image fun bp => bp.2 * (M / bp.1)
    with hcen
  set aside := (range M).filter (Aside D M) with has
  have hcount : #aside ≤ 40 * D ^ 3 := by
    have hsub : aside ⊆ centers.biUnion fun z => Ico (z - 4 * D) (z + 4 * D) := by
      intro i hi
      obtain ⟨_, z, hz, h1, h2⟩ := mem_filter.mp hi
      obtain ⟨hb0, hb2, hg0, hbg, hpg⟩ := center_den hD hM hz
      set g := Nat.gcd z M
      set b := M / g with hb
      set p := z / g
      refine mem_biUnion.mpr ⟨z, mem_image.mpr ⟨(b, p), mem_product.mpr
        ⟨mem_Icc.mpr ⟨hb0, hb2⟩, mem_range.mpr ?_⟩, ?_⟩, mem_Ico.mpr ⟨by omega, h2⟩⟩
      · have : p ≤ b := by
          refine Nat.le_of_mul_le_mul_right ?_ hg0
          rw [hpg, hbg]; exact hz.1
        omega
      · have : M / b = g := Nat.div_eq_of_eq_mul_right hb0 hbg.symm
        show p * (M / b) = z
        rw [this, hpg]
    have h1 : #centers ≤ (2 * D) * (2 * D + 1) := by
      refine card_image_le.trans_eq ?_
      rw [card_product, Nat.card_Icc, card_range, show 2 * D + 1 - 1 = 2 * D by omega]
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum (g := fun _ => 8 * D) fun z _ => by rw [Nat.card_Ico]; omega).trans ?_
    rw [sum_const, smul_eq_mul]
    refine (Nat.mul_le_mul_right _ h1).trans ?_
    have e1 : (2 * D) * (2 * D + 1) * (8 * D) = 32 * D ^ 3 + 16 * D ^ 2 := by ring
    have e2 : D ^ 2 * 10 ≤ D ^ 3 := by
      rw [pow_succ D 2]; exact Nat.mul_le_mul_left _ hD
    omega
  set A : ℕ → ℝ := fun i => if Aside D M i then 8 * (D : ℝ) ^ 2 / M else 0 with hA
  set S : ℕ → ℝ := fun i => if ¬ Aside D M i ∧ sel D M (i / 2) = i ∧ Nat.gcd i M < D
    then 32 / (qsite D M i : ℝ) else 0 with hS
  set U : ℕ → ℝ := fun i => if Nat.gcd i M < D then (D : ℝ) / M else 0 with hU
  have hpt : ∀ i ∈ range M, beta D M i ≤ A i + S i + U i := by
    intro i _
    have hS0 : 0 ≤ S i := by simp only [hS]; split_ifs <;> positivity
    have hU0 : 0 ≤ U i := by simp only [hU]; split_ifs <;> positivity
    unfold beta
    by_cases ha : Aside D M i
    · rw [ite_eq_left ha]
      have : A i = 8 * (D : ℝ) ^ 2 / M := ite_eq_left ha
      linarith
    have hA0 : A i = 0 := ite_eq_right ha
    rw [ite_eq_right ha, hA0, zero_add]
    by_cases hs : sel D M (i / 2) = i
    · rw [ite_eq_left hs]
      by_cases hg : Nat.gcd i M < D
      · rw [ite_eq_left hg]
        have : S i = 32 / (qsite D M i : ℝ) := ite_eq_left ⟨ha, hs, hg⟩
        linarith
      · rw [ite_eq_right hg]; linarith
    · rw [ite_eq_right hs]
      exact le_add_of_nonneg_left hS0
  have hAs : ∑ i ∈ range M, A i ≤ 320 * (D : ℝ) ^ 5 / M := by
    simp only [hA]
    rw [← sum_filter, ← has, sum_const, nsmul_eq_mul]
    have h1 : (#aside : ℝ) ≤ 40 * (D : ℝ) ^ 3 := by exact_mod_cast hcount
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    ring
  have hUs : ∑ i ∈ range M, U i = D * Zcount D M / M := by
    simp only [hU]
    rw [← sum_filter, sum_const, nsmul_eq_mul, Zcount]
    ring
  have hSs : ∑ i ∈ range M, S i ≤ 32 * Bsum D M := by
    have hsupp : ∀ i ∈ range M, ¬ Aside D M i → sel D M (i / 2) = i → Nat.gcd i M < D →
        i / 2 ∈ badPairs D M ∧ qsite D M i = Qmax D M (i / 2) := by
      intro i hi ha hs hg
      rw [mem_range] at hi
      set j := i / 2 with hj
      have hij : i = 2 * j ∨ i = 2 * j + 1 := by omega
      have hgg : Nat.gcd (2 * j) M < D ∧ Nat.gcd (2 * j + 1) M < D := by
        unfold sel at hs
        split_ifs at hs with h1 h2 h3
        · rw [hs] at h1; omega
        · rw [hs] at h2; omega
        · exact ⟨not_le.mp h1, not_le.mp h2⟩
        · exact ⟨not_le.mp h1, not_le.mp h2⟩
      have hna : ¬ Aside D M (2 * j) := by
        rcases hij with h | h
        · exact h ▸ ha
        · exact fun h' => ha (h ▸ (aside_pair hD hM hbM j).mpr h')
      refine ⟨?_, ?_⟩
      · rw [badPairs, mem_filter, mem_range]
        exact ⟨by omega, hgg.1, hgg.2, hna⟩
      · unfold sel at hs
        rw [ite_eq_right (not_le.mpr hgg.1), ite_eq_right (not_le.mpr hgg.2)] at hs
        unfold Qmax
        split_ifs at hs with h
        · rw [← hs, max_eq_left h]
        · rw [← hs, max_eq_right (not_le.mp h).le]
    have h1 : ∑ i ∈ range M, S i
        = ∑ i ∈ (range M).filter
            (fun i => ¬ Aside D M i ∧ sel D M (i / 2) = i ∧ Nat.gcd i M < D),
          32 * (1 / (Qmax D M (i / 2) : ℝ)) := by
      simp only [hS]
      rw [← sum_filter]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨h1, h2, h3, h4⟩ := mem_filter.mp hi
      rw [(hsupp i h1 h2 h3 h4).2, mul_one_div]
    rw [h1, Bsum, mul_sum]
    refine (sum_image (s := (range M).filter
      (fun i => ¬ Aside D M i ∧ sel D M (i / 2) = i ∧ Nat.gcd i M < D))
      (g := fun i => i / 2) (f := fun j => 32 * (1 / (Qmax D M j : ℝ))) ?_).symm.le.trans ?_
    · intro a ha b hb e
      have h1 := (mem_filter.mp ha).2.2.1
      have h2 := (mem_filter.mp hb).2.2.1
      have e' : a / 2 = b / 2 := e
      rw [← h1, ← h2, e']
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => by positivity
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.mp hi
    exact (hsupp i h1 h2 h3 h4).1
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  linarith

/-- **The block lemma** (statement (3) together with the bound on `x_k`). -/
theorem block_lemma (D : ℕ) (hD : 10 ≤ D) (N : ℕ) :
    ∃ M, N ≤ M ∧ Even M ∧ ∃ c : ℕ → ℤ,
      (∀ j ≤ M + 1, c j ≠ 0) ∧ (∑ j ∈ range (M + 2), c j = 0) ∧
      (∀ j ≤ M + 1, |(c j : ℝ)| ≤ 32 * M / D) ∧
      (∑ j ∈ range M, err M c j ≤ 1 / D) ∧ ∀ k ≤ M, |xsum M c k| ≤ 56 / D := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  set η : ℝ := 1 / (64 * (D : ℝ) ^ 2) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨M, hMN, hbM, hZ, hB⟩ := numbers_small D hD η hη0 (N + 100 * D ^ 3 + 1280 * D ^ 6)
  have hM : 100 * D ^ 3 ≤ M := by omega
  have hML := M_large hD hM
  have hMR : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hMe := center_even hD hM hbM (center_M (M := M) hD)
  have hβ : ∑ i ∈ range M, beta D M i ≤ 1 / D := by
    refine (sum_beta_le hD hM hbM).trans ?_
    have hD10 : (10 : ℝ) ≤ D := by exact_mod_cast hD
    have h1 : 32 * Bsum D M ≤ (1 / 4) * (1 / D) := by
      have h2 : 32 * η ≤ (1 / 4) * (1 / D) := by
        rw [hη, mul_one_div, one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left hD10 (show (0 : ℝ) ≤ 128 * D by positivity)
        linarith
      linarith
    have h3 : (D : ℝ) * Zcount D M / M ≤ (1 / 4) * (1 / D) := by
      rw [div_le_iff₀ hMR]
      refine (mul_le_mul_of_nonneg_left hZ hDR.le).trans ?_
      have e : (D : ℝ) * (η * M) = (1 / 64) * (1 / D) * M := by
        rw [hη]; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hMR.le
    have h4 : 320 * (D : ℝ) ^ 5 / M ≤ (1 / 4) * (1 / D) := by
      rw [div_le_iff₀ hMR, one_div_mul_one_div, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      have h5 : 1280 * D ^ 6 ≤ M := by omega
      have h6 : 1280 * (D : ℝ) ^ 6 ≤ M := by exact_mod_cast h5
      linarith
    have : (0 : ℝ) ≤ 1 / D := by positivity
    linarith
  obtain ⟨⟨hsites, hx⟩, hv⟩ := complete hD hM hbM hβ
  set c0 := cseq D M with hc0
  set S : ℤ := ∑ i ∈ range M, c0 i with hS
  set a : ℤ := if S = -1 then 2 else 1 with ha
  set c : ℕ → ℤ := fun j => if j < M then c0 j else if j = M then a else -S - a with hc
  have hclt : ∀ j < M, c j = c0 j := fun j hj => ite_eq_left hj
  have hcM : c M = a := by simp [hc]
  have hcM1 : c (M + 1) = -S - a := by
    simp only [hc]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have ha0 : a ≠ 0 ∧ -S - a ≠ 0 ∧ 0 < a ∧ a ≤ 2 := by
    rw [ha]; split_ifs <;> omega
  have hSb : |(S : ℝ)| ≤ M / D := by
    have e : (S : ℝ) = M * vsum M c0 M := by
      rw [vsum, hS, Int.cast_sum]; field_simp
    rw [e, abs_mul, abs_of_pos hMR]
    exact (mul_le_mul_of_nonneg_left hv hMR.le).trans_eq (by ring)
  have hbig : (2 : ℝ) + M / D ≤ 32 * M / D := by
    rw [le_div_iff₀ hDR, add_mul, div_mul_cancel₀ _ hDR.ne']
    have h1 : 2 * D ≤ M := by omega
    have h2 : 2 * (D : ℝ) ≤ M := by exact_mod_cast h1
    linarith
  have haR : |(a : ℝ)| ≤ 2 := by
    rw [abs_of_pos (by exact_mod_cast ha0.2.2.1)]
    exact_mod_cast ha0.2.2.2
  have hMD0 : (0 : ℝ) ≤ M / D := by positivity
  have hcase : ∀ j ≤ M + 1, j < M ∨ j = M ∨ j = M + 1 := fun j hj => by omega
  refine ⟨M, by omega, hMe, c, fun j hj => ?_, ?_, fun j hj => ?_, ?_, fun k hk => ?_⟩
  · rcases hcase j hj with h | rfl | rfl
    · rw [hclt j h]; exact (hsites j h).2.2
    · rw [hcM]; exact ha0.1
    · rw [hcM1]; exact ha0.2.1
  · rw [sum_range_succ, sum_range_succ, hcM, hcM1,
      sum_congr rfl fun j hj => hclt j (mem_range.mp hj), ← hS]
    ring
  · rcases hcase j hj with h | rfl | rfl
    · rw [hclt j h]; exact (hsites j h).2.1
    · rw [hcM]; linarith
    · rw [hcM1]
      push_cast
      refine le_trans ?_ hbig
      have := abs_sub (-(S : ℝ)) a
      rw [abs_neg] at this
      linarith
  · refine le_trans (sum_le_sum fun j hj => ?_) hβ
    have h := mem_range.mp hj
    have : err M c j = err M c0 j := by unfold err; rw [hclt j h]
    rw [this]
    exact (hsites j h).1
  · have : xsum M c k = xsum M c0 k := by
      unfold xsum
      congr 1
      exact sum_congr rfl fun j hj => by
        rw [hclt j (lt_of_lt_of_le (mem_range.mp hj) hk)]
    rw [this]
    exact hx k hk

end ErdosHananiSignedCesaro
