import Conjectures.ErdosReddyRational.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Newman's rational approximation of `|u|`, and the weighted estimate (11)

`exists_newman` is Newman's product construction. `exists_weighted` is (11): a continuous,
compactly supported spline `φ` has, for every `0 < d ≤ 1`, a real rational approximant `r`
without real poles, of degree at most `C (1 + log (1/d))²`, with
`|φ u - r u| ≤ d / (1 + |u|)²` on the whole line.
-/

open Polynomial Set Real

namespace ErdosReddyRational

/-- The grid point `exp(-j/√m)` of Newman's product. -/
noncomputable def node (m j : ℕ) : ℝ := Real.exp (-(j / √m))

/-- Newman's product `∏_{j<m} (u + exp(-j/√m))`. -/
noncomputable def newmanP (m : ℕ) : ℝ[X] := ∏ j ∈ Finset.range m, (X + C (node m j))

/-- Newman's rational function `u (P(u) - P(-u)) / (P(u) + P(-u))`. -/
noncomputable def newmanD (m : ℕ) (u : ℝ) : ℝ :=
  u * ((newmanP m).eval u - (newmanP m).eval (-u)) /
    ((newmanP m).eval u + (newmanP m).eval (-u))

lemma node_pos (m j : ℕ) : 0 < node m j := Real.exp_pos _

lemma node_le_one (m j : ℕ) : node m j ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

lemma eval_newmanP (m : ℕ) (u : ℝ) :
    (newmanP m).eval u = ∏ j ∈ Finset.range m, (u + node m j) := by
  simp [newmanP, eval_prod]

lemma eval_newmanP_neg {m : ℕ} (hm : Even m) (u : ℝ) :
    (newmanP m).eval (-u) = ∏ j ∈ Finset.range m, (u - node m j) := by
  rw [eval_newmanP]
  have : ∀ j, -u + node m j = -1 * (u - node m j) := fun j => by ring
  simp_rw [this]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hm.neg_one_pow, one_mul]

lemma abs_newmanP_neg_le {m : ℕ} (hm : Even m) {u : ℝ} (hu : 0 ≤ u) :
    |(newmanP m).eval (-u)| ≤ (newmanP m).eval u := by
  rw [eval_newmanP_neg hm, eval_newmanP, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => ?_
  have := node_pos m j
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma newman_den_pos {m : ℕ} (hm : Even m) (h0 : m ≠ 0) (u : ℝ) :
    0 < (newmanP m).eval u + (newmanP m).eval (-u) := by
  have key : ∀ u : ℝ, 0 ≤ u → 0 < (newmanP m).eval u + (newmanP m).eval (-u) := by
    intro u hu
    have hP : 0 < (newmanP m).eval u := by
      rw [eval_newmanP]
      exact Finset.prod_pos fun j _ => add_pos_of_nonneg_of_pos hu (node_pos m j)
    have hlt : |(newmanP m).eval (-u)| < (newmanP m).eval u ∨ u = 0 := by
      rcases hu.eq_or_lt with h | h
      · exact Or.inr h.symm
      refine Or.inl ?_
      rw [eval_newmanP_neg hm, eval_newmanP, Finset.abs_prod]
      have hlt : ∀ j, |u - node m j| < u + node m j := fun j => by
        have := node_pos m j
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      by_cases hz : ∃ j ∈ Finset.range m, |u - node m j| = 0
      · obtain ⟨j, hj, hj0⟩ := hz
        rw [Finset.prod_eq_zero hj hj0]
        exact Finset.prod_pos fun j _ => add_pos h (node_pos m j)
      · push Not at hz
        refine Finset.prod_lt_prod₀ (fun j hj => lt_of_le_of_ne (abs_nonneg _) (hz j hj).symm)
          (fun j _ => (hlt j).le) ⟨0, Finset.mem_range.2 (Nat.pos_of_ne_zero h0), hlt 0⟩
    rcases hlt with h | h
    · have := neg_abs_le ((newmanP m).eval (-u))
      linarith
    · subst h
      rw [neg_zero]
      linarith
  rcases le_total 0 u with h | h
  · exact key u h
  · have := key (-u) (neg_nonneg.2 h)
    rwa [neg_neg, add_comm] at this

lemma newmanD_neg (m : ℕ) (u : ℝ) : newmanD m (-u) = newmanD m u := by
  unfold newmanD
  rw [neg_neg, add_comm ((newmanP m).eval (-u))]
  ring

lemma newmanD_abs (m : ℕ) (u : ℝ) : newmanD m u = newmanD m |u| := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, newmanD_neg]

lemma isRat_newmanD {m : ℕ} (hm : Even m) (h0 : m ≠ 0) : IsRat univ (m + 1) (newmanD m) := by
  have hP : (newmanP m).natDegree ≤ m := by
    refine (natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => (natDegree_X_add_C (node m j)).le).trans ?_
    simp
  have hPn : ((newmanP m).comp (-X)).natDegree ≤ m := by
    refine natDegree_comp_le.trans ?_
    rw [natDegree_neg, natDegree_X, mul_one]
    exact hP
  have he : ∀ u : ℝ, ((newmanP m).comp (-X)).eval u = (newmanP m).eval (-u) := fun u => by
    simp [eval_comp]
  refine ⟨X * (newmanP m - (newmanP m).comp (-X)), newmanP m + (newmanP m).comp (-X),
    ?_, ?_, fun u _ => ?_⟩
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_X, add_comm]
    exact Nat.add_le_add_right ((natDegree_sub_le _ _).trans (max_le hP hPn)) 1
  · exact ((natDegree_add_le _ _).trans (max_le hP hPn)).trans (Nat.le_succ m)
  · simp only [eval_add, eval_mul, eval_sub, eval_X, he]
    exact ⟨(newman_den_pos hm h0 u).ne', rfl⟩

/-- `θ = (e-1)/(e+1) = tanh(1/2)`. -/
noncomputable def theta : ℝ := (Real.exp 1 - 1) / (Real.exp 1 + 1)

lemma theta_pos : 0 < theta := by
  have := Real.exp_one_gt_d9
  exact div_pos (by linarith) (by linarith)

lemma theta_lt_one : theta < 1 := by
  have := Real.exp_pos 1
  rw [theta, div_lt_one (by linarith)]
  linarith

lemma factor_le_theta {m j : ℕ} {u : ℝ} (hu : 0 < u) (h : |(j : ℝ) / √m + Real.log u| ≤ 1) :
    |u - node m j| ≤ theta * (u + node m j) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have he := Real.exp_pos 1
  have hn := node_pos m j
  have a1 : node m j ≤ Real.exp 1 * u := by
    rw [node]
    conv_rhs => rw [← Real.exp_log hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have a2 : u ≤ Real.exp 1 * node m j := by
    rw [node, ← Real.exp_add]
    conv_lhs => rw [← Real.exp_log hu]
    exact Real.exp_le_exp.2 (by linarith)
  rw [theta, div_mul_eq_mul_div, le_div_iff₀ (by linarith), ← abs_of_pos
    (show (0 : ℝ) < Real.exp 1 + 1 by linarith), ← abs_mul]
  refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith

/-- The error of Newman's construction. -/
lemma abs_newmanD_sub {m : ℕ} (hm : Even m) (h16 : 16 ≤ m) {u : ℝ} (hu : |u| ≤ 1) :
    abs (newmanD m u - |u|) ≤ (Real.exp 1 + 2 / (1 - theta) / theta) * theta ^ √m := by
  have h0 : m ≠ 0 := by omega
  have hθ0 := theta_pos
  have hθ1 := theta_lt_one
  have hsq : (4 : ℝ) ≤ √m := by
    have : (16 : ℝ) ≤ m := by exact_mod_cast h16
    rw [show (4 : ℝ) = √16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt this
  have hsq0 : (0 : ℝ) < √m := by linarith
  have hmm : (m : ℝ) / √m = √m := by rw [Real.div_sqrt]
  rw [newmanD_abs]
  set v := |u| with hv
  have hv0 : 0 ≤ v := abs_nonneg _
  have hP : 0 < (newmanP m).eval v := by
    rw [eval_newmanP]
    exact Finset.prod_pos fun j _ => add_pos_of_nonneg_of_pos hv0 (node_pos m j)
  set q := (newmanP m).eval (-v) / (newmanP m).eval v with hq
  have hD : newmanD m v = v * (1 - q) / (1 + q) := by
    have hden := newman_den_pos hm h0 v
    have h1 : 1 + q = ((newmanP m).eval v + (newmanP m).eval (-v)) / (newmanP m).eval v := by
      rw [hq]; field_simp
    have h2 : 1 - q = ((newmanP m).eval v - (newmanP m).eval (-v)) / (newmanP m).eval v := by
      rw [hq]; field_simp
    rw [newmanD, h1, h2]
    field_simp
  have hq1 : 0 < 1 + q := by
    have : 1 + q = ((newmanP m).eval v + (newmanP m).eval (-v)) / (newmanP m).eval v := by
      rw [hq]; field_simp
    rw [this]
    exact div_pos (newman_den_pos hm h0 v) hP
  have hdiff : newmanD m v - v = -(2 * v * q) / (1 + q) := by
    rw [hD]; field_simp; ring
  have hCθ : 0 ≤ theta ^ √m := (Real.rpow_pos_of_pos hθ0 _).le
  have h2θ : 0 ≤ 2 / (1 - theta) / theta := by
    have : 0 < 1 - theta := by linarith
    positivity
  rcases lt_or_ge v (Real.exp (-((m - 1 : ℝ) / √m))) with hsmall | hbig
  · have hq0 : 0 ≤ q := by
      refine div_nonneg ?_ hP.le
      have : (newmanP m).eval (-v) = ∏ j ∈ Finset.range m, (node m j - v) := by
        rw [eval_newmanP]
        exact Finset.prod_congr rfl fun j _ => by ring
      rw [this]
      refine Finset.prod_nonneg fun j hj => sub_nonneg.2 (hsmall.le.trans ?_)
      rw [node]
      refine Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right ?_ hsq0.le))
      have : j + 1 ≤ m := Finset.mem_range.1 hj
      have : (j : ℝ) + 1 ≤ m := by exact_mod_cast this
      linarith
    have hq2 : q ≤ 1 := by
      rw [hq, div_le_one hP]
      exact (le_abs_self _).trans (abs_newmanP_neg_le hm hv0)
    have h1 : abs (newmanD m v - v) ≤ v := by
      rw [hdiff, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos hq1,
        div_le_iff₀ hq1]
      nlinarith [mul_le_mul_of_nonneg_left hq2 hv0]
    have h2 : Real.exp (-((m - 1 : ℝ) / √m)) ≤ Real.exp 1 * theta ^ √m := by
      have h3 : Real.exp (-1) ≤ theta := by
        rw [theta, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _)
          (by have := Real.exp_pos 1; linarith)]
        have := Real.exp_one_gt_d9
        nlinarith
      have h4 : Real.exp (-√m) ≤ theta ^ √m := by
        have := Real.rpow_le_rpow (Real.exp_pos _).le h3 hsq0.le
        rwa [← Real.exp_mul, neg_one_mul] at this
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (Real.exp_pos 1).le)
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [sub_div, hmm]
      have : 1 / √m ≤ 1 := (div_le_one hsq0).2 (by linarith)
      linarith
    refine (h1.trans (hsmall.le.trans h2)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h2θ) hCθ
  · have hv1 : v ≤ 1 := hu
    have hvpos : 0 < v := lt_of_lt_of_le (Real.exp_pos _) hbig
    set L := -Real.log v with hL
    have hL0 : 0 ≤ L := neg_nonneg.2 (Real.log_nonpos hv0 hv1)
    have hLm : L ≤ (m - 1 : ℝ) / √m := by
      have := Real.log_le_log (Real.exp_pos _) hbig
      rw [Real.log_exp] at this
      linarith
    set s := ⌊√m⌋₊ with hs
    have hs1 : (s : ℝ) ≤ √m := Nat.floor_le hsq0.le
    have hs2 : √m < s + 1 := Nat.lt_floor_add_one _
    have hsm : (√m) * √m = m := Real.mul_self_sqrt (by positivity)
    have hex : ∃ t : ℕ, t + s ≤ m ∧ ∀ i < s, |((t + i : ℕ) : ℝ) / √m + Real.log v| ≤ 1 := by
      have main : ∀ x : ℝ, 0 ≤ x → x + √m ≤ m - 1 → (L - 1) * √m ≤ x → x + √m ≤ (L + 1) * √m →
          ∃ t : ℕ, t + s ≤ m ∧ ∀ i < s, |((t + i : ℕ) : ℝ) / √m + Real.log v| ≤ 1 := by
        intro x hx hxm hlo hhi
        set t := ⌈x⌉₊ with ht
        have t1 : x ≤ t := Nat.le_ceil _
        have t2 : (t : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
        have hts : (t : ℝ) + s ≤ m := by linarith
        refine ⟨t, by exact_mod_cast hts, fun i hi => ?_⟩
        have hi' : (i : ℝ) + 1 ≤ s := by exact_mod_cast hi
        have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        have e : Real.log v = -L := by rw [hL, neg_neg]
        rw [e, abs_le]
        push_cast
        have a1 : L - 1 ≤ ((t : ℝ) + i) / √m := by
          rw [le_div_iff₀ hsq0]; linarith
        have a2 : ((t : ℝ) + i) / √m ≤ L + 1 := by
          rw [div_le_iff₀ hsq0]; linarith
        constructor <;> linarith
      have hLs : L * √m ≤ m - 1 := by
        rw [le_div_iff₀ hsq0] at hLm; exact hLm
      have h2s : 2 * √m ≤ m - 1 := by nlinarith
      by_cases hc : L * √m + √m ≤ m - 1
      · exact main (L * √m) (mul_nonneg hL0 hsq0.le) hc (by nlinarith) (by linarith)
      · push Not at hc
        exact main (L * √m - √m) (by linarith) (by linarith) (by linarith) (by nlinarith)
    obtain ⟨t, hts, hclose⟩ := hex
    have hfac : ∀ j, |v - node m j| / (v + node m j) ≤ 1 := by
      intro j
      have := node_pos m j
      rw [div_le_one (by positivity)]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hfac0 : ∀ j, 0 ≤ |v - node m j| / (v + node m j) := fun j =>
      div_nonneg (abs_nonneg _) (add_nonneg hv0 (node_pos m j).le)
    have habsq : |q| ≤ theta ^ s := by
      have e : |q| = ∏ j ∈ Finset.range m, |v - node m j| / (v + node m j) := by
        rw [hq, abs_div, abs_of_pos hP, eval_newmanP_neg hm, eval_newmanP, Finset.abs_prod,
          Finset.prod_div_distrib]
      have hsub : Finset.Ico t (t + s) ⊆ Finset.range m := fun j hj => by
        rw [Finset.mem_Ico] at hj
        exact Finset.mem_range.2 (by omega)
      rw [e, ← Finset.prod_sdiff hsub]
      refine le_trans (mul_le_of_le_one_left (Finset.prod_nonneg fun j _ => hfac0 j)
        (Finset.prod_le_one₀ (fun j _ => hfac0 j) fun j _ => hfac j)) ?_
      have : theta ^ s = ∏ _j ∈ Finset.Ico t (t + s), theta := by
        rw [Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
      rw [this]
      refine Finset.prod_le_prod₀ (fun j _ => hfac0 j) fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj.1
      rw [div_le_iff₀ (add_pos hvpos (node_pos _ _))]
      exact factor_le_theta hvpos (hclose i (by omega))
    have hs0 : s ≠ 0 := by
      have : 1 ≤ s := Nat.le_floor (by push_cast; linarith)
      omega
    have hθs : theta ^ s ≤ theta := pow_le_of_le_one hθ0.le hθ1.le hs0
    have hqlow : 1 - theta ≤ 1 + q := by
      have := neg_abs_le q
      linarith
    have h1θ : 0 < 1 - theta := by linarith
    have h1 : abs (newmanD m v - v) ≤ 2 / (1 - theta) * theta ^ s := by
      rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_pos hq1, abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ 2 * v), div_le_iff₀ hq1]
      calc 2 * v * |q| ≤ 2 * 1 * theta ^ s := by gcongr
        _ = 2 / (1 - theta) * theta ^ s * (1 - theta) := by field_simp
        _ ≤ 2 / (1 - theta) * theta ^ s * (1 + q) := by
          refine mul_le_mul_of_nonneg_left hqlow ?_
          have := pow_pos hθ0 s
          positivity
    have h2 : theta ^ s ≤ theta ^ √m / theta := by
      rw [le_div_iff₀ hθ0, ← pow_succ, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1.le ?_
      push_cast
      exact hs2.le
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans ?_
    rw [show 2 / (1 - theta) * (theta ^ √m / theta) = 2 / (1 - theta) / theta * theta ^ √m by ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.exp_pos 1).le) hCθ

/-- **Newman's theorem** in the form used here. There are constants `C > 0` and `0 < θ < 1`
such that for every even `m ≥ 16` the rational function `newmanD m`, of degree at most `m+1`
and without real poles, is within `C θ^√m` of `|u|` on `[-1, 1]` and satisfies
`|D u| ≤ (C + 1) (1 + |u|)` everywhere. -/
theorem exists_newman : ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧ ∀ m : ℕ, Even m → 16 ≤ m →
    IsRat univ (m + 1) (newmanD m) ∧ (∀ u : ℝ, |u| ≤ 1 → abs (newmanD m u - |u|) ≤ C * θ ^ √m) ∧
      ∀ u : ℝ, |newmanD m u| ≤ (C + 1) * (1 + |u|) := by
  set C := Real.exp 1 + 2 / (1 - theta) / theta with hC
  have hθ0 := theta_pos
  have hθ1 := theta_lt_one
  have hC0 : 0 < C := by
    have : 0 < 1 - theta := by linarith
    have := Real.exp_pos 1
    positivity
  refine ⟨C, theta, hC0, hθ0, hθ1, fun m hm h16 => ?_⟩
  have h0 : m ≠ 0 := by omega
  refine ⟨isRat_newmanD hm h0, fun u hu => abs_newmanD_sub hm h16 hu, fun u => ?_⟩
  have hu0 := abs_nonneg u
  rcases le_total |u| 1 with h | h
  · have h1 := abs_newmanD_sub hm h16 h
    have h2 : theta ^ √m ≤ 1 := Real.rpow_le_one hθ0.le hθ1.le (Real.sqrt_nonneg _)
    have h3 : abs (newmanD m u - |u|) ≤ C :=
      h1.trans (mul_le_of_le_one_right hC0.le h2)
    have h4 := abs_sub_abs_le_abs_sub (newmanD m u) |u|
    rw [abs_abs] at h4
    nlinarith
  · have hle : |newmanD m u| ≤ |u| := by
      rw [newmanD_abs]
      set v := |u| with hv
      have hP : 0 < (newmanP m).eval v := by
        rw [eval_newmanP]
        exact Finset.prod_pos fun j _ => add_pos_of_nonneg_of_pos hu0 (node_pos m j)
      have hneg : 0 ≤ (newmanP m).eval (-v) := by
        rw [eval_newmanP_neg hm]
        exact Finset.prod_nonneg fun j _ => sub_nonneg.2 ((node_le_one m j).trans h)
      have hle := (le_abs_self _).trans (abs_newmanP_neg_le hm hu0)
      rw [newmanD, abs_div, abs_mul, abs_of_nonneg hu0, abs_of_nonneg (sub_nonneg.2 hle),
        abs_of_pos (newman_den_pos hm h0 v), div_le_iff₀ (newman_den_pos hm h0 v)]
      exact mul_le_mul_of_nonneg_left (by linarith) hu0
    refine hle.trans ?_
    nlinarith

/-! ## Splines and the weighted estimate (11) -/

/-- `p` on `[a, ∞)` and zero to the left of `a`. -/
noncomputable def trunc (p : ℝ[X]) (a u : ℝ) : ℝ := if a ≤ u then p.eval u else 0

/-- A compactly supported continuous spline: a finite sum of polynomials cut off at break
points where they vanish, supported in `[-A, A]`. -/
def IsSpline (A : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∃ l : List (ℝ × ℝ[X]), (∀ t ∈ l, |t.1| ≤ A ∧ t.2.eval t.1 = 0) ∧
    (∀ u, φ u = (l.map fun t => trunc t.2 t.1 u).sum) ∧ ∀ u, A < |u| → φ u = 0

lemma exists_eval_bound (p : ℝ[X]) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |p.eval u| ≤ M * (1 + |u|) ^ p.natDegree := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun u => ?_⟩
  rw [p.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : (1 : ℝ) ≤ 1 + |u| := by linarith [abs_nonneg u]
  exact (pow_le_pow_left₀ (abs_nonneg u) (by linarith) i).trans
    (pow_le_pow_right₀ h1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

/-- The approximation of a spline before the rational cutoff. -/
lemma exists_spline_approx {A : ℝ} (hA : 1 ≤ A) {C θ : ℝ} (hC : 0 < C)
    (hN : ∀ m : ℕ, Even m → 16 ≤ m →
      IsRat univ (m + 1) (newmanD m) ∧ (∀ u : ℝ, |u| ≤ 1 → abs (newmanD m u - |u|) ≤ C * θ ^ √m) ∧
      ∀ u : ℝ, |newmanD m u| ≤ (C + 1) * (1 + |u|))
    (l : List (ℝ × ℝ[X])) (hl : ∀ t ∈ l, |t.1| ≤ A ∧ t.2.eval t.1 = 0) (hθ : 0 < θ) :
    ∃ (C1 : ℝ) (q c : ℕ), 0 ≤ C1 ∧ ∀ m : ℕ, Even m → 16 ≤ m → ∃ U : ℝ → ℝ,
      IsRat univ (c * (m + 1)) U ∧
      (∀ u : ℝ, |u| ≤ 4 * A → |(l.map fun t => trunc t.2 t.1 u).sum - U u| ≤ C1 * θ ^ √m) ∧
      ∀ u : ℝ, |U u| ≤ C1 * (1 + |u|) ^ q := by
  have h5A : 0 < 5 * A := by linarith
  induction l with
  | nil =>
    exact ⟨0, 0, 0, le_rfl, fun m _ _ => ⟨fun _ => 0, IsRat.const 0, by simp, by simp⟩⟩
  | cons t l ih =>
    obtain ⟨C1, q, c, hC1, ih⟩ := ih fun s hs => hl s (List.mem_cons_of_mem _ hs)
    obtain ⟨hta, ht0⟩ := hl t List.mem_cons_self
    obtain ⟨P, hP⟩ : ∃ P, t.2 = (X - Polynomial.C t.1) * P := dvd_iff_isRoot.2 ht0
    obtain ⟨M, hM0, hM⟩ := exists_eval_bound P
    set d := P.natDegree with hd
    set E1 := M * (1 + 4 * A) ^ d * (5 * A * C / 2) with hE1
    set E2 := M * (A + A + 5 * A * ((C + 1) * 2)) with hE2
    have hA0 : 0 ≤ A := by linarith
    have hE1' : 0 ≤ E1 := by positivity
    have hE2' : 0 ≤ E2 := by positivity
    refine ⟨C1 + E1 + E2, max q (d + 1), d + 1 + 1 + c, by positivity, fun m hm h16 => ?_⟩
    obtain ⟨U, hU, hUe, hUb⟩ := ih m hm h16
    obtain ⟨hrat, herr, hbd⟩ := hN m hm h16
    set D : ℝ → ℝ := fun u => newmanD m ((5 * A)⁻¹ * u + -(t.1 / (5 * A))) with hD
    have hDarg : ∀ u : ℝ, (5 * A)⁻¹ * u + -(t.1 / (5 * A)) = (u - t.1) / (5 * A) :=
      fun u => by field_simp; ring
    set V : ℝ → ℝ := fun u => P.eval u * ((1 / 2) * ((u - t.1) + 5 * A * D u)) with hV
    have hVrat : IsRat univ ((d + 1 + 1) * (m + 1)) V := by
      have h1 : IsRat univ (m + 1) D :=
        hrat.comp_affine _ _ fun _ _ => mem_univ _
      have h2 : IsRat univ 1 (fun u : ℝ => u - t.1) := IsRat.id.sub_const _
      have h3 := (h2.add (h1.const_mul (5 * A))).const_mul (1 / 2)
      have h4 := (IsRat.poly (S := univ) P le_rfl).mul h3
      exact h4.mono (by nlinarith [Nat.zero_le (d * m)])
    refine ⟨fun u => V u + U u, ?_, fun u hu => ?_, fun u => ?_⟩
    · exact (hVrat.add hU).mono (by rw [← add_mul])
    · have harg : |(u - t.1) / (5 * A)| ≤ 1 := by
        rw [abs_div, abs_of_pos h5A, div_le_one h5A]
        exact (abs_sub _ _).trans (by linarith)
      have htr : trunc t.2 t.1 u = P.eval u * ((1 / 2) * ((u - t.1) + |u - t.1|)) := by
        unfold trunc
        split_ifs with h
        · rw [hP, abs_of_nonneg (sub_nonneg.2 h)]
          simp only [eval_mul, eval_sub, eval_X, eval_C]
          ring
        · rw [abs_of_neg (sub_neg.2 (not_le.1 h))]
          ring
      have hDe : abs (|u - t.1| - 5 * A * D u) ≤ 5 * A * C * θ ^ √m := by
        have h1 := herr _ harg
        rw [abs_div, abs_of_pos h5A] at h1
        have e : |u - t.1| - 5 * A * D u
            = -(5 * A) * (newmanD m ((u - t.1) / (5 * A)) - |u - t.1| / (5 * A)) := by
          rw [hD]; simp only [hDarg]; field_simp; ring
        rw [e, abs_mul, abs_neg, abs_of_pos h5A, mul_assoc (5 * A)]
        exact mul_le_mul_of_nonneg_left h1 h5A.le
      have h1 : |trunc t.2 t.1 u - V u| ≤ E1 * θ ^ √m := by
        have e : trunc t.2 t.1 u - V u = P.eval u * ((1 / 2) * (|u - t.1| - 5 * A * D u)) := by
          rw [htr, hV]; ring
        rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hE1]
        have h2 : |P.eval u| ≤ M * (1 + 4 * A) ^ d := by
          refine (hM u).trans (mul_le_mul_of_nonneg_left ?_ hM0)
          exact pow_le_pow_left₀ (by positivity) (by linarith) d
        have := mul_le_mul h2 (mul_le_mul_of_nonneg_left hDe (by norm_num : (0 : ℝ) ≤ 1 / 2))
          (by positivity) (by positivity)
        refine this.trans (le_of_eq (by ring))
      have h2 := hUe u hu
      rw [List.map_cons, List.sum_cons]
      have e : trunc t.2 t.1 u + (l.map fun s => trunc s.2 s.1 u).sum - (V u + U u)
          = (trunc t.2 t.1 u - V u) + ((l.map fun s => trunc s.2 s.1 u).sum - U u) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      have h3 : 0 ≤ θ ^ √m := (Real.rpow_pos_of_pos hθ _).le
      nlinarith [mul_nonneg hE2' h3]
    · have hu0 := abs_nonneg u
      have h1u : (1 : ℝ) ≤ 1 + |u| := by linarith
      have hDb : |D u| ≤ (C + 1) * 2 * (1 + |u|) := by
        have h1 := hbd ((u - t.1) / (5 * A))
        have h2 : |(u - t.1) / (5 * A)| ≤ 1 + |u| := by
          rw [abs_div, abs_of_pos h5A, div_le_iff₀ h5A]
          refine (abs_sub _ _).trans ?_
          nlinarith [mul_nonneg hu0 hA0]
        rw [hD]; simp only [hDarg]
        refine h1.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hVb : |V u| ≤ E2 * (1 + |u|) ^ (d + 1) := by
        have h2 : |(1 / 2) * ((u - t.1) + 5 * A * D u)|
            ≤ (A + A + 5 * A * ((C + 1) * 2)) * (1 + |u|) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have h3 : |u - t.1| ≤ |u| + A := (abs_sub _ _).trans (by linarith)
          have h4 : |5 * A * D u| ≤ 5 * A * ((C + 1) * 2 * (1 + |u|)) := by
            rw [abs_mul, abs_of_pos h5A]
            exact mul_le_mul_of_nonneg_left hDb h5A.le
          have h5 := (abs_add_le (u - t.1) (5 * A * D u)).trans (add_le_add h3 h4)
          have h6 : |u| + A ≤ (A + A) * (1 + |u|) := by
            nlinarith [mul_nonneg hu0 (show (0 : ℝ) ≤ A + A - 1 by linarith)]
          nlinarith [abs_nonneg ((u - t.1) + 5 * A * D u)]
        rw [hV]; simp only
        rw [abs_mul, hE2, pow_succ]
        refine (mul_le_mul (hM u) h2 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
      have hp1 : (1 + |u|) ^ (d + 1) ≤ (1 + |u|) ^ max q (d + 1) :=
        pow_le_pow_right₀ h1u (le_max_right _ _)
      have hp2 : (1 + |u|) ^ q ≤ (1 + |u|) ^ max q (d + 1) :=
        pow_le_pow_right₀ h1u (le_max_left _ _)
      refine (abs_add_le _ _).trans ((add_le_add (hVb.trans (mul_le_mul_of_nonneg_left hp1 hE2'))
        ((hUb u).trans (mul_le_mul_of_nonneg_left hp2 hC1))).trans ?_)
      have h3 : (0 : ℝ) ≤ (1 + |u|) ^ max q (d + 1) := by positivity
      nlinarith [mul_nonneg hE1' h3]

set_option maxHeartbeats 1000000 in
-- one long estimate over three regions of the line
/-- The weighted estimate (11), for a spline in the sense of `IsSpline`. -/
theorem exists_weighted {A : ℝ} (hA : 1 ≤ A) {φ : ℝ → ℝ} (hφ : IsSpline A φ) :
    ∃ Cφ : ℝ, 0 < Cφ ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → ∃ (n : ℕ) (r : ℝ → ℝ), IsRat univ n r ∧
      (n : ℝ) ≤ Cφ * (1 + Real.log (1 / d)) ^ 2 ∧
      ∀ u : ℝ, |φ u - r u| ≤ d / (1 + |u|) ^ 2 := by
  obtain ⟨l, hl, hφl, hsupp⟩ := hφ
  obtain ⟨C, θ, hC, hθ0, hθ1, hN⟩ := exists_newman
  obtain ⟨C1, q, c, hC1, happ⟩ := exists_spline_approx hA hC hN l hl hθ0
  have hA0 : 0 < A := by linarith
  set K1 := C1 * (1 + 4 * A) ^ 2 with hK1
  set K2 := C1 * (1 + A) ^ q * (1 + 4 * A) ^ 2 with hK2
  set K3 := C1 * 2 ^ (q + 2) * (4 * A) ^ (q + 2) with hK3
  set C3 := K1 + K2 + K3 + 1 with hC3
  have hK10 : 0 ≤ K1 := by positivity
  have hK20 : 0 ≤ K2 := by positivity
  have hK30 : 0 ≤ K3 := by positivity
  have hC30 : 1 ≤ C3 := by rw [hC3]; linarith
  set γ := -Real.log θ with hγ
  have hγ0 : 0 < γ := neg_pos.2 (Real.log_neg hθ0 hθ1)
  set β := (Real.log C3 + 1) / γ + (Real.log C3 + 1) with hβ
  have hlogC3 : 0 ≤ Real.log C3 := Real.log_nonneg hC30
  have hβ0 : 0 ≤ β := by positivity
  set M0 : ℕ := 16 + (q + 2) with hM0
  set Cm : ℝ := M0 + 2 * β ^ 2 + 4 with hCm
  refine ⟨(c + 2) * (2 * Cm), by positivity, fun d hd hd1 => ?_⟩
  set ℓ := Real.log (1 / d) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  set X0 : ℝ := β ^ 2 * (1 + ℓ) ^ 2 with hX0
  set h : ℕ := M0 + ⌈X0⌉₊ with hh
  set m : ℕ := 2 * h with hm
  have hmeven : Even m := ⟨h, by omega⟩
  have hm16 : 16 ≤ m := by omega
  have hmq : q + 2 ≤ m := by omega
  obtain ⟨U, hU, hUe, hUb⟩ := happ m hmeven hm16
  set W : ℝ → ℝ := fun u => (1 + (u / (2 * A)) ^ m)⁻¹ with hW
  have hden : ∀ u : ℝ, 0 < 1 + (u / (2 * A)) ^ m := fun u => by
    have := hmeven.pow_nonneg (u / (2 * A))
    linarith
  have hWrat : IsRat univ m W := by
    have h1 : IsRat univ m (fun u : ℝ => 1 + (u / (2 * A)) ^ m) := by
      have h2 := IsRat.poly (S := univ) (n := m) (1 + (Polynomial.C (2 * A)⁻¹ * X) ^ m) (by
        refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
        refine natDegree_pow_le.trans ?_
        have : (Polynomial.C (2 * A)⁻¹ * X : ℝ[X]).natDegree ≤ 1 :=
          (natDegree_C_mul_le _ _).trans natDegree_X_le
        exact (Nat.mul_le_mul_left _ this).trans (mul_one m).le)
      refine h2.congr fun u _ => ?_
      simp only [eval_add, eval_one, eval_pow, eval_mul, eval_C, eval_X]
      rw [div_eq_inv_mul]
    exact h1.inv fun u _ => (hden u).ne'
  have hW0 : ∀ u, 0 ≤ W u := fun u => (inv_pos.2 (hden u)).le
  have hW1 : ∀ u, W u ≤ 1 := fun u => by
    refine inv_le_one_of_one_le₀ ?_
    have := hmeven.pow_nonneg (u / (2 * A))
    linarith
  refine ⟨c * (m + 1) + m, fun u => U u * W u, hU.mul hWrat, ?_, fun u => ?_⟩
  · have hX00 : 0 ≤ X0 := by positivity
    have hceil := Nat.ceil_lt_add_one hX00
    have h1ℓ : (1 : ℝ) ≤ (1 + ℓ) ^ 2 := one_le_pow₀ (by linarith)
    have hmR : (m : ℝ) + 1 ≤ 2 * Cm * (1 + ℓ) ^ 2 := by
      have e : (m : ℝ) = 2 * ((M0 : ℝ) + ⌈X0⌉₊) := by rw [hm, hh]; push_cast; ring
      have hM00 : (0 : ℝ) ≤ M0 := Nat.cast_nonneg _
      rw [e, hCm]
      rw [hX0] at hceil ⊢
      nlinarith [mul_le_mul_of_nonneg_left h1ℓ (show (0 : ℝ) ≤ 2 * M0 + 8 by positivity),
        mul_nonneg (sq_nonneg β) (sq_nonneg (1 + ℓ))]
    have hnat : c * (m + 1) + m ≤ (c + 2) * (m + 1) := by nlinarith
    calc ((c * (m + 1) + m : ℕ) : ℝ) ≤ ((c + 2) * (m + 1) : ℕ) := by exact_mod_cast hnat
      _ = (c + 2) * ((m : ℝ) + 1) := by push_cast; ring
      _ ≤ (c + 2) * (2 * Cm * (1 + ℓ) ^ 2) := mul_le_mul_of_nonneg_left hmR (by positivity)
      _ = (c + 2) * (2 * Cm) * (1 + ℓ) ^ 2 := by ring
  · have h1u : 0 < (1 + |u|) ^ 2 := by positivity
    rw [le_div_iff₀ h1u]
    have hθm : 0 < θ ^ √m := Real.rpow_pos_of_pos hθ0 _
    -- the three regions give a bound `C3 θ^√m`
    set τ := max (θ ^ √m) ((1 / 2 : ℝ) ^ m) with hτ
    have hmain : |φ u - U u * W u| * (1 + |u|) ^ 2 ≤ (K1 + K2 + K3) * τ := by
      have hτ1 : θ ^ √m ≤ τ := le_max_left _ _
      have hτ2 : (1 / 2 : ℝ) ^ m ≤ τ := le_max_right _ _
      have hτ0 : 0 ≤ τ := hθm.le.trans hτ1
      rcases le_or_gt |u| (4 * A) with h4 | h4
      · have hsq : (1 + |u|) ^ 2 ≤ (1 + 4 * A) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have hU1 := hUe u h4
        rw [← hφl] at hU1
        have hcase : |φ u - U u * W u| ≤ C1 * τ + C1 * (1 + A) ^ q * τ := by
          rcases le_or_gt |u| A with hA1 | hA1
          · have e : φ u - U u * W u = (φ u - U u) + U u * (1 - W u) := by ring
            rw [e]
            refine (abs_add_le _ _).trans (add_le_add (hU1.trans
              (mul_le_mul_of_nonneg_left hτ1 hC1)) ?_)
            have h1W : 1 - W u ≤ (1 / 2) ^ m := by
              have h1 : 1 - W u ≤ (u / (2 * A)) ^ m := by
                have h2 := hmeven.pow_nonneg (u / (2 * A))
                have h3 := (hden u).ne'
                have e : 1 - W u = (u / (2 * A)) ^ m * W u := by
                  rw [hW]
                  simp only
                  field_simp
                  ring
                rw [e]
                exact mul_le_of_le_one_right h2 (hW1 u)
              refine h1.trans ?_
              rw [← hmeven.pow_abs]
              refine pow_le_pow_left₀ (abs_nonneg _) ?_ m
              rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * A),
                div_le_iff₀ (by positivity)]
              linarith
            rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hW1 u))]
            refine mul_le_mul ((hUb u).trans ?_) (h1W.trans hτ2) (sub_nonneg.2 (hW1 u))
              (by positivity)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) q) hC1
          · have h0 := hsupp u hA1
            rw [h0, zero_sub, abs_neg, abs_mul, abs_of_nonneg (hW0 u)]
            rw [h0, zero_sub, abs_neg] at hU1
            refine le_trans ((mul_le_of_le_one_right (abs_nonneg _) (hW1 u)).trans
              (hU1.trans (mul_le_mul_of_nonneg_left hτ1 hC1))) ?_
            exact le_add_of_nonneg_right (by positivity)
        refine (mul_le_mul hcase hsq h1u.le (by positivity)).trans ?_
        have e : (C1 * τ + C1 * (1 + A) ^ q * τ) * (1 + 4 * A) ^ 2 = (K1 + K2) * τ := by
          rw [hK1, hK2]; ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK30) hτ0
      · have h0 := hsupp u (by linarith)
        rw [h0, zero_sub, abs_neg, abs_mul, abs_of_nonneg (hW0 u)]
        have hu0 : 0 < |u| := by linarith
        have hWb : W u ≤ (2 * A / |u|) ^ m := by
          have h1 : (|u| / (2 * A)) ^ m = (u / (2 * A)) ^ m := by
            rw [← hmeven.pow_abs (u / (2 * A)), abs_div,
              abs_of_pos (by positivity : (0 : ℝ) < 2 * A)]
          have h2 : (2 * A / |u|) ^ m = ((|u| / (2 * A)) ^ m)⁻¹ := by
            rw [← inv_pow, inv_div]
          rw [h2, h1]
          refine inv_anti₀ ?_ (by linarith)
          rw [← h1]
          exact pow_pos (div_pos hu0 (by positivity)) m
        have hsq : (1 + |u|) ^ (q + 2) ≤ (2 * |u|) ^ (q + 2) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        have hfin : |u| ^ (q + 2) * (2 * A / |u|) ^ m ≤ (4 * A) ^ (q + 2) * (1 / 2) ^ m := by
          obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hmq
          have e1 : |u| ^ (q + 2) * (2 * A / |u|) ^ m = (2 * A) ^ (q + 2) * (2 * A / |u|) ^ s := by
            rw [hs, pow_add (2 * A / |u|) (q + 2) s, ← mul_assoc, ← mul_pow,
                mul_div_cancel₀ _ hu0.ne']
          have e2 : (4 * A) ^ (q + 2) * (1 / 2) ^ m = (2 * A) ^ (q + 2) * (1 / 2) ^ s := by
            rw [hs, pow_add (1 / 2 : ℝ) (q + 2) s, ← mul_assoc, ← mul_pow]
            congr 2
            ring
          rw [e1, e2]
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ s) (by positivity)
          rw [div_le_iff₀ hu0]
          linarith
        have h3 : |U u| * W u * (1 + |u|) ^ 2 ≤ K3 * (1 / 2) ^ m := by
          calc |U u| * W u * (1 + |u|) ^ 2
              ≤ C1 * (1 + |u|) ^ q * (2 * A / |u|) ^ m * (1 + |u|) ^ 2
              := mul_le_mul_of_nonneg_right (mul_le_mul (hUb u) hWb (hW0 u) (by positivity)) h1u.le
            _ = C1 * (1 + |u|) ^ (q + 2) * (2 * A / |u|) ^ m := by rw [pow_add]; ring
            _ ≤ C1 * (2 * |u|) ^ (q + 2) * (2 * A / |u|) ^ m := by gcongr
            _ = C1 * 2 ^ (q + 2) * (|u| ^ (q + 2) * (2 * A / |u|) ^ m) := by
                rw [mul_pow]; ring
            _ ≤ C1 * 2 ^ (q + 2) * ((4 * A) ^ (q + 2) * (1 / 2) ^ m) :=
                mul_le_mul_of_nonneg_left hfin (by positivity)
            _ = K3 * (1 / 2) ^ m := by rw [hK3]; ring
        refine h3.trans (mul_le_mul (le_add_of_nonneg_left (by positivity)) hτ2 (by positivity)
          (by positivity))
    refine hmain.trans ?_
    -- `τ` is small enough
    have hsm : β * (1 + ℓ) ≤ √m := by
      have h1 : (β * (1 + ℓ)) ^ 2 ≤ m := by
        have h2 : X0 ≤ ⌈X0⌉₊ := Nat.le_ceil _
        have h3 : (⌈X0⌉₊ : ℝ) ≤ m := by exact_mod_cast (show ⌈X0⌉₊ ≤ m by omega)
        rw [mul_pow, ← hX0]
        exact h2.trans h3
      exact Real.le_sqrt_of_sq_le h1
    have hθb : θ ^ √m ≤ d / C3 := by
      have hγβ : Real.log C3 + ℓ ≤ γ * √m := by
        have h1 := mul_le_mul_of_nonneg_left hsm hγ0.le
        have e : (Real.log C3 + 1) * (1 + ℓ) ≤ γ * (β * (1 + ℓ)) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          rw [hβ, mul_add, mul_div_cancel₀ _ hγ0.ne']
          exact le_add_of_nonneg_right (mul_nonneg hγ0.le (by linarith))
        replace h1 := e.trans h1
        nlinarith [mul_nonneg hlogC3 hℓ0]
      have hC3p : 0 < C3 := by linarith
      rw [← Real.log_le_log_iff hθm (div_pos hd hC3p), Real.log_rpow hθ0,
        Real.log_div hd.ne' hC3p.ne']
      have e : Real.log d = -ℓ := by rw [hℓ, one_div, Real.log_inv, neg_neg]
      rw [e]
      have : Real.log θ = -γ := by rw [hγ, neg_neg]
      rw [this]
      linarith
    have h2b : (1 / 2 : ℝ) ^ m ≤ d / C3 := by
      have hC3p : 0 < C3 := by linarith
      -- `√m` is at least `β (1 + ℓ)`, and `m ≥ √m ^ 2`
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      have hmbig : 2 * (Real.log C3 + ℓ) ≤ m := by
        have h3 : Real.log C3 + 1 ≤ β := by
          rw [hβ]
          exact le_add_of_nonneg_left (by positivity)
        have h4 : X0 ≤ (m : ℝ) / 2 := by
          have h5 : X0 ≤ ⌈X0⌉₊ := Nat.le_ceil _
          have h6 : (⌈X0⌉₊ : ℝ) ≤ (m : ℝ) / 2 := by
            have : 2 * ⌈X0⌉₊ ≤ m := by omega
            have : (2 : ℝ) * ⌈X0⌉₊ ≤ m := by exact_mod_cast this
            linarith
          exact h5.trans h6
        have h7 : (Real.log C3 + 1) ^ 2 * (1 + ℓ) ^ 2 ≤ X0 := by
          rw [hX0]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 2) (sq_nonneg _)
        have h8 : Real.log C3 + ℓ ≤ (Real.log C3 + 1) ^ 2 * (1 + ℓ) ^ 2 := by
          have h9 : (Real.log C3 + 1) * (1 + ℓ) ≤ ((Real.log C3 + 1) * (1 + ℓ)) ^ 2 :=
            le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) two_ne_zero
          rw [mul_pow] at h9
          nlinarith [mul_nonneg hlogC3 hℓ0]
        linarith
      rw [← Real.log_le_log_iff (by positivity) (div_pos hd hC3p), Real.log_pow,
        Real.log_div hd.ne' hC3p.ne', one_div, Real.log_inv]
      have e : Real.log d = -ℓ := by rw [hℓ, one_div, Real.log_inv, neg_neg]
      rw [e]
      have h10 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hlog2.le h10]
    have hτb : τ ≤ d / C3 := max_le hθb h2b
    have hC3p : 0 < C3 := by linarith
    calc (K1 + K2 + K3) * τ ≤ C3 * (d / C3) :=
          mul_le_mul (by rw [hC3]; linarith) hτb (le_trans hθm.le (le_max_left _ _)) hC3p.le
      _ = d := mul_div_cancel₀ _ hC3p.ne'

end ErdosReddyRational
