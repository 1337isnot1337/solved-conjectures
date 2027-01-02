import Conjectures.Erdos77RamseyLimit.Ramsey

/-!
# Growth of the thresholds

Exponential bounds for `r` and `q`, the logarithmic form of the binomial Ramsey bound for a
single graph, and the persistence inequality for a slightly enlarged diagonal parameter.
-/

set_option linter.unusedSectionVars false

namespace Erdos77RamseyLimit

open Finset

theorem lg_two : lg 2 = 1 := by simp [lg]

theorem lg_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  Real.logb_le_logb_of_le (by norm_num) hx h

theorem lg_lt {x y : ℝ} (hx : 0 < x) (h : x < y) : lg x < lg y :=
  Real.logb_lt_logb (by norm_num) hx h

theorem lg_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : lg (x * y) = lg x + lg y :=
  Real.logb_mul hx.ne' hy.ne'

theorem lg_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : lg (x / y) = lg x - lg y :=
  Real.logb_div hx.ne' hy.ne'

theorem lg_pow (x : ℝ) (n : ℕ) : lg (x ^ n) = n * lg x := Real.logb_pow _ _ _

theorem lg_rpow {x : ℝ} (hx : 0 < x) (y : ℝ) : lg (x ^ y) = y * lg x :=
  Real.logb_rpow_eq_mul_logb_of_pos hx

theorem lg_two_rpow (y : ℝ) : lg (2 ^ y) = y := by simp [lg]

theorem two_rpow_lg {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ lg x = x :=
  Real.rpow_logb (by norm_num) (by norm_num) hx

theorem lg_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ lg x := Real.logb_nonneg (by norm_num) hx

theorem lg_pos {x : ℝ} (hx : 1 < x) : 0 < lg x := Real.logb_pos (by norm_num) hx

theorem lg_eq (x : ℝ) : lg x = Real.log x / Real.log 2 := rfl

theorem log_le_lg {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ lg x := by
  rw [lg_eq, le_div_iff₀ (Real.log_pos (by norm_num))]
  nlinarith [Real.log_two_lt_d9, Real.log_nonneg hx]

theorem lg_le_log {x : ℝ} (hx : 1 ≤ x) : lg x ≤ (3 / 2) * Real.log x := by
  rw [lg_eq, div_le_iff₀ (Real.log_pos (by norm_num))]
  nlinarith [Real.log_two_gt_d9, Real.log_nonneg hx]

theorem choose_le_exp (s t : ℕ) (hs : 1 ≤ s) :
    ((s + t).choose s : ℝ) ≤ (Real.exp 1 * (1 + t / s)) ^ s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  calc ((s + t).choose s : ℝ) ≤ ((s + t : ℕ) : ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s _
    _ = (1 + t / s) ^ s * ((s : ℝ) ^ s / s.factorial) := by
        rw [← mul_div_assoc, ← mul_pow]; congr 2; push_cast; field_simp
    _ ≤ (1 + t / s) ^ s * Real.exp s := by gcongr; exact Real.pow_div_factorial_le_exp _ hs'.le s
    _ = _ := by rw [mul_pow, mul_comm, ← Real.exp_nat_mul]; simp

theorem lg_choose_le (s t : ℕ) (hs : 1 ≤ s) :
    lg ((s + t).choose s) ≤ s * lg (Real.exp 1 * (1 + t / s)) := by
  rw [← lg_pow]
  exact lg_mono (by exact_mod_cast Nat.choose_pos (by omega)) (choose_le_exp s t hs)

section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem card_lt_R {s t : ℕ} (hs : G.cliqueNum ≤ s) (ht : G.indepNum ≤ t) :
    Fintype.card V < R (s + 1) (t + 1) := by
  by_contra h
  rcases (forced_R s t).apply G (not_lt.1 h) with h | h <;> omega

theorem card_le_r {k : ℕ} (h : hom G ≤ k) : Fintype.card V ≤ r k := by
  obtain ⟨G', ⟨e⟩⟩ := exists_fin G _ rfl
  exact (le_r_iff _ _).2 ⟨G', by rwa [← hom_iso e]⟩

/-- The binomial Ramsey bound for one graph, in terms of its smaller and larger
homogeneous numbers. -/
theorem lg_card_le [Nonempty V] {s t : ℕ} (hs : s = min G.indepNum G.cliqueNum)
    (ht : t = max G.indepNum G.cliqueNum) :
    lg (Fintype.card V) ≤ s * lg (Real.exp 1 * (1 + t / s)) := by
  have h1 := one_le_clique G
  have h2 := one_le_indep G
  refine le_trans (lg_mono (by exact_mod_cast Fintype.card_pos) ?_) (lg_choose_le s t (by omega))
  have : Fintype.card V ≤ R (s + 1) (t + 1) := by
    rcases le_total G.indepNum G.cliqueNum with h | h
    · rw [min_eq_left h] at hs; rw [max_eq_right h] at ht
      rw [R_comm, hs, ht]; exact (card_lt_R G le_rfl le_rfl).le
    · rw [min_eq_right h] at hs; rw [max_eq_left h] at ht
      rw [hs, ht]; exact (card_lt_R G le_rfl le_rfl).le
  exact_mod_cast this.trans (R_le_choose s t)

end

theorem one_le_r {k : ℕ} (hk : 1 ≤ k) : 1 ≤ r k := by
  rw [le_r_iff]
  refine ⟨⊥, max_le ?_ ?_⟩
  · rw [← SimpleGraph.cliqueNum_compl]
    exact (SimpleGraph.cliqueNum_le_natCard (G := (⊥ : SimpleGraph (Fin 1))ᶜ)).trans (by simpa)
  · exact (SimpleGraph.cliqueNum_le_natCard (G := (⊥ : SimpleGraph (Fin 1)))).trans (by simpa)

theorem one_le_q {k : ℕ} (hk : 1 ≤ k) : 1 ≤ q k := (one_le_r hk).trans (r_le_q k)

theorem log_e_le {z : ℝ} (hz : 1 ≤ z) : Real.log (Real.exp 1 * (1 + z)) ≤ 2 + Real.log z := by
  rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  have : Real.log (1 + z) ≤ Real.log (2 * z) := Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at this
  linarith [Real.log_two_lt_d9]

theorem lg_q_le (k : ℕ) (hk : 1 ≤ k) : lg (q k) ≤ 3 * k := by
  obtain ⟨G, hG⟩ := (le_q_iff _ k).1 le_rfl
  have hq := one_le_q hk
  have : Nonempty (Fin (q k)) := ⟨⟨0, hq⟩⟩
  have h1 := one_le_clique G
  have h2 := one_le_indep G
  obtain ⟨s, hs⟩ : ∃ s, s = min G.indepNum G.cliqueNum := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = max G.indepNum G.cliqueNum := ⟨_, rfl⟩
  have h := lg_card_le G hs ht
  have hst : s * t ≤ k ^ 2 := by rw [hs, ht, min_mul_max]; exact hG
  have hs1 : 1 ≤ s := by omega
  have hst1 : s ≤ t := by omega
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hz : (1 : ℝ) ≤ t / s := by rw [le_div_iff₀ hs0]; simpa using (by exact_mod_cast hst1)
  set z : ℝ := t / s
  have hz0 : 0 ≤ z := by linarith
  have h3 : lg (Real.exp 1 * (1 + z)) ≤ 3 * √z := by
    have a : 1 ≤ Real.exp 1 * (1 + z) := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
    refine (lg_le_log a).trans ?_
    have b := log_e_le hz
    have c : Real.log z = 2 * Real.log √z := by rw [Real.log_sqrt hz0]; ring
    have d := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : 0 < z))
    linarith
  have h4 : (s : ℝ) * √z ≤ k := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hz0]
    have : (s : ℝ) ^ 2 * z = s * t := by simp only [z]; field_simp
    rw [this]; exact_mod_cast hst
  nlinarith

theorem lg_r_le_lg_q {k : ℕ} (hk : 1 ≤ k) : lg (r k) ≤ lg (q k) :=
  lg_mono (by exact_mod_cast one_le_r hk) (by exact_mod_cast r_le_q k)

theorem lg_r_ge {k : ℕ} (hk : 3 ≤ k) : (k : ℝ) / 5 ≤ lg (r k) := by
  have h := lg_mono (by positivity) (show ((2 : ℝ) ^ (k / 3)) ≤ r k by exact_mod_cast two_pow_le_r hk)
  rw [lg_pow, lg_two, mul_one] at h
  refine le_trans ?_ h
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast (show k ≤ k / 3 * 5 by omega)

/-! ### Persistence of the diagonal threshold -/

theorem R_row (k b j : ℕ) (hj : j ≤ k) :
    R (k + b + 1) (j + 1) ≤ (b + j).choose b * R (k + 1) (k + 1) := by
  induction b generalizing j with
  | zero => simpa using R_mono le_rfl hj
  | succ b ihb =>
    induction j with
    | zero => 
      simp only [add_zero, Nat.choose_self, one_mul]
      exact (R_le (forced_one_right _)).trans (R_pos _ _)
    | succ j ihj =>
      have e : (b + 1 + (j + 1)).choose (b + 1) = (b + (j + 1)).choose b
          + (b + 1 + j).choose (b + 1) := by
        rw [show b + 1 + (j + 1) = (b + (j + 1)) + 1 by ring, Nat.choose_succ_succ,
          show b + 1 + j = b + (j + 1) by ring]
      rw [e, add_mul]
      exact (R_rec (k + b) j).trans (Nat.add_le_add (ihb (j + 1) hj) (ihj (by omega)))

theorem R_persist (k b : ℕ) :
    R (k + b + 1) (k + b + 1) ≤ 4 ^ b * (k + b).choose b * R (k + 1) (k + 1) := by
  have side : ∀ a ≤ b, R (k + a + 1) (k + 1) ≤ (k + b).choose b * R (k + 1) (k + 1) := by
    intro a ha
    refine (R_row k a k le_rfl).trans (Nat.mul_le_mul_right _ ?_)
    rw [add_comm a k, ← Nat.choose_symm_add, ← Nat.choose_symm_add]
    exact Nat.choose_le_choose k (by omega)
  have key : ∀ n a c, a + c = n → a ≤ b → c ≤ b → R (k + a + 1) (k + c + 1)
      ≤ 2 ^ n * ((k + b).choose b * R (k + 1) (k + 1)) := by
    intro n
    induction n with
    | zero => intro a c h ha hc; obtain ⟨rfl, rfl⟩ : a = 0 ∧ c = 0 := by omega
              simpa using side 0 (by omega)
    | succ n ih =>
      intro a c h ha hc
      have h1 : ∀ X : ℕ, X ≤ 2 ^ (n + 1) * X := fun X => Nat.le_mul_of_pos_left _ (by positivity)
      rcases a with _ | a
      · rw [R_comm]; exact (side c hc).trans (h1 _)
      rcases c with _ | c
      · exact (side _ ha).trans (h1 _)
      have h2 := ih a (c + 1) (by omega) (by omega) hc
      have h3 := ih (a + 1) c (by omega) ha (by omega)
      have h4 := R_rec (k + a) (k + c)
      rw [pow_succ, mul_assoc, mul_comm 2, ← mul_assoc, mul_two]
      exact h4.trans (Nat.add_le_add h2 h3)
  have := key (b + b) b b rfl le_rfl le_rfl
  rwa [← two_mul, pow_mul, ← mul_assoc] at this

/-- The persistence inequality in terms of the order thresholds. -/
theorem r_persist (k b : ℕ) : r (k + b) + 1 ≤ 4 ^ b * (k + b).choose b * (r k + 1) := by
  have h := R_persist k b
  have h1 := R_pos k k
  have h2 := R_pos (k + b) (k + b)
  rw [r_eq, r_eq, Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]; exact h

end Erdos77RamseyLimit
