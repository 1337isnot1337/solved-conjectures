import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuants of finite words

For a word `W` of positive integers the product of the matrices `(a 1; 1 0)`, in order, has first
column `(Q, P)` with `[0; W] = P / Q`, and second column the preceding convergent. The entries are
called `den`, `den'`, `num`, `num'`. This file has multiplicativity, reversal, the growth bounds,
the cylinder endpoints and lengths, and the overlapping occurrence count with its discrepancy.
-/

namespace QueffelecContinuedFractionNormal

open Finset

/-- The matrix product of a word. -/
def mat (W : List ℕ) : Matrix (Fin 2) (Fin 2) ℕ := (W.map fun a => !![a, 1; 1, 0]).prod

/-- The denominator of `[0; W]`. -/
def den (W : List ℕ) : ℕ := mat W 0 0
/-- The denominator of the preceding convergent. -/
def den' (W : List ℕ) : ℕ := mat W 0 1
/-- The numerator of `[0; W]`. -/
def num (W : List ℕ) : ℕ := mat W 1 0
/-- The numerator of the preceding convergent. -/
def num' (W : List ℕ) : ℕ := mat W 1 1

@[simp] theorem den_nil : den [] = 1 := by simp [den, mat]
@[simp] theorem den'_nil : den' [] = 0 := by simp [den', mat]
@[simp] theorem num_nil : num [] = 0 := by simp [num, mat]
@[simp] theorem num'_nil : num' [] = 1 := by simp [num', mat]

theorem mat_append (U V : List ℕ) : mat (U ++ V) = mat U * mat V := by
  simp [mat, List.prod_append]

theorem den_append (U V : List ℕ) : den (U ++ V) = den U * den V + den' U * num V := by
  simp only [den, den', num, mat_append, Matrix.mul_apply, Fin.sum_univ_two]
theorem den'_append (U V : List ℕ) : den' (U ++ V) = den U * den' V + den' U * num' V := by
  simp only [den, den', num', mat_append, Matrix.mul_apply, Fin.sum_univ_two]
theorem num_append (U V : List ℕ) : num (U ++ V) = num U * den V + num' U * num V := by
  simp only [den, num', num, mat_append, Matrix.mul_apply, Fin.sum_univ_two]
theorem num'_append (U V : List ℕ) : num' (U ++ V) = num U * den' V + num' U * num' V := by
  simp only [num', den', num, mat_append, Matrix.mul_apply, Fin.sum_univ_two]

theorem den_single (a : ℕ) : den [a] = a := by simp [den, mat]
theorem den'_single (a : ℕ) : den' [a] = 1 := by simp [den', mat]
theorem num_single (a : ℕ) : num [a] = 1 := by simp [num, mat]
theorem num'_single (a : ℕ) : num' [a] = 0 := by simp [num', mat]

@[simp] theorem den_cons (a : ℕ) (W : List ℕ) : den (a :: W) = a * den W + num W := by
  rw [← List.singleton_append, den_append, den_single, den'_single, one_mul]
@[simp] theorem den'_cons (a : ℕ) (W : List ℕ) : den' (a :: W) = a * den' W + num' W := by
  rw [← List.singleton_append, den'_append, den_single, den'_single, one_mul]
@[simp] theorem num_cons (a : ℕ) (W : List ℕ) : num (a :: W) = den W := by
  rw [← List.singleton_append, num_append, num_single, num'_single, one_mul, zero_mul, add_zero]
@[simp] theorem num'_cons (a : ℕ) (W : List ℕ) : num' (a :: W) = den' W := by
  rw [← List.singleton_append, num'_append, num_single, num'_single, one_mul, zero_mul, add_zero]

theorem mat_reverse (W : List ℕ) : mat W.reverse = (mat W).transpose := by
  induction W with
  | nil => simp [mat]
  | cons a W ih =>
    rw [List.reverse_cons, mat_append, ih, ← List.singleton_append (l := W), mat_append,
      Matrix.transpose_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat]

@[simp] theorem den_reverse (W : List ℕ) : den W.reverse = den W := by
  simp [den, mat_reverse]
@[simp] theorem den'_reverse (W : List ℕ) : den' W.reverse = num W := by
  simp [den', num, mat_reverse]
@[simp] theorem num_reverse (W : List ℕ) : num W.reverse = den' W := by
  simp [den', num, mat_reverse]
@[simp] theorem num'_reverse (W : List ℕ) : num' W.reverse = num' W := by
  simp [num', mat_reverse]

theorem det_eq (W : List ℕ) :
    (den W : ℤ) * num' W - den' W * num W = (-1) ^ W.length := by
  induction W with
  | nil => simp
  | cons a W ih =>
    simp only [den_cons, den'_cons, num_cons, num'_cons, List.length_cons, pow_succ]
    push_cast
    linear_combination -ih

theorem coprime (W : List ℕ) : Nat.Coprime (num W) (den W) := by
  rw [← Nat.isCoprime_iff_coprime]
  have h := det_eq W
  rcases neg_one_pow_eq_or ℤ W.length with e | e <;> rw [e] at h
  · exact ⟨-den' W, num' W, by linear_combination h⟩
  · exact ⟨den' W, -num' W, by linear_combination -h⟩

theorem coprime' (W : List ℕ) : Nat.Coprime (den' W) (den W) := by
  have := coprime W.reverse
  simpa using this

/-- All letters are positive. -/
def Pos (W : List ℕ) : Prop := ∀ a ∈ W, 0 < a

theorem Pos.append {U V : List ℕ} (hU : Pos U) (hV : Pos V) : Pos (U ++ V) := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  exacts [hU a h, hV a h]
theorem Pos.left {U V : List ℕ} (h : Pos (U ++ V)) : Pos U := fun a ha =>
  h a (List.mem_append_left _ ha)
theorem Pos.right {U V : List ℕ} (h : Pos (U ++ V)) : Pos V := fun a ha =>
  h a (List.mem_append_right _ ha)
theorem Pos.cons {a : ℕ} {W : List ℕ} (ha : 0 < a) (hW : Pos W) : Pos (a :: W) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | h
  exacts [ha, hW c h]
theorem Pos.head {a : ℕ} {W : List ℕ} (h : Pos (a :: W)) : 0 < a := h a (by simp)
theorem Pos.tail {a : ℕ} {W : List ℕ} (h : Pos (a :: W)) : Pos W := fun c hc =>
  h c (List.mem_cons_of_mem _ hc)
theorem Pos.reverse {W : List ℕ} (h : Pos W) : Pos W.reverse := fun a ha =>
  h a (List.mem_reverse.1 ha)
theorem pos_nil : Pos [] := by simp [Pos]

theorem den_pos {W : List ℕ} (h : Pos W) : 0 < den W := by
  induction W with
  | nil => simp
  | cons a W ih => rw [den_cons]; have := Nat.mul_pos h.head (ih h.tail); omega

theorem num_le_den {W : List ℕ} (h : Pos W) : num W ≤ den W := by
  cases W with
  | nil => simp
  | cons a W =>
    rw [den_cons, num_cons]
    have := Nat.mul_le_mul_right (den W) h.head
    omega

theorem den'_le_den {W : List ℕ} (h : Pos W) : den' W ≤ den W := by
  simpa using num_le_den h.reverse

theorem den_mul_le (U V : List ℕ) : den U * den V ≤ den (U ++ V) := by
  rw [den_append]; omega

theorem den_append_le {U V : List ℕ} (hU : Pos U) (hV : Pos V) :
    den (U ++ V) ≤ 2 * (den U * den V) := by
  rw [den_append]
  have := Nat.mul_le_mul (den'_le_den hU) (num_le_den hV)
  omega

theorem den_le_append_left {U V : List ℕ} (hV : Pos V) : den U ≤ den (U ++ V) :=
  (Nat.le_mul_of_pos_right _ (den_pos hV)).trans (den_mul_le U V)

theorem den_le_append_right {U V : List ℕ} (hU : Pos U) : den V ≤ den (U ++ V) :=
  (Nat.le_mul_of_pos_left _ (den_pos hU)).trans (den_mul_le U V)

theorem two_pow_le_den {W : List ℕ} (h : Pos W) : 2 ^ (W.length / 2) ≤ den W := by
  induction W using List.twoStepInduction with
  | nil => simp
  | singleton a => simpa using Nat.succ_le_of_lt h.head
  | cons_cons a c W ih _ =>
    have h1 := ih h.tail.tail
    have ha := h.head
    have hc := h.tail.head
    have e : (a :: c :: W).length / 2 = W.length / 2 + 1 := by
      simp only [List.length_cons]; omega
    rw [e, pow_succ, den_cons, num_cons, den_cons]
    have h2 : den W ≤ c * den W + num W := (Nat.le_mul_of_pos_left _ hc).trans (Nat.le_add_right _ _)
    have h3 := Nat.le_mul_of_pos_left (c * den W + num W) ha
    omega

theorem length_le {W : List ℕ} (h : Pos W) {n : ℕ} (hn : den W ≤ 2 ^ n) : W.length ≤ 2 * n + 1 := by
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 ((two_pow_le_den h).trans hn)
  omega

/-- A positive word is determined by its fraction and the parity of its length. -/
theorem word_unique {U V : List ℕ} (hU : Pos U) (hV : Pos V) (hp : U.length % 2 = V.length % 2)
    (hn : num U = num V) (hd : den U = den V) : U = V := by
  induction U generalizing V with
  | nil =>
    cases V with
    | nil => rfl
    | cons c V => rw [num_nil, num_cons] at hn; have := den_pos hV.tail; omega
  | cons a U ih =>
    cases V with
    | nil => rw [num_nil, num_cons] at hn; have := den_pos hU.tail; omega
    | cons c V =>
      rw [num_cons, num_cons] at hn
      rw [den_cons, den_cons, hn] at hd
      have hpar : U.length % 2 = V.length % 2 := by simp only [List.length_cons] at hp; omega
      have hu := num_le_den hU.tail
      have hv := num_le_den hV.tail
      have key : num U = num V := by
        by_cases h1 : den V = 1
        · have one : ∀ {W : List ℕ}, Pos W → den W = 1 → num W = W.length % 2 := by
            intro W hW h
            match W, hW, h with
            | [], _, _ => simp
            | [x], _, _ => simp
            | x :: y :: W, hW, h =>
              exfalso
              have := two_pow_le_den hW
              have e : (x :: y :: W).length / 2 = W.length / 2 + 1 := by
                simp only [List.length_cons]; omega
              rw [h, e, pow_succ] at this
              have := Nat.one_le_two_pow (n := W.length / 2)
              omega
          rw [one hU.tail (hn.trans h1), one hV.tail h1, hpar]
        · have lt : ∀ {W : List ℕ}, Pos W → den W ≠ 1 → num W < den W := by
            intro W hW h
            refine lt_of_le_of_ne (num_le_den hW) fun e => h ?_
            have := coprime W
            rw [e] at this
            exact (Nat.coprime_self _).1 this
          have l1 := lt hU.tail (by rw [hn]; exact h1)
          have l2 := lt hV.tail h1
          rw [hn] at l1
          have := congrArg (· % den V) hd
          simpa [Nat.mul_add_mod, Nat.add_mod, Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2] using this
      have hac : a = c := by
        rw [key] at hd
        exact Nat.eq_of_mul_eq_mul_right (den_pos hV.tail) (by omega)
      rw [hac, ih hU.tail hV.tail hpar key hn]

/-- Each fraction in the unit interval has a positive word of either parity. -/
theorem word_exists (e : ℕ) : ∀ {h D : ℕ}, 0 < h → h < D → Nat.Coprime h D →
    ∃ W, Pos W ∧ W.length % 2 = e % 2 ∧ num W = h ∧ den W = D := by
  intro h
  induction h using Nat.strong_induction_on generalizing e with
  | _ h ih =>
    intro D h0 hD hc
    rcases Nat.lt_or_ge 1 h with h1 | h1
    · have hr : 0 < D % h := by
        rcases Nat.eq_zero_or_pos (D % h) with hz | hz
        · have := Nat.eq_one_of_dvd_coprimes hc dvd_rfl (Nat.dvd_of_mod_eq_zero hz)
          omega
        · exact hz
      obtain ⟨W, p, l, n, d⟩ := ih (D % h) (Nat.mod_lt _ h0) (e + 1) hr (Nat.mod_lt _ h0)
        (by
          rw [Nat.Coprime, ← Nat.gcd_rec]
          exact hc)
      refine ⟨D / h :: W, Pos.cons (Nat.div_pos hD.le h0) p, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · rw [num_cons, d]
      · rw [den_cons, d, n, Nat.div_add_mod']
    · have : h = 1 := by omega
      subst this
      rcases Nat.mod_two_eq_zero_or_one e with he | he
      · refine ⟨[D - 1, 1], ?_, by simp [he], by simp, by simp; omega⟩
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        omega
      · refine ⟨[D], ?_, by simp [he], by simp, by simp⟩
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        omega

/-! ### Endpoints -/

/-- The value `[0; W, 1/t]`, that is, the branch of the word applied to `t`. -/
noncomputable def ev (W : List ℕ) (t : ℝ) : ℝ := W.foldr (fun a y => ((a : ℝ) + y)⁻¹) t

@[simp] theorem ev_nil (t : ℝ) : ev [] t = t := rfl
@[simp] theorem ev_cons (a : ℕ) (W : List ℕ) (t : ℝ) : ev (a :: W) t = ((a : ℝ) + ev W t)⁻¹ := rfl
theorem ev_append (U V : List ℕ) (t : ℝ) : ev (U ++ V) t = ev U (ev V t) := by
  simp [ev, List.foldr_append]

theorem ev_nonneg (W : List ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ev W t := by
  induction W with
  | nil => simpa
  | cons a W ih => rw [ev_cons]; positivity

theorem ev_le_one {W : List ℕ} (hW : Pos W) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : ev W t ≤ 1 := by
  cases W with
  | nil => simpa
  | cons a W =>
    rw [ev_cons]
    have h1 := ev_nonneg W ht
    have h2 : (1 : ℝ) ≤ a := by exact_mod_cast hW.head
    exact inv_le_one_of_one_le₀ (by linarith)

theorem ev_eq {W : List ℕ} (hW : Pos W) {t : ℝ} (ht : 0 ≤ t) :
    ev W t = (num W + num' W * t) / (den W + den' W * t) := by
  induction W with
  | nil => simp
  | cons a W ih =>
    have h1 : (0 : ℝ) < den W := by exact_mod_cast den_pos hW.tail
    have h2 : (0 : ℝ) < den W + den' W * t := by positivity
    rw [ev_cons, ih hW.tail, num_cons, num'_cons, den_cons, den'_cons, ← one_div,
      add_div' _ _ _ h2.ne', one_div_div]
    push_cast
    congr 1
    ring

theorem ev_zero {W : List ℕ} (hW : Pos W) : ev W 0 = num W / den W := by
  rw [ev_eq hW le_rfl]; simp

theorem ev_sub {W : List ℕ} (hW : Pos W) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ev W t - ev W s = (-1) ^ W.length * (t - s) /
      ((den W + den' W * t) * (den W + den' W * s)) := by
  have h1 : (0 : ℝ) < den W := by exact_mod_cast den_pos hW
  have h2 : (0 : ℝ) < den W + den' W * t := by positivity
  have h3 : (0 : ℝ) < den W + den' W * s := by positivity
  have hd : (den W : ℝ) * num' W - den' W * num W = (-1) ^ W.length := by
    exact_mod_cast det_eq W
  rw [ev_eq hW hs, ev_eq hW ht, div_sub_div _ _ h2.ne' h3.ne', ← hd]
  congr 1
  ring

/-- The length of the cylinder of a word. -/
noncomputable def clen (W : List ℕ) : ℝ := 1 / (den W * (den W + den' W))

theorem abs_ev_one_sub_zero {W : List ℕ} (hW : Pos W) : |ev W 1 - ev W 0| = clen W := by
  have h1 : (0 : ℝ) < den W := by exact_mod_cast den_pos hW
  rw [ev_sub hW le_rfl zero_le_one, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, clen,
    abs_of_pos (by positivity : (0 : ℝ) < (den W + den' W * 1) * (den W + den' W * 0))]
  norm_num
  ring

/-! ### Gauss measure of a cylinder -/

/-- The Gauss measure of the cylinder of a word, from its two endpoints. -/
noncomputable def gm (W : List ℕ) : ℝ :=
  |Real.log (1 + ev W 1) - Real.log (1 + ev W 0)| / Real.log 2

theorem gm_reverse {W : List ℕ} (hW : Pos W) : gm W.reverse = gm W := by
  have e : ∀ {V : List ℕ}, Pos V → Real.log (1 + ev V 1) - Real.log (1 + ev V 0) =
      Real.log (((den V + den' V + num V + num' V) * den V : ℝ) /
        ((den V + den' V) * (den V + num V))) := by
    intro V hV
    have h1 : (0 : ℝ) < den V := by exact_mod_cast den_pos hV
    rw [ev_eq hV zero_le_one, ev_eq hV le_rfl, ← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  rw [gm, gm, e hW, e hW.reverse]
  simp only [den_reverse, den'_reverse, num_reverse, num'_reverse]
  congr 4 <;> ring

theorem gm_nonneg (W : List ℕ) : 0 ≤ gm W := by
  have := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
  unfold gm; positivity

theorem gm_le_one {W : List ℕ} (hW : Pos W) : gm W ≤ 1 := by
  have h2 := Real.log_pos (one_lt_two : (1 : ℝ) < 2)
  have b : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ Real.log (1 + ev W t) ∧ Real.log (1 + ev W t) ≤ Real.log 2 := by
    intro t h0 h1
    have a1 := ev_nonneg W h0
    have a2 := ev_le_one hW h0 h1
    exact ⟨Real.log_nonneg (by linarith), Real.log_le_log (by linarith) (by linarith)⟩
  have a := b 1 zero_le_one le_rfl
  have c := b 0 le_rfl zero_le_one
  rw [gm, div_le_one h2, abs_le]
  constructor <;> linarith [a.1, a.2, c.1, c.2]

/-! ### Occurrences and discrepancy -/

/-- Overlapping occurrences of `w` contained in `U`. -/
def cnt (w U : List ℕ) : ℕ := #{i ∈ range U.length | w <+: U.drop i}

/-- The discrepancy of the count of `w` in `U` against its Gauss measure. -/
noncomputable def disc (w U : List ℕ) : ℝ := cnt w U - U.length * gm w

theorem cnt_le (w U : List ℕ) : cnt w U ≤ U.length := by
  simpa [cnt] using card_filter_le (range U.length) fun i => w <+: U.drop i

theorem abs_disc_le {w : List ℕ} (hw : Pos w) (U : List ℕ) : |disc w U| ≤ U.length := by
  have h1 : (cnt w U : ℝ) ≤ U.length := by exact_mod_cast cnt_le w U
  have h2 := gm_nonneg w
  have h3 := gm_le_one hw
  have h4 : (0 : ℝ) ≤ U.length := by positivity
  have h5 : (0 : ℝ) ≤ cnt w U := by positivity
  rw [disc, abs_le]
  constructor <;> nlinarith

theorem cnt_append (w U V : List ℕ) :
    cnt w U + cnt w V ≤ cnt w (U ++ V) ∧ cnt w (U ++ V) ≤ cnt w U + cnt w V + w.length := by
  have e : cnt w (U ++ V) = #{i ∈ range U.length | w <+: U.drop i ++ V} + cnt w V := by
    rw [cnt, List.length_append, card_filter, sum_range_add, card_filter, cnt, card_filter]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [List.drop_append_of_le_length (mem_range.1 hi).le]
    · refine sum_congr rfl fun i _ => ?_
      rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _)]
      simp
  rw [e]
  constructor
  · refine Nat.add_le_add_right (card_le_card fun i hi => ?_) _
    rw [mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans (List.prefix_append _ _)⟩
  · have : #{i ∈ range U.length | w <+: U.drop i ++ V} ≤ cnt w U + w.length := by
      have h1 : {i ∈ range U.length | w <+: U.drop i ++ V} ⊆
          {i ∈ range U.length | w <+: U.drop i} ∪ Ico (U.length - w.length) U.length := by
        intro i hi
        rw [mem_filter, mem_range] at hi
        rw [mem_union, mem_filter, mem_range, mem_Ico]
        by_cases h : w.length ≤ U.length - i
        · refine Or.inl ⟨hi.1, ?_⟩
          exact List.prefix_of_prefix_length_le hi.2 (List.prefix_append _ _) (by simpa using h)
        · right; omega
      refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
      rw [Nat.card_Ico, cnt]
      omega
    omega

theorem abs_disc_append (w U V : List ℕ) :
    |disc w (U ++ V) - disc w U - disc w V| ≤ w.length := by
  obtain ⟨h1, h2⟩ := cnt_append w U V
  have h1' : (cnt w U + cnt w V : ℝ) ≤ cnt w (U ++ V) := by exact_mod_cast h1
  have h2' : (cnt w (U ++ V) : ℝ) ≤ cnt w U + cnt w V + w.length := by exact_mod_cast h2
  have e : disc w (U ++ V) - disc w U - disc w V = cnt w (U ++ V) - cnt w U - cnt w V := by
    simp only [disc, List.length_append]; push_cast; ring
  rw [e, abs_le]
  have : (0 : ℝ) ≤ w.length := by positivity
  constructor <;> linarith

theorem prefix_drop_iff {w U : List ℕ} {i : ℕ} :
    (i < U.length ∧ w <+: U.drop i) ↔ i < U.length ∧ ∃ A B, U = A ++ w ++ B ∧ A.length = i := by
  constructor
  · rintro ⟨h, B, hB⟩
    refine ⟨h, U.take i, B, ?_, by simp [h.le]⟩
    rw [List.append_assoc, hB, List.take_append_drop]
  · rintro ⟨h, A, B, rfl, rfl⟩
    exact ⟨h, B, by simp⟩

theorem cnt_reverse {w : List ℕ} (hw : w ≠ []) (U : List ℕ) : cnt w.reverse U.reverse = cnt w U := by
  have hw0 : 0 < w.length := List.length_pos_iff.2 hw
  have key : ∀ {w U : List ℕ}, 0 < w.length → cnt w U ≤ cnt w.reverse U.reverse := by
    intro w U hw0
    refine card_le_card_of_injOn (fun i => U.length - w.length - i) ?_ ?_
    · intro i hi
      rw [mem_coe, mem_filter, mem_range, prefix_drop_iff] at hi
      obtain ⟨_, A, B, rfl, rfl⟩ := hi
      rw [mem_coe, mem_filter, mem_range, prefix_drop_iff]
      simp only [List.length_reverse, List.length_append]
      refine ⟨by omega, B.reverse, A.reverse, by simp, by simp; omega⟩
    · intro i hi j hj hij
      rw [mem_coe, mem_filter, mem_range, prefix_drop_iff] at hi hj
      obtain ⟨_, A, B, h1, rfl⟩ := hi
      obtain ⟨_, A', B', h2, rfl⟩ := hj
      have l1 := congrArg List.length h1
      have l2 := congrArg List.length h2
      simp only [List.length_append] at l1 l2 hij
      omega
  refine le_antisymm ?_ (key hw0)
  simpa using key (w := w.reverse) (U := U.reverse) (by simpa using hw0)

theorem disc_reverse {w : List ℕ} (hw : w ≠ []) (hp : Pos w) (U : List ℕ) :
    disc w.reverse U.reverse = disc w U := by
  rw [disc, disc, cnt_reverse hw, gm_reverse hp, List.length_reverse]

end QueffelecContinuedFractionNormal
