import Conjectures.SpanningCubeHall
import Mathlib.Algebra.Ring.GeomSum

/-! # Random clocks on the cube

Every word receives an independent uniform clock. A word is scored at a center
by the square of its weight divided by the clock, where the weight is a power
of the number of equal coordinates. We show that some choice of clocks makes
all but an exponentially small fraction of the words have a bounded number of
effective centers, on every scale.

This is the clock construction of Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026), Section 5.
-/

noncomputable section
open scoped Classical
open Finset Real

namespace SpanningCube

variable {n : ℕ}

/-- The power of `k` with the number of equal coordinates as exponent. -/
def agree (k : ℕ) (x y : W n) : ℕ := ∏ i, if x i = y i then k else 1

lemma agree_sum (k : ℕ) (x : W n) : ∑ y, agree k x y = (k + 1) ^ n := by
  have h := prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
    fun i b => if x i = b then k else 1
  simp only [Fintype.piFinset_univ] at h
  unfold agree
  rw [← h]
  rw [prod_congr rfl fun i _ => show ∑ b : Bool, (if x i = b then k else 1) = k + 1 by
    cases x i <;> simp [add_comm]]
  simp

lemma agree_comm (k : ℕ) (x y : W n) : agree k x y = agree k y x :=
  prod_congr rfl fun i _ => by simp only [eq_comm]

lemma agree_sq (k : ℕ) (x y : W n) : agree (k ^ 2) x y = agree k x y ^ 2 := by
  rw [agree, agree, ← prod_pow]
  exact prod_congr rfl fun i _ => by split_ifs <;> simp

lemma agree_pos {k : ℕ} (hk : 0 < k) (x y : W n) : 0 < agree k x y :=
  prod_pos fun i _ => by split_ifs <;> omega

lemma agree_le {k : ℕ} (hk : 0 < k) (x y : W n) : agree k x y ≤ k ^ n := by
  refine (prod_le_prod (g := fun _ => k) fun i _ => ?_).trans_eq (by simp)
  split_ifs <;> omega

lemma agree_ratio {k : ℕ} (hk : 0 < k) (x y c : W n) :
    agree k x c ≤ k ^ hammingDist x y * agree k y c := by
  have e : k ^ hammingDist x y = ∏ i, if x i ≠ y i then k else 1 := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]; rfl
  rw [e, agree, agree, ← prod_mul_distrib]
  refine prod_le_prod fun i _ => ?_
  by_cases h : x i = y i
  · simp [h]
  · have : 1 ≤ if y i = c i then k else 1 := by split_ifs <;> omega
    simp only [ne_eq, h, not_false_eq_true, ite_true]
    split_ifs <;> nlinarith

section chernoff

/-- One clock with range `N` at a center of weight `A`. -/
private def val (A : ℕ) {N : ℕ} (u : Fin N) : ℝ := ((A : ℝ) / ((u : ℕ) + 1)) ^ 2

private lemma val_nonneg (A : ℕ) {N : ℕ} (u : Fin N) : 0 ≤ val A u := sq_nonneg _

private lemma E_fin {N : ℕ} (g : ℕ → ℝ) :
    E (unif (univ : Finset (Fin N))) (fun u => g u) = (∑ u ∈ range N, g u) / N := by
  rw [E_unif, card_univ, Fintype.card_fin, Fin.sum_univ_eq_sum_range]

private lemma mean_count {A N : ℕ} (hA : A ≤ N) :
    (A : ℝ) / N ≤ E (unif (univ : Finset (Fin N))) fun u => ind (1 ≤ val A u) := by
  refine le_of_le_of_eq ?_ (E_fin fun u => ind (1 ≤ ((A : ℝ) / (u + 1)) ^ 2)).symm
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    (A : ℝ) = ∑ u ∈ range A, (1 : ℝ) := by simp
    _ ≤ ∑ u ∈ range A, ind (1 ≤ ((A : ℝ) / (u + 1)) ^ 2) := by
      refine sum_le_sum fun u hu => (ind_pos ?_).ge
      have : (u : ℝ) + 1 ≤ A := by exact_mod_cast mem_range.mp hu
      exact one_le_pow₀ ((one_le_div (by positivity)).mpr this)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hA) fun _ _ _ => ind_nonneg _

private lemma clip_sum {A : ℕ} (hA : 0 < A) {N : ℕ} (hN : A ≤ N) :
    ∑ u ∈ range N, min 1 (((A : ℝ) / (u + 1)) ^ 2) ≤ 2 * A - (A : ℝ) ^ 2 / N := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  induction N, hN using Nat.le_induction with
  | base =>
    calc _ ≤ ∑ u ∈ range A, (1 : ℝ) := sum_le_sum fun _ _ => min_le_left _ _
      _ = _ := by simp; field_simp; ring
  | succ N hN ih =>
    have hN' : (0 : ℝ) < N := hA'.trans_le (by exact_mod_cast hN)
    rw [sum_range_succ]
    have : min 1 (((A : ℝ) / (N + 1)) ^ 2) ≤ (A : ℝ) ^ 2 / N - (A : ℝ) ^ 2 / ((N + 1 : ℕ) : ℝ) := by
      refine (min_le_right _ _).trans ?_
      push_cast
      rw [div_pow, div_sub_div _ _ hN'.ne' (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [sq_nonneg (A : ℝ), mul_pos hN' hN', mul_pos (pow_pos hA' 2) (by positivity : (0 : ℝ) < N + 1)]
    linarith

private lemma mean_clip {A N : ℕ} (hA : 0 < A) (hN : A ≤ N) :
    E (unif (univ : Finset (Fin N))) (fun u => min 1 (val A u)) ≤ 2 * ((A : ℝ) / N) := by
  refine (E_fin fun u => min 1 (((A : ℝ) / (u + 1)) ^ 2)).trans_le ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((clip_sum hA hN).trans (sub_le_self _ (by positivity)))
    (Nat.cast_nonneg _)

variable {C : Type*} [Fintype C] [DecidableEq C] {N : ℕ}

private lemma N_weight (hN : 0 < N) : Weight (unif (univ : Finset (Fin N))) :=
  unif_weight ⟨⟨0, hN⟩, mem_univ _⟩

private lemma low_count (hN : 0 < N) (A : C → ℕ) (hA : ∀ c, A c ≤ N) {t : ℝ}
    (ht : ∑ c, (A c : ℝ) / N = t) :
    Pr (law fun _ : C => unif (univ : Finset (Fin N)))
      (fun U => ∑ c, ind (1 ≤ val (A c) (U c)) ≤ t / 2) ≤ exp (-(t / 12)) := by
  have hw := fun _ : C => N_weight hN
  have pt (p : Prop) : exp (-(ind p / 2)) ≤ 1 - ind p / 3 := by
    have a := add_one_le_exp (1 / 2 : ℝ)
    by_cases hp : p
    · rw [ind_pos hp, exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      norm_num at a ⊢; linarith
    · rw [ind_neg hp]; simp
  have mgf : E (law fun _ : C => unif (univ : Finset (Fin N)))
      (fun U => ∏ c, exp (-(ind (1 ≤ val (A c) (U c)) / 2))) ≤ exp (-(t / 3)) := by
    rw [E_coords hw univ fun c u => exp (-(ind (1 ≤ val (A c) u) / 2))]
    have e : exp (-(t / 3)) = ∏ c, exp (-((A c : ℝ) / N / 3)) := by
      rw [← exp_sum, sum_neg_distrib, ← sum_div, ht]
    rw [e]
    refine prod_mono (fun c _ => E_nonneg (hw c) fun _ => (exp_pos _).le) fun c _ => ?_
    calc
      _ ≤ E (unif (univ : Finset (Fin N))) (fun u => 1 + -(1 / 3) * ind (1 ≤ val (A c) u)) :=
        E_mono (hw c) fun u => (pt _).trans_eq (by ring)
      _ = 1 + -(1 / 3) * E (unif univ) (fun u : Fin N => ind (1 ≤ val (A c) u)) := by
        rw [E_add, E_mul, E_const (hw c)]
      _ ≤ 1 + -(1 / 3) * ((A c : ℝ) / N) := by linarith [mean_count (hA c)]
      _ ≤ _ := by linarith [add_one_le_exp (-((A c : ℝ) / N / 3))]
  have sub : Pr (law fun _ : C => unif (univ : Finset (Fin N)))
      (fun U => ∑ c, ind (1 ≤ val (A c) (U c)) ≤ t / 2) ≤
      Pr (law fun _ : C => unif (univ : Finset (Fin N)))
        (fun U => exp (-(t / 4)) ≤ ∏ c, exp (-(ind (1 ≤ val (A c) (U c)) / 2))) := by
    refine Pr_mono (law_weight hw) fun U _ hU => ?_
    rw [← exp_sum, sum_neg_distrib, ← sum_div]
    exact exp_le_exp.mpr (by linarith)
  refine sub.trans (markov' (law_weight hw) (fun U => prod_nonneg fun c _ => (exp_pos _).le)
    (exp_pos _) (mgf.trans_eq ?_))
  rw [← exp_add]; congr 1; ring

private lemma high_clip (hN : 0 < N) (A : C → ℕ) (hA0 : ∀ c, 0 < A c) (hA : ∀ c, A c ≤ N) {t : ℝ}
    (ht : ∑ c, (A c : ℝ) / N = t) :
    Pr (law fun _ : C => unif (univ : Finset (Fin N)))
      (fun U => 16 * t ≤ ∑ c, min 1 (val (A c) (U c))) ≤ exp (-(6 * t)) := by
  have hw := fun _ : C => N_weight hN
  have pt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : exp (x / 2) ≤ 1 + x := by
    have a := one_sub_le_exp_neg (x / 2)
    rw [exp_neg] at a
    have b : 0 < 1 - x / 2 := by linarith
    calc _ ≤ (1 - x / 2)⁻¹ := (le_inv_comm₀ b (exp_pos _)).mp a
      _ ≤ _ := by rw [inv_le_iff_one_le_mul₀ b]; nlinarith
  have mgf : E (law fun _ : C => unif (univ : Finset (Fin N)))
      (fun U => ∏ c, exp (min 1 (val (A c) (U c)) / 2)) ≤ exp (2 * t) := by
    rw [E_coords hw univ fun c u => exp (min 1 (val (A c) u) / 2)]
    have e : exp (2 * t) = ∏ c, exp (2 * ((A c : ℝ) / N)) := by
      rw [← exp_sum, ← mul_sum, ht]
    rw [e]
    refine prod_mono (fun c _ => E_nonneg (hw c) fun _ => (exp_pos _).le) fun c _ => ?_
    calc
      _ ≤ E (unif (univ : Finset (Fin N))) (fun u => 1 + min 1 (val (A c) u)) :=
        E_mono (hw c) fun u => pt (le_min zero_le_one (val_nonneg _ _)) (min_le_left _ _)
      _ = 1 + E (unif univ) (fun u : Fin N => min 1 (val (A c) u)) := by
        rw [E_add, E_const (hw c)]
      _ ≤ 1 + 2 * ((A c : ℝ) / N) := by linarith [mean_clip (hA0 c) (hA c)]
      _ ≤ _ := by linarith [add_one_le_exp (2 * ((A c : ℝ) / N))]
  have sub : Pr (law fun _ : C => unif (univ : Finset (Fin N)))
      (fun U => 16 * t ≤ ∑ c, min 1 (val (A c) (U c))) ≤
      Pr (law fun _ : C => unif (univ : Finset (Fin N)))
        (fun U => exp (8 * t) ≤ ∏ c, exp (min 1 (val (A c) (U c)) / 2)) := by
    refine Pr_mono (law_weight hw) fun U _ hU => ?_
    rw [← exp_sum, ← sum_div]
    exact exp_le_exp.mpr (by linarith)
  refine sub.trans (markov' (law_weight hw) (fun U => prod_nonneg fun c _ => (exp_pos _).le)
    (exp_pos _) (mgf.trans_eq ?_))
  rw [← exp_add]; congr 1; ring

omit [DecidableEq C] in
/-- Few clipped terms and many large ones force the second moment. -/
private lemma effective {X : C → ℝ} (hX : ∀ c, 0 ≤ X c) {t : ℝ} (ht : 0 ≤ t)
    (h1 : t / 2 ≤ ∑ c, ind (1 ≤ X c)) (h2 : ∑ c, min 1 (X c) ≤ 16 * t) :
    t / 2 ≤ ∑ c, X c ^ 2 ∧ (∑ c, X c) ^ 2 ≤ 1056 * t * ∑ c, X c ^ 2 := by
  have low : t / 2 ≤ ∑ c, X c ^ 2 := by
    refine h1.trans (sum_le_sum fun c _ => ?_)
    by_cases h : 1 ≤ X c
    · rw [ind_pos h]; exact one_le_pow₀ h
    · rw [ind_neg h]; exact sq_nonneg _
  refine ⟨low, ?_⟩
  have split : ∑ c, X c ≤ ∑ c, ind (1 ≤ X c) * X c + ∑ c, min 1 (X c) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    by_cases h : 1 ≤ X c
    · rw [ind_pos h, one_mul]; linarith [le_min zero_le_one (hX c)]
    · rw [ind_neg h, min_eq_right (by linarith)]; linarith
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun c => ind (1 ≤ X c)) X
  have cnt : ∑ c, ind (1 ≤ X c) ^ 2 ≤ 16 * t := by
    refine (sum_le_sum fun c _ => ?_).trans h2
    by_cases h : 1 ≤ X c
    · rw [ind_pos h, min_eq_left h]; norm_num
    · rw [ind_neg h]; simpa using hX c
  set a := ∑ c, ind (1 ≤ X c) * X c
  set b := ∑ c, min 1 (X c)
  set Z := ∑ c, X c ^ 2
  have Z0 : 0 ≤ Z := by positivity
  have a0 : 0 ≤ a := sum_nonneg fun c _ => mul_nonneg (ind_nonneg _) (hX c)
  have b0 : 0 ≤ b := sum_nonneg fun c _ => le_min zero_le_one (hX c)
  have a2 : a ^ 2 ≤ 16 * t * Z := cs.trans (mul_le_mul_of_nonneg_right cnt Z0)
  have b2 : b ^ 2 ≤ 512 * t * Z := by nlinarith
  calc
    _ ≤ (a + b) ^ 2 := pow_le_pow_left₀ (sum_nonneg fun c _ => hX c) split 2
    _ ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    _ ≤ _ := by nlinarith

end chernoff

/-- The squared score of a center. -/
def score (U : W n → ℕ) (y c : W n) : ℝ := ((agree 16 y c : ℝ) / U c) ^ 2

def Settled (U : W n → ℕ) (t : ℝ) (y : W n) : Prop :=
  1 ≤ 2 * t ^ 3 * ∑ c, score U y c ^ 2 ∧
    (∑ c, score U y c) ^ 2 ≤ 1056 * t * ∑ c, score U y c ^ 2

private lemma unsettled_prob {t : ℕ} (ht : 0 < t) (h : t * 16 ^ n ≤ 17 ^ n) (y : W n) :
    Pr (law fun _ : W n => unif (univ : Finset (Fin (17 ^ n))))
      (fun U => ¬Settled (fun c => (U c : ℕ) + 1) t y) ≤ 2 * exp (-((t : ℝ) / 12)) := by
  have hN : 0 < 17 ^ n := by positivity
  have hw := fun _ : W n => N_weight hN
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hA (c : W n) : t * agree 16 y c ≤ 17 ^ n :=
    (Nat.mul_le_mul_left t (agree_le (by norm_num) y c)).trans h
  have total : ∑ c, ((t * agree 16 y c : ℕ) : ℝ) / (17 ^ n : ℕ) = t := by
    have := agree_sum 16 y
    have : ∑ c, (agree 16 y c : ℝ) = 17 ^ n := by exact_mod_cast this
    rw [← sum_div]
    push_cast
    rw [← mul_sum, this]
    field_simp
  have key (U : W n → Fin (17 ^ n)) (hU : ¬Settled (fun c => (U c : ℕ) + 1) t y) :
      ∑ c, ind (1 ≤ val (t * agree 16 y c) (U c)) ≤ (t : ℝ) / 2 ∨
        16 * (t : ℝ) ≤ ∑ c, min 1 (val (t * agree 16 y c) (U c)) := by
    by_contra hn
    push Not at hn
    refine hU ?_
    have e (c : W n) : val (t * agree 16 y c) (U c) =
        (t : ℝ) ^ 2 * score (fun c => (U c : ℕ) + 1) y c := by
      simp only [val, score]; push_cast; ring
    obtain ⟨a, b⟩ := effective (fun c => val_nonneg (t * agree 16 y c) (U c)) ht'.le
      hn.1.le hn.2.le
    simp only [e, mul_pow, ← mul_sum] at a b
    refine ⟨?_, ?_⟩
    · have : (t : ℝ) * 1 ≤ t * (2 * t ^ 3 * ∑ c, score (fun c => (U c : ℕ) + 1) y c ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left this ht'
    · refine le_of_mul_le_mul_left (a := ((t : ℝ) ^ 2) ^ 2) ?_ (by positivity)
      linarith
  refine (Pr_mono (law_weight hw) fun U _ => key U).trans ((Pr_or (law_weight hw) _ _).trans ?_)
  have a := low_count hN (fun c => t * agree 16 y c) hA total
  have b := high_clip hN (fun c => t * agree 16 y c)
    (fun c => Nat.mul_pos ht (agree_pos (by norm_num) _ _)) hA total
  have : exp (-(6 * (t : ℝ))) ≤ exp (-((t : ℝ) / 12)) := exp_le_exp.mpr (by linarith)
  linarith

/-- The quickly decreasing scale used for all union bounds over levels. -/
def tau (D i : ℕ) : ℝ := exp (-(100 * (D : ℝ) ^ i))

lemma succ_le_pow {D : ℕ} (hD : 2 ≤ D) (i : ℕ) : (i : ℝ) + 1 ≤ (D : ℝ) ^ i := by
  exact_mod_cast (Nat.lt_two_pow_self (n := i)).trans_le (Nat.pow_le_pow_left hD i)

lemma tau_sum {D : ℕ} (hD : 2 ≤ D) (k : ℕ) : ∑ i ∈ range k, tau D i ≤ 1 / 100 := by
  have r0 := exp_pos (-100 : ℝ)
  have r1 : exp (-100 : ℝ) ≤ 1 / 101 := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (100 : ℝ)])
  have h (i : ℕ) : tau D i ≤ exp (-100) * exp (-100) ^ i := by
    rw [tau, ← exp_nat_mul, ← exp_add]
    exact exp_le_exp.mpr (by linarith [succ_le_pow hD i])
  calc
    _ ≤ ∑ i ∈ range k, exp (-100) * exp (-100) ^ i := sum_le_sum fun i _ => h i
    _ = exp (-100) * ∑ i ∈ range k, exp (-100 : ℝ) ^ i := (mul_sum _ _ _).symm
    _ ≤ exp (-100) * (101 / 100) := by
      refine mul_le_mul_of_nonneg_left ?_ r0.le
      have a := geom_sum_mul_neg (exp (-100 : ℝ)) k
      have b := pow_nonneg r0.le k
      have c : 0 ≤ ∑ i ∈ range k, exp (-100 : ℝ) ^ i := sum_nonneg fun i _ => pow_nonneg r0.le i
      nlinarith
    _ ≤ _ := by linarith

/-- The fraction of words left above level `i`. -/
def xi (D i : ℕ) : ℝ := exp (-((D : ℝ) ^ 2 * (D : ℝ) ^ i))

/-- One choice of clocks works at every scale, and no clock is short. -/
theorem exists_clocks {D L : ℕ} (hD : 10 ^ 24 ≤ D) (hL : D ^ L ≤ n)
    (h17 : D ^ 3 * n * 16 ^ n ≤ 17 ^ n) (h16 : 10 * 16 ^ n < 17 ^ n) :
    ∃ U : W n → ℕ, (∀ c, 8 ^ n < U c) ∧
      ∀ i ≤ L, (#{y | ¬Settled U ((D : ℝ) ^ 3 * D ^ i) y} : ℝ) ≤ xi D i * 2 ^ n := by
  have hD' : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast hD
  have hN : 0 < 17 ^ n := by positivity
  have hw := fun _ : W n => N_weight hN
  set w := law fun _ : W n => unif (univ : Finset (Fin (17 ^ n)))
  have wW : Weight w := law_weight hw
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  let bad (i : ℕ) (U : W n → Fin (17 ^ n)) : Prop :=
    xi D i * 2 ^ n ≤ ∑ y, ind (¬Settled (fun c => (U c : ℕ) + 1) ((D : ℝ) ^ 3 * D ^ i) y)
  let short (c : W n) (U : W n → Fin (17 ^ n)) : Prop := (U c : ℕ) < 8 ^ n
  have b1 (i : ℕ) (hi : i ∈ range (L + 1)) : Pr w (bad i) ≤ tau D i := by
    have hi : i ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hi)
    refine markov' wW (fun U => sum_nonneg fun y _ => ind_nonneg _)
      (mul_pos (exp_pos _) m0) ?_
    rw [E_sum]
    have one (y : W n) : E w (fun U => ind (¬Settled (fun c => (U c : ℕ) + 1)
        ((D : ℝ) ^ 3 * D ^ i) y)) ≤ xi D i * tau D i := by
      have := unsettled_prob (n := n) (t := D ^ 3 * D ^ i) (by positivity) (by
        refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)) h17
        exact (Nat.pow_le_pow_right (by omega) hi).trans hL) y
      push_cast at this
      refine this.trans ?_
      have two : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      calc
        _ ≤ exp 1 * exp (-((D : ℝ) ^ 3 * D ^ i / 12)) := by gcongr
        _ ≤ _ := by
          rw [xi, tau, ← exp_add, ← exp_add]
          refine exp_le_exp.mpr ?_
          have T1 : (1 : ℝ) ≤ (D : ℝ) ^ i := one_le_pow₀ (by linarith)
          have : (12 : ℝ) * D ^ 2 + 1212 ≤ D ^ 3 := by nlinarith [sq_nonneg (D : ℝ)]
          nlinarith
    calc
      _ ≤ ∑ _y : W n, xi D i * tau D i := sum_le_sum fun y _ => one y
      _ = _ := by simp; ring
  have b2 (c : W n) : Pr w (short c) ≤ 8 ^ n / 17 ^ n := by
    rw [Pr, E_coord hw c fun u => ind ((u : ℕ) < 8 ^ n)]
    change Pr (unif univ) (fun u : Fin (17 ^ n) => (u : ℕ) < 8 ^ n) ≤ _
    rw [Pr_unif, Fin.card_filter_val_lt, card_univ, Fintype.card_fin]
    push_cast
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  obtain ⟨U, _, hU⟩ := exists_good wW
    (A := fun U => (∃ i ∈ range (L + 1), bad i U) ∨ ∃ c, short c U) (by
      refine (Pr_or wW _ _).trans_lt ?_
      have h1 := (Pr_exists wW _ bad).trans ((sum_le_sum b1).trans (tau_sum (by omega) _))
      have h2 := Pr_exists_le wW short b2
      have h3 : (Fintype.card (W n) : ℝ) * (8 ^ n / 17 ^ n) < 1 / 10 := by
        rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
        have : (10 : ℝ) * 16 ^ n < 17 ^ n := by exact_mod_cast h16
        have e : (16 : ℝ) ^ n = 2 ^ n * 8 ^ n := by rw [← mul_pow]; norm_num
        simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Fintype.card_fin,
          Nat.cast_pow, Nat.cast_ofNat]
        linarith
      linarith)
  push Not at hU
  refine ⟨fun c => (U c : ℕ) + 1, fun c => Nat.lt_succ_of_le (not_lt.mp (hU.2 c)), fun i hi => ?_⟩
  have := hU.1 i (mem_range.mpr (by omega))
  rw [← sum_ind]
  exact (not_le.mp this).le

end SpanningCube
