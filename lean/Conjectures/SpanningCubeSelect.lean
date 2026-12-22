import Conjectures.SpanningCubeScores
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Selecting the sampled columns

One choice of columns satisfies all tests at every level. The columns of
level zero are drawn again after the heights of the words are fixed.

This follows Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026), Section 8.
-/

noncomputable section
open scoped Classical
open Finset Real

namespace SpanningCube

variable {n D L K Q : ℕ} {η : ℝ} {I : Type} [Fintype I]

def dd (n D : ℕ) : ℝ := exp (-((n : ℝ) / D))
def qq (n D : ℕ) : ℝ := exp (-(10 * ((n : ℝ) / D)))
def del (n D : ℕ) : ℝ := exp (-(3 * ((n : ℝ) / D)))
def gam (n D i : ℕ) : ℝ := if i = 0 then exp ((n : ℝ) / D) else exp (4 * n * (D : ℝ) ^ i)

/-- The bound for the mean of one test at a level. -/
def lim (D i : ℕ) (α : ℝ) : ℝ := if i = 0 then α ^ 2 else ((D : ℝ) ^ 4 * D ^ (2 * i) * α) ^ 4

/-- The numerical conditions on the dimension. -/
structure Big (n D L K Q : ℕ) (η : ℝ) : Prop where
  hD : 10 ^ 24 ≤ D
  hL : D ^ L ≤ n
  hL' : n < D ^ (L + 1)
  hn : D ^ 2 ≤ n
  nd : (n : ℝ) ≤ exp ((n : ℝ) / D / 2)
  deg : (1 + (D : ℝ) ^ 7 * n * ((25 / 26) ^ n * 2 ^ n)) * K ≤ del n D * 2 ^ n
  tests : (2 : ℝ) ^ (n * ((n + 1) * Q)) * (n + 1) * exp (-(del n D * K)) ≤ 1 / 1000
  rows : ((n : ℝ) + 1) * 2 ^ n * exp (-(3 * n)) ≤ 1 / 1000
  ball : (K : ℝ) * (n + 1) ^ 2 ≤ del n D * 2 ^ n
  hQ : 1 ≤ Q * qq n D
  η0 : 0 ≤ η
  hη : (D : ℝ) ^ 8 * η ≤ 1 / (8 * D ^ 2)

def Small (R : W n → W n → Prop) (D : ℕ) (g : Option (Fin n) → W n) : Prop :=
  (#(supp R g) : ℝ) < dd n D * 2 ^ n

def Meets (R : W n → W n → Prop) (D : ℕ) (T : Finset (W n)) (g : Option (Fin n) → W n) : Prop :=
  (#(supp R g \ T) : ℝ) < qq n D * 2 ^ n

lemma gam_pos (n D i : ℕ) : 0 < gam n D i := by unfold gam; split_ifs <;> exact exp_pos _

namespace Big
variable (B : Big n D L K Q η)
include B

lemma D1 : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast B.hD

lemma ratio : (D : ℝ) ≤ (n : ℝ) / D := by
  have := B.D1
  rw [le_div_iff₀ (by linarith), ← sq]; exact_mod_cast B.hn

lemma pow_le {i : ℕ} (hi : i ≤ L) : (D : ℝ) ^ i ≤ n := by
  exact_mod_cast (Nat.pow_le_pow_right (by have := B.hD; omega) hi).trans B.hL

lemma n_eq : (n : ℝ) = D * ((n : ℝ) / D) := by
  have := B.D1
  field_simp

lemma n_big : (10 : ℝ) ^ 24 ≤ n := by
  have := B.D1; have := B.ratio; have e := B.n_eq
  rw [e]; nlinarith

lemma Qpos : 1 ≤ Q := by
  rcases Nat.eq_zero_or_pos Q with h | h
  · have := B.hQ; rw [h] at this; norm_num at this
  · exact h

lemma del_small : del n D ≤ 1 / (16 * (D : ℝ) ^ 2) := by
  have := B.D1
  rw [del, exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have a : (D : ℝ) ≤ exp ((n : ℝ) / D) := by linarith [B.ratio, add_one_le_exp ((n : ℝ) / D)]
  calc
    16 * (D : ℝ) ^ 2 ≤ D * D ^ 2 := by gcongr; linarith
    _ = (D : ℝ) ^ 3 := by ring
    _ ≤ exp ((n : ℝ) / D) ^ 3 := by gcongr
    _ = _ := by rw [← exp_nat_mul]; norm_num

lemma gam_le (i : ℕ) : gam n D i ≤ exp (4 * n * (D : ℝ) ^ i) := by
  unfold gam; split_ifs with h
  · subst h
    refine exp_le_exp.mpr ?_
    have := B.D1; have := B.n_big
    rw [pow_zero, mul_one]
    exact (div_le_self (by linarith) (by linarith)).trans (by linarith)
  · exact le_rfl

section means
variable (X : Design n D L I) {R : W n → W n → Prop} {q : I → W n → ℝ} (hq : ∀ a, Weight (q a))
  {i : ℕ} (hi : i ≤ L) (hc : ∀ a, X.lev a = i → ∀ v, q a v ≤ (D : ℝ) ^ i / 2 ^ n)
include hq hi hc

lemma mean_small {y : W n} (hy : X.l y ≤ i) :
    E (law q) (rate R (gam n D i) (Small R D) (X.F i y)) ≤ exp (-(6 * n)) := by
  have D1 := B.D1; have n1 := B.n_big
  have t1 : (1 : ℝ) ≤ (D : ℝ) ^ i := one_le_pow₀ (by linarith)
  have d0 : 0 ≤ dd n D := (exp_pos _).le
  refine (rate_small hq (fun a ha v => hc a (X.lev_F i y a ha) v) (gam_pos _ _ _).le (by positivity)
    d0).trans ?_
  have a : (D : ℝ) ^ i * dd n D ≤ exp (-((n : ℝ) / D / 2)) := by
    calc
      _ ≤ exp ((n : ℝ) / D / 2) * exp (-((n : ℝ) / D)) :=
        mul_le_mul_of_nonneg_right ((B.pow_le hi).trans B.nd) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  calc
    _ ≤ exp (4 * n * (D : ℝ) ^ i) * exp (-((n : ℝ) / D / 2)) ^ #(X.F i y) := by
      gcongr; exact B.gam_le i
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_add]
      refine exp_le_exp.mpr ?_
      have c := X.F_card i hi y hy
      have e := B.n_eq; have b := B.ratio
      set β := (n : ℝ) / D
      have b0 : 0 < β := by linarith
      have h : 4 * (D : ℝ) ^ 4 * D ^ i * (β / 2) ≤ #(X.F i y) * (β / 2) := by gcongr
      have h2 : 4 * (D : ℝ) ^ 4 * D ^ i * (β / 2) = 2 * D ^ 3 * (n * D ^ i) := by rw [e]; ring
      have h3 : (n : ℝ) ≤ n * D ^ i := le_mul_of_one_le_right (by linarith) t1
      have h4 : (5 : ℝ) ≤ D ^ 3 :=
        le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ D) (by norm_num))
      have h5 : 5 * (n * (D : ℝ) ^ i) ≤ D ^ 3 * (n * D ^ i) := by gcongr
      nlinarith

lemma mean_test (T : Finset (W n)) {y : W n} (hy : X.l y ≤ i) :
    E (law q) (rate R (gam n D i) (Meets R D T) (X.F i y)) ≤
      lim D i (#T / 2 ^ n) + del n D := by
  have D1 := B.D1; have n1 := B.n_big; have b := B.ratio
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have t1 : (1 : ℝ) ≤ (D : ℝ) ^ i := one_le_pow₀ (by linarith)
  have q0 : 0 ≤ qq n D := (exp_pos _).le
  have e2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hα : (#T : ℝ) ≤ #T / 2 ^ n * 2 ^ n := (div_mul_cancel₀ _ m0.ne').ge
  have c := X.F_card i hi y hy
  have hc' : ∀ a ∈ X.F i y, ∀ v, q a v ≤ (D : ℝ) ^ i / 2 ^ n :=
    fun a ha v => hc a (X.lev_F i y a ha) v
  have D4 : (1 : ℝ) ≤ D ^ 4 := one_le_pow₀ (by linarith)
  by_cases h0 : i = 0
  · subst h0
    have c2 : 2 * 1 ≤ #(X.F 0 y) := by
      have : (2 : ℝ) ≤ #(X.F 0 y) := by rw [pow_zero, mul_one] at c; linarith
      exact_mod_cast this
    obtain ⟨F, hF, hd⟩ := exists_blocks 2 1 _ c2
    refine (rate_test hq hc' (gam_pos _ _ _).le (by positivity) q0 hα F hF hd).trans ?_
    simp only [lim, gam, ite_true, pow_zero, Nat.cast_one, one_mul, pow_one, Nat.cast_ofNat]
    refine add_le_add le_rfl ?_
    calc
      _ ≤ exp ((n : ℝ) / D) * (exp 1 * qq n D) := by gcongr
      _ ≤ _ := by
        rw [qq, del, ← exp_add, ← exp_add]
        exact exp_le_exp.mpr (by linarith)
  · have c4 : 4 * (D ^ 4 * D ^ i) ≤ #(X.F i y) := by
      rw [← mul_assoc]; exact_mod_cast c
    obtain ⟨F, hF, hd⟩ := exists_blocks 4 _ _ c4
    refine (rate_test hq hc' (gam_pos _ _ _).le (by positivity) q0 hα F hF hd).trans ?_
    refine add_le_add (le_of_eq ?_) ?_
    · rw [lim, ite_eq_right h0]; push_cast; ring
    have a : (D : ℝ) ^ i * qq n D ≤ exp (-(9 * ((n : ℝ) / D))) := by
      calc
        _ ≤ exp ((n : ℝ) / D / 2) * exp (-(10 * ((n : ℝ) / D))) :=
          mul_le_mul_of_nonneg_right ((B.pow_le hi).trans B.nd) (exp_pos _).le
        _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    have e4 : ((4 : ℕ) : ℝ) ≤ exp 2 := by
      have : exp (2 : ℝ) = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      rw [this]; push_cast; nlinarith
    calc
      _ ≤ exp (4 * n * (D : ℝ) ^ i) *
          (exp 2 * exp (-(9 * ((n : ℝ) / D))) ^ (D ^ 4 * D ^ i)) := by
        gcongr; exact B.gam_le i
      _ ≤ _ := by
        rw [← exp_nat_mul, ← exp_add, ← exp_add, del]
        refine exp_le_exp.mpr ?_
        have e := B.n_eq
        push_cast
        have h1 : (D : ℝ) ^ 4 * D ^ i * -(9 * ((n : ℝ) / D)) = -(9 * D ^ 3 * (n * D ^ i)) := by
          field_simp
        rw [h1]
        have h2 : (n : ℝ) ≤ n * D ^ i := le_mul_of_one_le_right (by linarith) t1
        have h3 : (n : ℝ) / D ≤ n := div_le_self (by linarith) (by linarith)
        have h4 : (1 : ℝ) ≤ D ^ 3 := one_le_pow₀ (by linarith)
        have h5 : 1 * (n * (D : ℝ) ^ i) ≤ D ^ 3 * (n * D ^ i) := by gcongr
        nlinarith

end means

lemma level_deg {i : ℕ} (hi : i ≤ L) :
    (1 + (D : ℝ) ^ (7 + i) * ((25 / 26) ^ n * 2 ^ n)) * K ≤ del n D * 2 ^ n := by
  refine le_trans ?_ B.deg
  have := B.pow_le hi
  rw [pow_add]
  gcongr

end Big

/-- The requirements on the samples at one level. -/
def Fine (X : Design n D L I) (R : W n → W n → Prop) (Q i : ℕ) (Y : Finset (W n))
    (V : I → W n) : Prop :=
  (∀ y, X.l y ≤ i → rate R (gam n D i) (Small R D) (X.F i y) V ≤ exp (-(3 * n))) ∧
  (∀ T : Fin Q → Option (Fin n) → W n,
    ∑ y ∈ Y, rate R (gam n D i) (Meets R D (cover R T)) (X.F i y) V ≤
      #Y * lim D i (#(cover R T) / 2 ^ n) + 3 * del n D * 2 ^ n) ∧
  (i ≤ 1 → ∀ a, (#{x | ∃ u ∈ X.J 0 x, X.lev u = i ∧ ¬R a (V u)} : ℝ) ≤
    1 / (2 * (D : ℝ) ^ 2) * 2 ^ n)

lemma fine_congr {X : Design n D L I} {R : W n → W n → Prop} {i : ℕ} {Y : Finset (W n)}
    {V V' : I → W n} (h : ∀ a, X.lev a = i → V a = V' a) (hF : Fine X R Q i Y V) :
    Fine X R Q i Y V' := by
  have r (A : (Option (Fin n) → W n) → Prop) (y : W n) :
      rate R (gam n D i) A (X.F i y) V = rate R (gam n D i) A (X.F i y) V' :=
    rate_depends _ _ _ fun a ha => h a (X.lev_F i y a (mem_coe.mp ha))
  have s (a x : W n) : (∃ u ∈ X.J 0 x, X.lev u = i ∧ ¬R a (V u)) ↔
      ∃ u ∈ X.J 0 x, X.lev u = i ∧ ¬R a (V' u) :=
    exists_congr fun u => and_congr_right fun _ => and_congr_right fun hu => by rw [h u hu]
  simpa only [Fine, r, s] using hF

/-- Samples satisfy the requirements at one level with high probability. -/
theorem fine_prob (B : Big n D L K Q η) (X : Design n D L I) {R : W n → W n → Prop}
    (hR : ∀ a, (#{v | ¬R a v} : ℝ) ≤ η * 2 ^ n) {q : I → W n → ℝ} (hq : ∀ a, Weight (q a))
    {i : ℕ} (hi : i ≤ L) (hc : ∀ a, X.lev a = i → ∀ v, q a v ≤ (D : ℝ) ^ i / 2 ^ n)
    {Y : Finset (W n)} (hY : ∀ y ∈ Y, X.l y ≤ i) :
    (n + 1) * Pr (law q) (fun V => ¬Fine X R Q i Y V) ≤ 3 / 1000 := by
  have D1 := B.D1
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  have hw := law_weight hq
  have G0 := (gam_pos n D i).le
  have Δ0 : 0 < del n D := exp_pos _
  let e := exp (-(del n D * K))
  have e0 : 0 < e := exp_pos _
  have p1 : Pr (law q) (fun V => ∃ y, X.l y ≤ i ∧
      exp (-(3 * n)) ≤ rate R (gam n D i) (Small R D) (X.F i y) V) ≤ 2 ^ n * exp (-(3 * n)) := by
    have := Pr_exists_le hw (fun y V => X.l y ≤ i ∧
      exp (-(3 * n)) ≤ rate R (gam n D i) (Small R D) (X.F i y) V) (c := exp (-(3 * n)))
      fun y => ?_
    · simpa using this
    · by_cases hy : X.l y ≤ i
      swap
      · refine (Pr_mono hw (B := fun _ => False) fun V _ hV => hy hV.1).trans ?_
        rw [Pr]; simp only [ind_neg not_false]
        rw [E_const hw]; exact (exp_pos _).le
      refine (Pr_mono hw fun V _ hV => hV.2).trans
        (markov' hw (fun V => rate_nonneg G0 _ _ V) (exp_pos _) ?_)
      refine (B.mean_small X hq hi hc hy).trans_eq ?_
      rw [← exp_add]; congr 1; ring
  have p2 : Pr (law q) (fun V => ∃ T : Fin Q → Option (Fin n) → W n,
      #Y * lim D i (#(cover R T) / 2 ^ n) + 3 * del n D * 2 ^ n ≤
        ∑ y ∈ Y, rate R (gam n D i) (Meets R D (cover R T)) (X.F i y) V) ≤
      2 ^ (n * ((n + 1) * Q)) * e := by
    have := Pr_exists_le hw (fun (T : Fin Q → Option (Fin n) → W n) V =>
      #Y * lim D i (#(cover R T) / 2 ^ n) + 3 * del n D * 2 ^ n ≤
        ∑ y ∈ Y, rate R (gam n D i) (Meets R D (cover R T)) (X.F i y) V) (c := e) fun T => ?_
    · refine this.trans_eq ?_
      congr 1
      simp [← pow_mul, mul_assoc]
    · set α := (#(cover R T) : ℝ) / 2 ^ n
      have := X.tail hq i K Δ0 (B.level_deg hi)
        (fun y V => if y ∈ Y then rate R (gam n D i) (Meets R D (cover R T)) (X.F i y) V else 0)
        (fun y => if y ∈ Y then lim D i α + del n D else 0)
        (fun y V => by split_ifs; exacts [rate_nonneg G0 _ _ V, le_rfl])
        (fun y V => by split_ifs; exacts [min_le_left _ _, zero_le_one])
        (fun y V V' h => by
          split_ifs
          · exact rate_depends _ _ _ fun a ha => h a (X.F_sub i y ha)
          · rfl)
        (fun y => by
          by_cases hy : y ∈ Y
          · simp only [hy, ite_true]; exact B.mean_test X hq hi hc _ (hY y hy)
          · simp only [hy, ite_false]; exact (E_const hw 0).le)
      refine (Pr_mono hw fun V _ hV => ?_).trans this
      simp only [sum_ite_mem, univ_inter]
      refine le_trans ?_ hV
      rw [sum_const, nsmul_eq_mul]
      have : (#Y : ℝ) ≤ 2 ^ n := by
        have := card_le_univ Y
        have := (Nat.cast_le (α := ℝ)).mpr this
        simpa using this
      have : (#Y : ℝ) * del n D ≤ 2 ^ n * del n D := by gcongr
      linarith
  have p3 : Pr (law q) (fun V => i ≤ 1 ∧ ∃ a, 1 / (2 * (D : ℝ) ^ 2) * 2 ^ n ≤
      (#{x | ∃ u ∈ X.J 0 x, X.lev u = i ∧ ¬R a (V u)} : ℝ)) ≤ 2 ^ (n * ((n + 1) * Q)) * e := by
    by_cases h1 : i ≤ 1
    swap
    · refine (Pr_mono hw (B := fun _ => False) fun V _ hV => h1 hV.1).trans ?_
      rw [Pr]; simp only [ind_neg not_false]
      rw [E_const hw]; positivity
    refine (Pr_mono hw fun V _ hV => hV.2).trans ?_
    have := Pr_exists_le hw (fun a V => 1 / (2 * (D : ℝ) ^ 2) * 2 ^ n ≤
      (#{x | ∃ u ∈ X.J 0 x, X.lev u = i ∧ ¬R a (V u)} : ℝ)) (c := e) fun a => ?_
    · refine this.trans ?_
      have : (Fintype.card (W n) : ℝ) = 2 ^ n := by simp
      rw [this]
      gcongr
      · norm_num
      · have := B.Qpos
        nlinarith [Nat.zero_le n, Nat.mul_le_mul (Nat.le_add_left 1 n) this]
    · have := X.tail hq 0 K Δ0 (B.level_deg (Nat.zero_le L))
        (fun x V => ind (∃ u ∈ X.J 0 x, X.lev u = i ∧ ¬R a (V u))) (fun _ => (D : ℝ) ^ 8 * η)
        (fun x V => ind_nonneg _) (fun x V => ind_le_one _)
        (fun x V V' h => by
          have : (∃ u ∈ X.J 0 x, X.lev u = i ∧ ¬R a (V u)) ↔
              ∃ u ∈ X.J 0 x, X.lev u = i ∧ ¬R a (V' u) :=
            exists_congr fun u => and_congr_right fun hu => by rw [h u (mem_coe.mpr hu)]
          simp only [this])
        (fun x => by
          refine (Pr_exists hw (X.J 0 x) fun u V => X.lev u = i ∧ ¬R a (V u)).trans ?_
          refine (sum_le_card_nsmul _ _ (D * η) fun u _ => ?_).trans ?_
          · by_cases hu : X.lev u = i
            swap
            · refine (Pr_mono hw (B := fun _ => False) fun V _ hV => hu hV.1).trans ?_
              rw [Pr]; simp only [ind_neg not_false]
              rw [E_const hw]; exact mul_nonneg (Nat.cast_nonneg _) B.η0
            simp only [hu, true_and]
            rw [Pr, E_coord hq u fun v => ind (¬R a v)]
            calc
              _ ≤ ∑ v, (D : ℝ) ^ i / 2 ^ n * ind (¬R a v) := sum_le_sum fun v _ =>
                mul_le_mul_of_nonneg_right (hc u hu v) (ind_nonneg _)
              _ = (D : ℝ) ^ i * (#{v | ¬R a v} / 2 ^ n) := by
                rw [← mul_sum, sum_ind]; ring
              _ ≤ D * η := by
                have a1 : (D : ℝ) ^ i ≤ D := (pow_le_pow_right₀ (by linarith) h1).trans_eq (pow_one _)
                have a2 : (#{v | ¬R a v} : ℝ) / 2 ^ n ≤ η := (div_le_iff₀ m0).mpr (hR a)
                gcongr
          · have a1 : (#(X.J 0 x) : ℝ) ≤ D ^ 7 := by exact_mod_cast X.J_card 0 x
            rw [nsmul_eq_mul]
            have := mul_nonneg (by linarith : (0 : ℝ) ≤ D) B.η0
            calc _ ≤ (D : ℝ) ^ 7 * (D * η) := by gcongr
              _ = _ := by ring)
      refine (Pr_mono hw fun V _ hV => ?_).trans this
      rw [sum_ind, sum_const, nsmul_eq_mul]
      refine le_trans ?_ hV
      have a1 := B.hη
      have a2 := B.del_small
      have a3 : ((#(univ : Finset (W n)) : ℕ) : ℝ) = 2 ^ n := by simp
      rw [a3]
      have a4 : (D : ℝ) ^ 8 * η + 2 * del n D ≤ 1 / (2 * D ^ 2) := by
        have : 1 / (8 * (D : ℝ) ^ 2) + 2 * (1 / (16 * D ^ 2)) ≤ 1 / (2 * D ^ 2) := by
          have : (0 : ℝ) < D ^ 2 := by positivity
          field_simp; norm_num
        linarith
      calc _ = ((D : ℝ) ^ 8 * η + 2 * del n D) * 2 ^ n := by ring
        _ ≤ _ := by gcongr
  have tot : Pr (law q) (fun V => ¬Fine X R Q i Y V) ≤
      2 ^ n * exp (-(3 * n)) + (2 ^ (n * ((n + 1) * Q)) * e + 2 ^ (n * ((n + 1) * Q)) * e) := by
    refine le_trans (Pr_mono hw fun V _ hV => ?_) ((Pr_or hw _ _).trans (add_le_add p1
      ((Pr_or hw _ _).trans (add_le_add p2 p3))))
    by_contra hn
    push Not at hn
    exact hV ⟨fun y hy => (hn.1 y hy).le, fun T => (hn.2.1 T).le, fun h a => (hn.2.2 h a).le⟩
  have r1 := B.rows
  have r2 := B.tests
  calc
    _ ≤ (n + 1) * (2 ^ n * exp (-(3 * n)) +
        (2 ^ (n * ((n + 1) * Q)) * e + 2 ^ (n * ((n + 1) * Q)) * e)) := by gcongr
    _ = (n + 1) * 2 ^ n * exp (-(3 * n)) + 2 * (2 ^ (n * ((n + 1) * Q)) * (n + 1) * e) := by ring
    _ ≤ _ := by simp only [e]; linarith

/-- One choice of samples satisfies every requirement. -/
theorem exists_samples (B : Big n D L K Q η) (X : Design n D L I) {R : W n → W n → Prop}
    (hR : ∀ a, (#{v | ¬R a v} : ℝ) ≤ η * 2 ^ n) (c : Columns R D L) :
    ∃ V : I → W n, X.Calm R V ∧ (∀ i, 1 ≤ i → i ≤ L → Fine X R Q i {y | X.l y ≤ i} V) ∧
      Fine X R Q 0 {y | X.height R V y = 0} V := by
  have D1 := B.D1
  have n1 := B.n_big
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  let q (a : I) : W n → ℝ := unif (c.S (X.lev a))
  have cp (a) : (0 : ℝ) < #(c.S (X.lev a)) :=
    (mul_pos (exp_pos _) m0).trans_le (c.card _ (X.lev_le a))
  have hq (a) : Weight (q a) := unif_weight (card_pos.mp (by exact_mod_cast cp a))
  have hw := law_weight hq
  have dens (i : ℕ) (a : I) (ha : X.lev a = i) (v : W n) : q a v ≤ (D : ℝ) ^ i / 2 ^ n := by
    simp only [q, unif]
    split_ifs
    swap
    · positivity
    have c1 := c.card _ (X.lev_le a)
    rw [ha] at c1 ⊢
    have e1 : exp (10 * i) ≤ (D : ℝ) ^ i := by
      have : exp (10 * (i : ℝ)) = exp 10 ^ i := by rw [← exp_nat_mul]; congr 1; ring
      rw [this]
      gcongr
      have : exp (10 : ℝ) = exp 1 ^ 10 := by rw [← exp_nat_mul]; norm_num
      rw [this]
      calc exp 1 ^ 10 ≤ (3 : ℝ) ^ 10 := by
            gcongr; exact exp_one_lt_three.le
        _ ≤ _ := by norm_num at D1 ⊢; linarith
    rw [inv_le_comm₀ (by have := cp a; rwa [ha] at this) (by positivity), inv_div]
    refine le_trans ?_ c1
    rw [exp_neg, div_eq_inv_mul]
    gcongr
  have stage1 : Pr (law q) (fun V => ¬X.Calm R V ∨
      ∃ i ∈ range (L + 1), ¬Fine X R Q i {y | X.l y ≤ i} V) < 1 := by
    refine (Pr_or hw _ _).trans_lt ?_
    have a := X.calm_prob B.hD c
    have b : Pr (law q) (fun V => ∃ i ∈ range (L + 1), ¬Fine X R Q i {y | X.l y ≤ i} V) ≤
        3 / 1000 := by
      refine (Pr_exists hw _ _).trans ?_
      have each (i) (hi : i ∈ range (L + 1)) :
          Pr (law q) (fun V => ¬Fine X R Q i {y | X.l y ≤ i} V) ≤ 3 / 1000 / (n + 1) := by
        rw [le_div_iff₀' (by positivity)]
        exact fine_prob B X hR hq (Nat.lt_succ_iff.mp (mem_range.mp hi)) (dens i)
          fun y hy => (mem_filter.mp hy).2
      refine (sum_le_card_nsmul _ _ _ each).trans ?_
      rw [card_range, nsmul_eq_mul]
      have hLn : L ≤ n := (Nat.lt_pow_self (by have := B.hD; omega)).le.trans B.hL
      have : ((L + 1 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hLn
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨V, _, hV⟩ := exists_good hw stage1
  push Not at hV
  obtain ⟨hC, hF⟩ := hV
  let q' (a : I) : W n → ℝ := if X.lev a = 0 then unif univ else unif {V a}
  have hq' (a) : Weight (q' a) := by
    simp only [q']; split_ifs
    exacts [unif_weight univ_nonempty, unif_weight (singleton_nonempty _)]
  have stage2 := fine_prob (Q := Q) B X hR hq' (Nat.zero_le L) (fun a ha v => by
    simp [q', ha, unif]) (Y := {y | X.height R V y = 0}) fun y hy =>
      (X.l_le_height R V y).trans (mem_filter.mp hy).2.le
  obtain ⟨V', hV', hF0⟩ := exists_good (law_weight hq') (A := fun V' =>
    ¬Fine X R Q 0 {y | X.height R V y = 0} V') (by
      have := Pr_nonneg (law_weight hq') fun V' => ¬Fine X R Q 0 {y | X.height R V y = 0} V'
      nlinarith)
  have same (a : I) (ha : 1 ≤ X.lev a) : V a = V' a := by
    have := law_pos hq' hV' a
    simp only [q', show X.lev a ≠ 0 by omega, ite_false] at this
    exact (mem_singleton.mp (unif_pos this)).symm
  refine ⟨V', X.calm_congr R V same hC, fun i h1 hi => ?_, ?_⟩
  · exact fine_congr (fun a ha => same a (by omega)) (hF i (mem_range.mpr (by omega)))
  · rw [← X.height_congr R V same]; exact not_not.mp hF0

end SpanningCube
