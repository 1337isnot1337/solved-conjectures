import Conjectures.LocRamSurvive
import Conjectures.LocRamRecursion
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Failure probabilities

Each of the assertions used in the recursion fails with small probability,
simultaneously for all lists, sets and orders.
-/

namespace LocRam

open Finset

section Basic

variable {K : Type*} [Fintype K] [DecidableEq K] {P : K → ℝ}

open Classical in
/-- The probability of an event. -/
noncomputable def pr (P : K → ℝ) (E : (K → Bool) → Prop) : ℝ :=
  ex P fun x => if E x then 1 else 0

variable (h0 : ∀ k, 0 ≤ P k) (h1 : ∀ k, P k ≤ 1)

include h0 h1

theorem pr_le_ex {E : (K → Bool) → Prop} {f : (K → Bool) → ℝ} (f0 : ∀ x, 0 ≤ f x)
    (hf : ∀ x, E x → 1 ≤ f x) : pr P E ≤ ex P f :=
  ex_mono h0 h1 fun x => by split_ifs with h; exacts [hf x h, f0 x]

theorem pr_mono {E F : (K → Bool) → Prop} (h : ∀ x, E x → F x) : pr P E ≤ pr P F :=
  pr_le_ex h0 h1 (fun x => by split_ifs <;> norm_num) fun x hx => (ite_eq_left (h x hx)).ge

theorem pr_or (E F : (K → Bool) → Prop) : pr P (fun x => E x ∨ F x) ≤ pr P E+pr P F := by
  unfold pr
  rw [← ex_add]
  refine ex_mono h0 h1 fun x => ?_
  by_cases h : E x <;> by_cases h' : F x <;> simp [h, h']

theorem pr_exists {ι : Type*} [Fintype ι] {E : ι → (K → Bool) → Prop} {r : ℝ}
    (h : ∀ i, pr P (E i) ≤ r) : pr P (fun x => ∃ i, E i x) ≤ Fintype.card ι*r := by
  classical
  have h2 : pr P (fun x => ∃ i, E i x) ≤ ex P fun x => ∑ i, if E i x then (1:ℝ) else 0 := by
    refine pr_le_ex h0 h1 (fun x => sum_nonneg fun i _ => by split_ifs <;> norm_num) ?_
    rintro x ⟨i, hi⟩
    exact (ite_eq_left hi).ge.trans (single_le_sum (f := fun i => if E i x then (1:ℝ) else 0)
      (fun i _ => by split_ifs <;> norm_num) (mem_univ i))
  rw [ex_sum] at h2
  refine h2.trans ((sum_le_card_nsmul _ _ r fun i _ => ?_).trans (by simp))
  refine le_of_eq_of_le ?_ (h i)
  unfold pr; congr!

theorem exists_not {E : (K → Bool) → Prop} (h : pr P E < 1) : ∃ x, ¬E x := by
  obtain ⟨x, hx⟩ := exists_lt_of_ex h0 h1 h
  refine ⟨x, fun hE => ?_⟩
  simp [hE] at hx

omit h0 h1 in
theorem pr_false {E : (K → Bool) → Prop} (h : ∀ x, ¬E x) : pr P E = 0 := by
  simp [pr, h, ex]

end Basic

variable {T : ℕ} {p w : ℝ}

theorem two_pow_le_exp (n : ℕ) : (2:ℝ)^n ≤ Real.exp n := by
  calc (2:ℝ)^n ≤ (Real.exp 1)^n :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]

theorem card_lists (T q h : ℕ) :
    (Fintype.card (Fin q → Fin h → Leaf T) : ℝ) = 2^(T*q*h) := by
  simp only [Leaf, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  push_cast; rw [← pow_mul, ← pow_mul]; congr 1; ring

theorem card_sets (T k : ℕ) : (#(powersetCard k (univ : Finset (Leaf T))) : ℝ) ≤ 2^(T*k) := by
  rw [card_powersetCard, card_univ]
  have : Fintype.card (Leaf T) = 2^T := by simp [Leaf]
  rw [this, pow_mul]
  exact_mod_cast Nat.choose_le_pow (2^T) k

section

variable (p0 : 0 ≤ p) (p1 : p ≤ 1/2) (w0 : 0 ≤ w) (w1 : w ≤ 1/2)

include p0 p1 w0 w1

theorem lists_fail {q h : ℕ} (q0 : 0 < q) {E : Bool → Fin T → (Fin q → Fin (h+1) → Leaf T) →
    (Coin T → Bool) → Prop} (hE : ∀ c j g, pr (bias T p w) (E c j g) ≤
      Real.exp (-(2*(T*q*(h+1) : ℕ)))) :
    pr (bias T p w) (fun x => ∃ c j g, E c j g x) ≤ 2*T*Real.exp (-T) := by
  have b0 (k) := (bias_mem (T := T) p0 p1 w0 (by linarith) k).1
  have b1 (k) := (bias_mem (T := T) p0 p1 w0 (by linarith) k).2
  have h1 (c j) : pr (bias T p w) (fun x => ∃ g, E c j g x) ≤ Real.exp (-T) := by
    refine (pr_exists b0 b1 (hE c j)).trans ?_
    rw [card_lists]
    refine (mul_le_mul_of_nonneg_right (two_pow_le_exp _) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : T ≤ T*q*(h+1) := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have : (T:ℝ) ≤ (T*q*(h+1) : ℕ) := by exact_mod_cast this
    linarith
  refine (pr_exists b0 b1 fun c => pr_exists b0 b1 (h1 c)).trans (le_of_eq ?_)
  rw [Fintype.card_bool, Fintype.card_fin]; push_cast; ring

/-- Any lists in `q` branches contain a pair with the right base colours. -/
theorem two_fail {q h : ℕ} (q0 : 0 < q) (hs : (h+1)*(T*p) ≤ 1/2)
    (hl : 2*(T*q*(h+1) : ℕ) ≤ p/2*q.choose 2) :
    pr (bias T p w) (fun x => ¬∀ c, ∀ j < T, TwoGood x T j q h c) ≤ 2*T*Real.exp (-T) := by
  have b0 (k) := (bias_mem (T := T) p0 p1 w0 (by linarith) k).1
  have b1 (k) := (bias_mem (T := T) p0 p1 w0 (by linarith) k).2
  refine (pr_mono b0 b1 fun x hx => ?_).trans (lists_fail p0 p1 w0 w1 q0
    (E := fun c j g x => ∃ hg : Lists T j q (h+1) g, noTwo (fun e => hg.diag.joined T c e x) ≠ 0)
    fun c j g => ?_)
  · unfold TwoGood at hx
    push Not at hx
    obtain ⟨c, j, hj, g, hg, hx⟩ := hx
    refine ⟨c, ⟨j, hj⟩, g, hg, fun h0 => ?_⟩
    obtain ⟨i, i', hne, h⟩ := noTwo_eq_zero hg h0
    obtain ⟨k, hk⟩ := hx i i' hne
    exact hk (h k)
  · by_cases hg : Lists T j q (h+1) g
    · have e1 : pr (bias T p w) (fun x => ∃ hg : Lists T j q (h+1) g,
          noTwo (fun e => hg.diag.joined T c e x) ≠ 0) ≤
          ex (bias T p w) fun x => noTwo fun e => hg.diag.joined T c e x := by
        refine pr_le_ex b0 b1 (fun x => ?_) ?_
        · unfold noTwo; split_ifs <;> norm_num
        · rintro x ⟨_, hx⟩
          unfold noTwo at hx ⊢; split_ifs with h
          · exact le_rfl
          · exact absurd (ite_eq_right h) hx
      refine e1.trans
        ((hg.diag.two p0 p1 w0 (by linarith) j.2 (Nat.le_succ T) j.2 ?_ c).trans ?_)
      · refine (mul_le_mul_of_nonneg_left (c := T*p) ?_ (Nat.cast_nonneg _)).trans
          (show ((h+1 : ℕ):ℝ)*(T*p) ≤ 1/2 by push_cast; exact hs)
        have : lower T p w j T = ∑ i ∈ Ico (j.1+1) T, p :=
          sum_congr rfl fun i hi => ite_eq_right (mem_Ico.mp hi).2.ne
        rw [this, sum_const, nsmul_eq_mul, Nat.card_Ico]
        refine mul_le_mul_of_nonneg_right ?_ p0
        exact_mod_cast Nat.sub_le _ _
      · rw [Fintype.card_fin]
        exact Real.exp_le_exp.mpr (neg_le_neg hl)
    · refine le_trans (le_of_eq ?_) (Real.exp_nonneg _)
      exact pr_false (fun x ⟨h, _⟩ => hg h)

/-- Any lists in `q` branches contain four that are joined completely. -/
theorem four_fail {q h : ℕ} (hq : 4 ≤ q) (hs : (h+1:ℝ)^2*(T*p+w) ≤ 1/2)
    (h1 : 200000*(T*q*(h+1) : ℕ) ≤ (q:ℝ)^2*(p/2))
    (h2 : 200000*(T*q*(h+1) : ℕ) ≤ (q:ℝ)^3*(p/2)^3)
    (h3 : 200000*(T*q*(h+1) : ℕ) ≤ (q:ℝ)^4*(p/2)^6) :
    pr (bias T p w) (fun x => ¬∀ c, ∀ j < T, FourGood x (T+1) j q h c) ≤ 2*T*Real.exp (-T) := by
  have b0 (k) := (bias_mem (T := T) p0 p1 w0 (by linarith) k).1
  have b1 (k) := (bias_mem (T := T) p0 p1 w0 (by linarith) k).2
  refine (pr_mono b0 b1 fun x hx => ?_).trans (lists_fail p0 p1 w0 w1 (by omega)
    (E := fun c j g x => ∃ hg : Lists T j q (h+1) g,
      noFour (fun e => hg.full.joined (T+1) c e x) ≠ 0) fun c j g => ?_)
  · unfold FourGood at hx
    push Not at hx
    obtain ⟨c, j, hj, g, hg, hx⟩ := hx
    refine ⟨c, ⟨j, hj⟩, g, hg, fun h0 => ?_⟩
    obtain ⟨Q, hQ, h⟩ := noFour_eq_zero hg h0
    obtain ⟨i, hi, i', hi', hne, k, l, hk⟩ := hx Q hQ
    exact hk (h i hi i' hi' hne k l)
  · by_cases hg : Lists T j q (h+1) g
    · have e1 : pr (bias T p w) (fun x => ∃ hg : Lists T j q (h+1) g,
          noFour (fun e => hg.full.joined (T+1) c e x) ≠ 0) ≤
          ex (bias T p w) fun x => noFour fun e => hg.full.joined (T+1) c e x := by
        refine pr_le_ex b0 b1 (fun x => ?_) ?_
        · unfold noFour; split_ifs <;> norm_num
        · rintro x ⟨_, hx⟩
          unfold noFour at hx ⊢; split_ifs with h
          · exact le_rfl
          · exact absurd (ite_eq_right h) hx
      refine e1.trans ((hg.full.four p0 p1 w0 (by linarith) (j.2.trans (Nat.lt_succ_self T)) le_rfl
        j.2 ?_ c (l := 200000*(T*q*(h+1) : ℕ)) (by rwa [Fintype.card_fin])
        (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
        (by rwa [Fintype.card_fin])).trans ?_)
      · refine (mul_le_mul_of_nonneg_left (c := T*p+w) ?_ (Nat.cast_nonneg _)).trans
          (show (((h+1)^2 : ℕ):ℝ)*(T*p+w) ≤ 1/2 by push_cast; exact hs)
        have : lower T p w j (T+1) = ∑ i ∈ Ico (j.1+1) T, p+w := by
          rw [lower, sum_Ico_succ_top (by omega), ite_eq_left rfl]
          congr 1
          exact sum_congr rfl fun i hi => ite_eq_right (mem_Ico.mp hi).2.ne
        rw [this, sum_const, nsmul_eq_mul, Nat.card_Ico]
        refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ p0) _
        exact_mod_cast Nat.sub_le _ _
      · refine Real.exp_le_exp.mpr (le_of_eq ?_); ring
    · refine le_trans (le_of_eq ?_) (Real.exp_nonneg _)
      exact pr_false (fun x ⟨h, _⟩ => hg h)

/-- Common neighbours survive the noise. -/
theorem survive_fail (hT : 64 ≤ T) {a D H : ℕ} (a1 : a ≤ T) (H0 : 0 < H)
    (hD : (T:ℝ)^2 ≤ (1-w)^a*D) (hH : 16*(T:ℝ)^4 ≤ (1-w)^a*H) (c : Bool) :
    pr (bias T p w) (fun x => ¬Survive x c a D H ((1-w)^a)) ≤ Real.exp (-(T:ℝ)^2/64) := by
  have b0 (k) := (bias_mem (T := T) p0 p1 w0 (by linarith) k).1
  have b1 (k) := (bias_mem (T := T) p0 p1 w0 (by linarith) k).2
  let 𝒴 := powersetCard H (univ : Finset (Leaf T))
  let 𝒜 := powersetCard a (univ : Finset (Leaf T))
  let E (i : 𝒴 × (Fin D → 𝒜)) (x : Coin T → Bool) : Prop :=
    (∀ l l', l ≠ l' → Disjoint (i.2 l).1 (i.2 l').1) ∧ (∀ l, Disjoint (i.2 l).1 i.1.1) ∧
    (∀ l, H ≤ 2*#{y ∈ i.1.1 | ∀ u ∈ (i.2 l).1, col T x u y = c}) ∧
      ∀ l, (4*#{y ∈ i.1.1 | ∀ u ∈ (i.2 l).1, col (T+1) x u y = c} : ℝ) < (1-w)^a*H
  refine (pr_mono b0 b1 (F := fun x => ∃ i, E i x) fun x hx => ?_).trans
    ((pr_exists b0 b1 (r := Real.exp (-((1-w)^a*H*D/16))) fun i => ?_).trans ?_)
  · unfold Survive at hx
    push Not at hx
    obtain ⟨Y, hY, A, hA, hAd, hAY, h1, h2⟩ := hx
    exact ⟨(⟨Y, mem_powersetCard.mpr ⟨subset_univ _, hY⟩⟩,
      fun l => ⟨A l, mem_powersetCard.mpr ⟨subset_univ _, hA l⟩⟩), hAd, hAY, h1, h2⟩
  · by_cases hi : (∀ l l', l ≠ l' → Disjoint (i.2 l).1 (i.2 l').1) ∧
        ∀ l, Disjoint (i.2 l).1 i.1.1
    · refine le_trans (pr_le_ex b0 b1 (fun x => ?_) fun x hx => ?_)
        (survive_prob p0 p1 w0 (by linarith) c (H := H) i.1.1 (fun l => (i.2 l).1)
          (fun l => (mem_powersetCard.mp (i.2 l).2).2) hi.1 hi.2)
      · split_ifs <;> norm_num
      · exact (ite_eq_left hx.2.2).ge
    · refine le_trans (le_of_eq ?_) (Real.exp_nonneg _)
      exact pr_false (fun x hx => hi ⟨hx.1, hx.2.1⟩)
  · have hc : (Fintype.card (𝒴 × (Fin D → 𝒜)) : ℝ) ≤ Real.exp (T*H+T*a*D) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
        Fintype.card_coe]
      push_cast
      have h1 := card_sets T H
      have h2 := card_sets T a
      calc _ ≤ (2:ℝ)^(T*H)*((2:ℝ)^(T*a))^D := by gcongr
        _ = (2:ℝ)^(T*H+T*a*D) := by rw [← pow_mul, ← pow_add]
        _ ≤ _ := (two_pow_le_exp _).trans (by push_cast; exact le_rfl)
    refine (mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    set b := (1-w)^a
    have T1 : (64:ℝ) ≤ T := by exact_mod_cast hT
    have a1' : (a:ℝ) ≤ T := by exact_mod_cast a1
    have H1 : (1:ℝ) ≤ H := by exact_mod_cast H0
    have D0 : (0:ℝ) ≤ D := Nat.cast_nonneg _
    have e1 : (T:ℝ)^2*H ≤ b*H*D := by nlinarith
    have e2 : 16*(T:ℝ)^4*D ≤ b*H*D := mul_le_mul_of_nonneg_right hH D0
    have e3 : (T:ℝ)*a*D ≤ T^4*D/2 := by
      have : (T:ℝ)*a ≤ T^4/2 := by
        calc (T:ℝ)*a ≤ T*T := by gcongr
          _ ≤ T*T*(T*T/2) := le_mul_of_one_le_right (by positivity) (by nlinarith)
          _ = _ := by ring
      nlinarith
    have e4 : (T:ℝ)*H ≤ T^2*H/64 := by
      have : (T:ℝ) ≤ T^2/64 := by nlinarith
      nlinarith
    have e5 : (T:ℝ)^2 ≤ T^2*H := le_mul_of_one_le_right (by positivity) H1
    linarith

/-- No set of moderate size has only one colour. -/
theorem mono_fail {t : ℕ} (t1 : 0 < t) (ht : (1-w)^(t-1) ≤ (1/16:ℝ)^T) :
    pr (bias T p w) (fun x => ¬∀ c, ∀ S, #S = t → ¬Mono (T+1) x c S) ≤ 2*(1/2:ℝ)^T := by
  have b0 (k) := (bias_mem (T := T) p0 p1 w0 (by linarith) k).1
  have b1 (k) := (bias_mem (T := T) p0 p1 w0 (by linarith) k).2
  let 𝒮 := powersetCard t (univ : Finset (Leaf T))
  have h1 : (1-w)^t.choose 2 ≤ (1/4:ℝ)^(T*t) := by
    refine (pow_le_pow_iff_left₀ (pow_nonneg (by linarith) _) (by positivity) two_ne_zero).mp ?_
    have : t.choose 2*2 = (t-1)*t := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self t).two_dvd, mul_comm]
    rw [← pow_mul, this, pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg (by linarith) _) ht t).trans (le_of_eq ?_)
    rw [← pow_mul, ← pow_mul, mul_comm (T*t) 2, pow_mul (1/4:ℝ) 2]; norm_num
  have h2 (c : Bool) (S : 𝒮) : pr (bias T p w) (fun x => Mono (T+1) x c S.1) ≤
      (1/4:ℝ)^(T*t) := by
    have h3 := mono_prob p0 p1 w0 w1 c S.1
    rw [(mem_powersetCard.mp S.2).2] at h3
    refine le_trans (le_of_eq ?_) (h3.trans h1)
    unfold pr; congr!
  refine (pr_mono b0 b1 (F := fun x => ∃ c, ∃ S : 𝒮, Mono (T+1) x c S.1) fun x hx => ?_).trans
    ((pr_exists b0 b1 fun c => pr_exists b0 b1 (h2 c)).trans ?_)
  · push Not at hx
    obtain ⟨c, S, hS, h⟩ := hx
    exact ⟨c, ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hS⟩⟩, h⟩
  · rw [Fintype.card_bool, Fintype.card_coe]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc _ ≤ (2:ℝ)^(T*t)*(1/4)^(T*t) := by gcongr; exact card_sets T t
      _ = (1/2)^(T*t) := by rw [← mul_pow]; norm_num
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_right _ t1)

end

end LocRam
