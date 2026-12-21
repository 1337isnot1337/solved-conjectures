import Conjectures.LocRamFail
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# One colouring with all the required properties

The numbers of branches and the lengths of the lists are powers of `T` up to
rounding. A small extra power of `T` takes care of all constants and logarithms.
-/

namespace LocRam

open Finset

theorem e_mul (a b : ℝ) : (2:ℝ)^a*2^b = 2^(a+b) := (Real.rpow_add two_pos a b).symm

theorem e_pow (a : ℝ) (n : ℕ) : ((2:ℝ)^a)^n = 2^(a*n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]

theorem e_le {a b : ℝ} (h : a ≤ b) : (2:ℝ)^a ≤ 2^b :=
  Real.rpow_le_rpow_of_exponent_le one_le_two h

theorem e_pos (a : ℝ) : 0 < (2:ℝ)^a := Real.rpow_pos_of_pos two_pos a

/-- The chance of a coin in the tree. -/
noncomputable def pp (e L : ℝ) : ℝ := 2^(-(2+e)*L)

/-- The length of the lists for pairs. -/
noncomputable def h₂ (e L : ℝ) : ℕ := ⌊(2:ℝ)^((1+e/2)*L)⌋₊

/-- The length of the lists for cliques of order `2 ^ x`. -/
noncomputable def h₄ (e L x : ℝ) : ℕ := ⌊(2:ℝ)^(x/2+e*L+1)⌋₊

/-- The number of branches for cliques of order `2 ^ x`. -/
noncomputable def q₄ (e L x : ℝ) : ℕ := ⌈(2:ℝ)^((13/3+3*e)*L+x/6)⌉₊

theorem floor_bounds {y : ℝ} (hy : 0 ≤ y) :
    (2:ℝ)^y ≤ (⌊(2:ℝ)^y⌋₊:ℝ)+1 ∧ (⌊(2:ℝ)^y⌋₊:ℝ)+1 ≤ 2^(y+1) := by
  refine ⟨(Nat.lt_floor_add_one _).le, ?_⟩
  have h1 := Nat.floor_le (e_pos y).le
  have h2 : (1:ℝ) ≤ 2^y := Real.one_le_rpow one_le_two hy
  rw [Real.rpow_add two_pos, Real.rpow_one]; linarith

theorem ceil_bounds {y : ℝ} (hy : 0 ≤ y) :
    (2:ℝ)^y ≤ (⌈(2:ℝ)^y⌉₊:ℝ) ∧ (⌈(2:ℝ)^y⌉₊:ℝ) ≤ 2^(y+1) := by
  refine ⟨Nat.le_ceil _, ?_⟩
  have h1 := Nat.ceil_lt_add_one (e_pos y).le
  have h2 : (1:ℝ) ≤ 2^y := Real.one_le_rpow one_le_two hy
  rw [Real.rpow_add two_pos, Real.rpow_one]; linarith

variable {T : ℕ} {e L w : ℝ}

theorem pp_half (e0 : 0 < e) (hL : 100 ≤ L) : pp e L ≤ 1/2 := by
  refine (e_le (b := -1) ?_).trans (by norm_num [Real.rpow_neg_one])
  nlinarith

theorem two_params (e0 : 0 < e) (e1 : e ≤ 1/10) (hL : 100 ≤ L) (heL : 100 ≤ e*L)
    (hT : (T:ℝ) = 2^L) :
    (h₂ e L+1)*(T*pp e L) ≤ 1/2 ∧
      2*((T*T^5*(h₂ e L+1) : ℕ):ℝ) ≤ pp e L/2*((T^5).choose 2 : ℕ) := by
  have L0 : 0 < L := by linarith
  have hh := (floor_bounds (y := (1+e/2)*L) (by positivity)).2
  have half : (1/2:ℝ) = 2^(-1:ℝ) := by norm_num [Real.rpow_neg_one]
  constructor
  · calc _ ≤ (2:ℝ)^((1+e/2)*L+1)*(2^L*2^(-(2+e)*L)) := by
          rw [hT, pp]; exact mul_le_mul_of_nonneg_right hh (by positivity)
      _ = 2^((1+e/2)*L+1+(L+-(2+e)*L)) := by rw [e_mul, e_mul]
      _ ≤ _ := by rw [half]; exact e_le (by linarith)
  · have hq : (2:ℝ) ≤ T^5 := by
      rw [hT, e_pow]
      calc (2:ℝ) = 2^(1:ℝ) := (Real.rpow_one 2).symm
        _ ≤ _ := e_le (by push_cast; linarith)
    have hc : ((T:ℝ)^5)^2/4 ≤ ((T^5).choose 2 : ℕ) := by
      rw [Nat.cast_choose_two]; push_cast; nlinarith
    have key : 2*(T:ℝ)*(h₂ e L+1) ≤ pp e L/8*T^5 := by
      have e8 : (1/8:ℝ) = 2^(-3:ℝ) := by
        rw [show (-3:ℝ) = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg two_pos.le, Real.rpow_natCast]
        norm_num
      calc 2*(T:ℝ)*(h₂ e L+1) ≤ 2^(1:ℝ)*2^L*2^((1+e/2)*L+1) := by
            rw [hT, Real.rpow_one]; exact mul_le_mul_of_nonneg_left hh (by positivity)
        _ = 2^(1+L+((1+e/2)*L+1)) := by rw [e_mul, e_mul]
        _ ≤ 2^(-3+-(2+e)*L+L*(5:ℕ)) := e_le (by push_cast; nlinarith)
        _ = _ := by rw [← e_mul, ← e_mul, ← e_pow, ← hT, ← e8, pp]; ring
    have p0 : 0 < pp e L := e_pos _
    push_cast
    calc 2*((T:ℝ)*T^5*(h₂ e L+1)) = T^5*(2*T*(h₂ e L+1)) := by ring
      _ ≤ T^5*(pp e L/8*T^5) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = pp e L/2*((T^5)^2/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

theorem four_params (e0 : 0 < e) (e1 : e ≤ 1/10) (hL : 100 ≤ L) (heL : 100 ≤ e*L)
    (hT : (T:ℝ) = 2^L) (hw : w ≤ 2^(-(1-e)*L)) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ (1-4*e)*L) :
    4 ≤ q₄ e L x ∧ (h₄ e L x+1:ℝ)^2*(T*pp e L+w) ≤ 1/2 ∧
      200000*((T*q₄ e L x*(h₄ e L x+1) : ℕ):ℝ) ≤ (q₄ e L x:ℝ)^2*(pp e L/2) ∧
      200000*((T*q₄ e L x*(h₄ e L x+1) : ℕ):ℝ) ≤ (q₄ e L x:ℝ)^3*(pp e L/2)^3 ∧
      200000*((T*q₄ e L x*(h₄ e L x+1) : ℕ):ℝ) ≤ (q₄ e L x:ℝ)^4*(pp e L/2)^6 := by
  have L0 : 0 < L := by linarith
  have hh : (h₄ e L x+1:ℝ) ≤ 2^(x/2+e*L+1+1) :=
    (floor_bounds (y := x/2+e*L+1) (by positivity)).2
  have hq : (2:ℝ)^((13/3+3*e)*L+x/6) ≤ q₄ e L x := (ceil_bounds (y := (13/3+3*e)*L+x/6) (by positivity)).1
  have x2 : x ≤ L := by nlinarith
  have half : (1/2:ℝ) = 2^(-1:ℝ) := by norm_num [Real.rpow_neg_one]
  have hp : pp e L/2 = 2^(-(2+e)*L-1) := by
    rw [sub_eq_add_neg, ← e_mul, ← half, pp]; ring
  set q := q₄ e L x
  set h := h₄ e L x
  have q0 : (0:ℝ) < q := (e_pos _).trans_le hq
  have K : (200000:ℝ) ≤ 2^(18:ℝ) := by
    rw [show (18:ℝ) = ((18:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have lhs : 200000*(T:ℝ)*(h+1) ≤ 2^(20+(1+e)*L+x/2) := by
    calc 200000*(T:ℝ)*(h+1) ≤ 2^(18:ℝ)*2^L*2^(x/2+e*L+1+1) := by
          rw [hT]; gcongr
      _ = 2^(18+L+(x/2+e*L+1+1)) := by rw [e_mul, e_mul]
      _ = _ := by congr 1; ring
  have main (n m : ℕ) (hnm : 20+(1+e)*L+x/2 ≤ ((13/3+3*e)*L+x/6)*n+(-(2+e)*L-1)*m) :
      200000*((T*q*(h+1) : ℕ):ℝ) ≤ (q:ℝ)^(n+1)*(pp e L/2)^m := by
    push_cast
    calc 200000*((T:ℝ)*q*(h+1)) = q*(200000*T*(h+1)) := by ring
      _ ≤ q*(2^(((13/3+3*e)*L+x/6)*n+(-(2+e)*L-1)*m)) :=
          mul_le_mul_of_nonneg_left (lhs.trans (e_le hnm)) q0.le
      _ = q*((2^((13/3+3*e)*L+x/6))^n*(pp e L/2)^m) := by rw [← e_mul, ← e_pow, ← e_pow, ← hp]
      _ ≤ q*((q:ℝ)^n*(pp e L/2)^m) := by
          have : 0 ≤ pp e L/2 := by rw [hp]; exact (e_pos _).le
          gcongr
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : (4:ℝ) ≤ q := by
      refine le_trans ?_ hq
      calc (4:ℝ) = 2^((2:ℕ):ℝ) := by rw [Real.rpow_natCast]; norm_num
        _ ≤ _ := e_le (by push_cast; nlinarith)
    exact_mod_cast this
  · have h1 : (T:ℝ)*pp e L ≤ 2^(-(1-e)*L) := by
      rw [hT, pp, e_mul]; exact e_le (by linarith)
    calc _ ≤ ((2:ℝ)^(x/2+e*L+1+1))^2*(2^(-(1-e)*L)+2^(-(1-e)*L)) := by
          have : 0 ≤ (T:ℝ)*pp e L := by rw [hT, pp]; positivity
          refine (mul_le_mul_of_nonneg_left (add_le_add h1 hw) (by positivity)).trans ?_
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2) (by positivity)
      _ = 2^((x/2+e*L+1+1)*(2:ℕ)+(1+-(1-e)*L)) := by
          rw [← e_mul _ (1+_), ← e_mul 1, e_pow, Real.rpow_one]; ring
      _ ≤ _ := by rw [half]; exact e_le (by push_cast; linarith)
  · simpa using main 1 1 (by push_cast; nlinarith)
  · exact main 2 3 (by push_cast; nlinarith)
  · exact main 3 6 (by push_cast; nlinarith)

theorem small_sum (hT : 128 ≤ T) :
    2*T*Real.exp (-T)+(T+1)*(2*T*Real.exp (-T))+
      2*((T+1)*((2^T+1)*Real.exp (-(T:ℝ)^2/64)))+2*(1/2:ℝ)^T < 1 := by
  have t1 : (128:ℝ) ≤ T := by exact_mod_cast hT
  have h1 := Real.pow_div_factorial_le_exp (T:ℝ) (by positivity) 3
  have h2 : (6:ℝ) = (Nat.factorial 3 : ℕ) := by norm_num [Nat.factorial]
  rw [← h2] at h1
  have h3 : Real.exp (-T)*(T:ℝ)^3 ≤ 6 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
  have h4 : ((2:ℝ)^T+1)*Real.exp (-(T:ℝ)^2/64) ≤ 2*Real.exp (-T) := by
    have h5 : (2:ℝ)^T+1 ≤ 2*Real.exp T := by
      have := two_pow_le_exp T
      have := one_le_pow₀ (M₀ := ℝ) one_le_two (n := T)
      linarith
    refine (mul_le_mul_of_nonneg_right h5 (Real.exp_nonneg _)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) two_pos.le
    nlinarith
  have h6 : (1/2:ℝ)^T ≤ (1/2)^3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have x0 := Real.exp_pos (-(T:ℝ))
  set y := Real.exp (-(T:ℝ))
  have h7 : y*(T:ℝ)^2*128 ≤ 6 := by
    refine le_trans ?_ h3
    calc _ ≤ y*(T:ℝ)^2*T := mul_le_mul_of_nonneg_left t1 (by positivity)
      _ = _ := by ring
  have h8 : y*T*128 ≤ y*(T:ℝ)^2 := by
    calc _ ≤ y*T*T := mul_le_mul_of_nonneg_left t1 (by positivity)
      _ = _ := by ring
  have h9 : y*128 ≤ y*T := mul_le_mul_of_nonneg_left t1 x0.le
  have h10 := mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ 2*(T+1) by positivity)
  nlinarith

/-- The properties of the colouring used in the recursion. -/
structure Outcome (e L w : ℝ) (t : ℕ) (x : Coin T → Bool) : Prop where
  two : ∀ c, ∀ j < T, TwoGood x T j (T^5) (h₂ e L) c
  four : w ≤ 2^(-(1-e)*L) → ∀ a : ℕ, 1 ≤ a → Real.logb 2 a ≤ (1-4*e)*L →
    ∀ c, ∀ j < T, FourGood x (T+1) j (q₄ e L (Real.logb 2 a)) (h₄ e L (Real.logb 2 a)) c
  survive : ∀ c, ∀ a ≤ T, ∀ H : ℕ, H ≤ 2^T → 0 < H → 16*(T:ℝ)^4 ≤ (1-w)^a*H →
    Survive x c a ⌈(T:ℝ)^2/(1-w)^a⌉₊ H ((1-w)^a)
  mono : 0 < t → (1-w)^(t-1) ≤ (1/16:ℝ)^T → ∀ c S, #S = t → ¬Mono (T+1) x c S

theorem exists_outcome (e0 : 0 < e) (e1 : e ≤ 1/10) (hL : 100 ≤ L) (heL : 100 ≤ e*L)
    (hT : (T:ℝ) = 2^L) (T1 : 128 ≤ T) (w0 : 0 ≤ w) (w1 : w ≤ 1/2) (t : ℕ) :
    ∃ x : Coin T → Bool, Outcome e L w t x := by
  have p0 : 0 ≤ pp e L := (e_pos _).le
  have p1 := pp_half e0 hL
  have b0 (k) := (bias_mem (T := T) p0 p1 w0 (by linarith) k).1
  have b1 (k) := (bias_mem (T := T) p0 p1 w0 (by linarith) k).2
  have T0 : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  let P := bias T (pp e L) w
  let E₁ (x : Coin T → Bool) : Prop := ¬∀ c, ∀ j < T, TwoGood x T j (T^5) (h₂ e L) c
  let G₂ (a : ℕ) : Prop := w ≤ 2^(-(1-e)*L) ∧ 1 ≤ a ∧ Real.logb 2 a ≤ (1-4*e)*L
  let E₂ (a : Fin (T+1)) (x : Coin T → Bool) : Prop := G₂ a ∧ ¬∀ c, ∀ j < T,
    FourGood x (T+1) j (q₄ e L (Real.logb 2 a.1)) (h₄ e L (Real.logb 2 a.1)) c
  let G₃ (a H : ℕ) : Prop := 0 < H ∧ 16*(T:ℝ)^4 ≤ (1-w)^a*H
  let E₃ (c : Bool) (a : Fin (T+1)) (H : Fin (2^T+1)) (x : Coin T → Bool) : Prop :=
    G₃ a H ∧ ¬Survive x c a ⌈(T:ℝ)^2/(1-w)^a.1⌉₊ H ((1-w)^a.1)
  let G₄ : Prop := 0 < t ∧ (1-w)^(t-1) ≤ (1/16:ℝ)^T
  let E₄ (x : Coin T → Bool) : Prop := G₄ ∧ ¬∀ c, ∀ S, #S = t → ¬Mono (T+1) x c S
  have f1 : pr P E₁ ≤ 2*T*Real.exp (-T) := by
    obtain ⟨h1, h2⟩ := two_params e0 e1 hL heL hT
    exact two_fail p0 p1 w0 w1 (by positivity) h1 h2
  have f2 (a : Fin (T+1)) : pr P (E₂ a) ≤ 2*T*Real.exp (-T) := by
    by_cases hG : G₂ a
    · have ha : (1:ℝ) ≤ a.1 := by exact_mod_cast hG.2.1
      obtain ⟨h1, h2, h3, h4, h5⟩ := four_params e0 e1 hL heL hT hG.1
        (Real.logb_nonneg one_lt_two ha) hG.2.2
      exact (pr_mono b0 b1 fun x hx => hx.2).trans (four_fail p0 p1 w0 w1 h1 h2 h3 h4 h5)
    · rw [pr_false fun x hx => hG hx.1]; positivity
  have f3 (c a H) : pr P (E₃ c a H) ≤ Real.exp (-(T:ℝ)^2/64) := by
    by_cases hG : G₃ a H
    · have hb : 0 < (1-w)^a.1 := pow_pos (by linarith) _
      refine (pr_mono b0 b1 fun x hx => hx.2).trans (survive_fail p0 p1 w0 w1 (by omega)
        (by omega) hG.1 ?_ hG.2 c)
      have := Nat.le_ceil ((T:ℝ)^2/(1-w)^a.1)
      rwa [div_le_iff₀' hb] at this
    · rw [pr_false fun x hx => hG hx.1]; exact Real.exp_nonneg _
  have f4 : pr P E₄ ≤ 2*(1/2:ℝ)^T := by
    by_cases hG : G₄
    · exact (pr_mono b0 b1 fun x hx => hx.2).trans (mono_fail p0 p1 w0 w1 hG.1 hG.2)
    · rw [pr_false fun x hx => hG hx.1]; positivity
  have F2 := pr_exists b0 b1 f2
  have F3 := pr_exists b0 b1 fun c => pr_exists b0 b1 fun a => pr_exists b0 b1 (f3 c a)
  rw [Fintype.card_fin] at F2
  rw [Fintype.card_bool, Fintype.card_fin, Fintype.card_fin] at F3
  push_cast at F2 F3
  obtain ⟨x, hx⟩ := exists_not b0 b1 (E := fun x => ((E₁ x ∨ ∃ a, E₂ a x) ∨
      ∃ c a H, E₃ c a H x) ∨ E₄ x) (by
    refine lt_of_le_of_lt ((pr_or b0 b1 _ _).trans (add_le_add_left ((pr_or b0 b1 _ _).trans
      (add_le_add_left (pr_or b0 b1 _ _) _)) _)) (lt_of_le_of_lt ?_ (small_sum T1))
    exact add_le_add (add_le_add (add_le_add f1 F2) F3) f4)
  simp only [not_or, not_exists] at hx
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hx
  refine ⟨x, not_not.mp h1, fun hw a ha1 ha c j hj => ?_, fun c a ha H hH H0 h => ?_,
    fun h5 h6 => ?_⟩
  · have haT : a ≤ T := by
      have h5 : (a:ℝ) = 2^Real.logb 2 a := (Real.rpow_logb two_pos (by norm_num)
        (by exact_mod_cast ha1)).symm
      have : (a:ℝ) ≤ T := by rw [h5, hT]; exact e_le (ha.trans (by nlinarith))
      exact_mod_cast this
    exact by_contra fun h => h2 ⟨a, by omega⟩ ⟨⟨hw, ha1, ha⟩, fun h' => h (h' c j hj)⟩
  · exact by_contra fun h' => h3 c ⟨a, by omega⟩ ⟨H, by omega⟩ ⟨⟨H0, h⟩, h'⟩
  · exact by_contra fun h => h4 ⟨⟨h5, h6⟩, h⟩

end LocRam
