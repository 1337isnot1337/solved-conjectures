import Conjectures.DeepIntersectingShadows.Star
import Mathlib.Data.Nat.Choose.Central

/-!
# Quantitative binomial estimates

Bounds with explicit constants for binomial coefficients near the middle of a long row.
-/

open Finset

namespace DeepIntersectingShadows

lemma ch_mono {N : ℕ} {i j : ℤ} (hij : i ≤ j) (h : i + j ≤ N) : ch N i ≤ ch N j := by
  rw [← ch_symm N i, ← ch_symm N j]
  exact ch_anti (by omega) (by omega)

/-- Nearby binomial coefficients in the middle part of a row are comparable. -/
lemma ch_near {N : ℕ} {x : ℤ} (d : ℕ) (h1 : (N : ℤ) ≤ 5 * x + 4) (h2 : 5 * (x + d) ≤ 4 * N + 4) :
    ch N x ≤ 4 ^ d * ch N (x + d) ∧ ch N (x + d) ≤ 4 ^ d * ch N x := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨i1, i2⟩ := ih (by push_cast at h2; omega)
    have h3 := ch_mul N (x + d + 1)
    rw [show x + d + 1 - 1 = x + (d : ℤ) by ring] at h3
    have e : x + ((d + 1 : ℕ) : ℤ) = x + d + 1 := by push_cast; ring
    rw [e]
    push_cast at h2
    have hp : 0 < x + d + 1 := by omega
    have n1 := ch_nonneg N (x + d)
    have n2 := ch_nonneg N (x + d + 1)
    have a1 : ch N (x + d) ≤ 4 * ch N (x + d + 1) := by
      refine le_of_mul_le_mul_left ?_ hp
      nlinarith
    have a2 : ch N (x + d + 1) ≤ 4 * ch N (x + d) := by
      refine le_of_mul_le_mul_left ?_ hp
      nlinarith
    have hq : (0 : ℤ) < 4 ^ d := by positivity
    constructor
    · calc _ ≤ _ := i1
        _ ≤ 4 ^ d * (4 * ch N (x + d + 1)) := mul_le_mul_of_nonneg_left a1 hq.le
        _ = _ := by ring
    · calc _ ≤ _ := a2
        _ ≤ 4 * (4 ^ d * ch N x) := by linarith
        _ = _ := by ring

/-- The gain per change for two classes of noncentral pivotal traces. -/
lemma pair_gain_pen {N k : ℕ} {i j : ℤ} (hk : 1 ≤ k) (hN : 10 * k + 10 ≤ N) (hij : i < j)
    (h : i + j = N + 1) {η : ℝ} (h0 : 0 ≤ η) (h1 : η * (2 * 4 ^ k * N) ≤ 1) {d d' : ℝ}
    (hd : 0 ≤ d) (hd' : 0 ≤ d') :
    0 ≤ d * ((ch N j - ch N (j + k) : ℤ) - η * ch N j) +
        d' * ((-(ch N (i - 1) - ch N (i - 1 + k)) : ℤ) - η * ch N (i - 1)) ∨
    0 ≤ d * ((-(ch N (j - 1) - ch N (j - 1 + k)) : ℤ) - η * ch N (j - 1)) +
        d' * ((ch N i - ch N (i + k) : ℤ) - η * ch N i) := by
  have e1 : ch N j = ch N (i - 1) := ch_symm' (by omega)
  have e2 : ch N (j + k) = ch N (i - 1 - k) := ch_symm' (by omega)
  have e3 : ch N (j - 1) = ch N i := ch_symm' (by omega)
  have e4 : ch N (j - 1 + k) = ch N (i - k) := ch_symm' (by omega)
  rw [e1, e2, e3, e4]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h4 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have hη : η ≤ 1 / 2 := by
    have : 2 * η ≤ η * (2 * 4 ^ k * N) := by nlinarith [mul_le_mul h4 hN1 zero_le_one (by positivity)]
    linarith
  rcases lt_or_ge i 1 with hi | hi
  · left
    rw [ch_of_neg _ (by omega : i - 1 < 0), ch_of_neg _ (by omega : i - 1 - (k : ℤ) < 0)]
    have h5 : (0 : ℝ) ≤ ch N (i - 1 + k) := by exact_mod_cast ch_nonneg _ _
    have := mul_nonneg hd' h5
    push_cast; linarith
  rcases le_or_gt (3 * i) N with hi3 | hi3
  · left
    have x0 := ch_nonneg N (i - 1)
    have b1 : 2 * ch N (i - 1) ≤ ch N (i - 1 + k) := by
      refine le_trans ?_ (ch_mono (i := i) (by omega) (by omega))
      have := ch_mul N i
      refine le_of_mul_le_mul_left ?_ (by omega : 0 < i)
      nlinarith
    have b2 : 2 * ch N (i - 1 - k) ≤ ch N (i - 1) := by
      have h5 : ch N (i - 1 - k) ≤ ch N (i - 2) := ch_mono (by omega) (by omega)
      rcases eq_or_lt_of_le hi with rfl | hi'
      · rw [ch_of_neg _ (by omega : (1 : ℤ) - 1 - (k : ℤ) < 0)]; simpa using x0
      have := ch_mul N (i - 1)
      rw [show i - 1 - 1 = i - 2 by ring] at this
      have x1 := ch_nonneg N (i - 2)
      refine le_trans (by linarith : _ ≤ 2 * ch N (i - 2)) ?_
      refine le_of_mul_le_mul_left ?_ (by omega : 0 < i - 1)
      nlinarith
    have b1' : 2 * (ch N (i - 1) : ℝ) ≤ ch N (i - 1 + k) := by exact_mod_cast b1
    have b2' : 2 * (ch N (i - 1 - k) : ℝ) ≤ ch N (i - 1) := by exact_mod_cast b2
    have x0' : (0 : ℝ) ≤ ch N (i - 1) := by exact_mod_cast x0
    have h5 := mul_le_mul_of_nonneg_right hη x0'
    push_cast
    apply add_nonneg
    · exact mul_nonneg hd (by linarith)
    · exact mul_nonneg hd' (by linarith)
  · by_contra hcon
    push Not at hcon
    obtain ⟨g1, g2⟩ := hcon
    set x := ch N (i - 1) with hx
    set y := ch N i with hy
    set P := ch N (i - k) with hP
    set Q := ch N (i - 1 + k) with hQ
    set P' := ch N (i - 1 - k) with hP'
    set Q' := ch N (i + k) with hQ'
    have px : 0 < x := ch_pos (by omega) (by omega)
    have py : 0 < y := ch_pos (by omega) (by omega)
    have pP : 0 ≤ P := ch_nonneg _ _
    have pQ : 0 ≤ Q := ch_nonneg _ _
    have r1 : i * y = (N - i + 1) * x := ch_mul N i
    have r2 : (i - k) * P = (N - (i - k) + 1) * P' := by
      have := ch_mul N (i - k)
      rwa [show i - k - 1 = i - 1 - (k : ℤ) by ring] at this
    have r3 : (i + k) * Q' = (N - (i + k) + 1) * Q := by
      have := ch_mul N (i + k)
      rwa [show i + k - 1 = i - 1 + (k : ℤ) by ring] at this
    have n1 : x ≤ 4 ^ k * P := by
      have := (ch_near (N := N) (x := i - k) (k - 1) (by omega) (by omega)).2
      rw [show i - k + ((k - 1 : ℕ) : ℤ) = i - 1 by omega] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ pP)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have n2 : x ≤ 4 ^ k * Q := (ch_near (N := N) (x := i - 1) k (by omega) (by omega)).1
    have hNz : (0 : ℤ) < N := by omega
    -- the two brackets
    have c1 : y * P ≤ N * (x * P - y * P') := by
      have hA : 0 < ((N : ℤ) - i + 1) * (N - i + 1 + k) := mul_pos (by omega) (by omega)
      have e : ((N : ℤ) - i + 1) * (N - i + 1 + k) * (x * P - y * P') = y * P * (k * (N + 1)) := by
        linear_combination (-(N - i + 1 + k) * P) * r1 + (N - i + 1) * y * r2
      refine le_of_mul_le_mul_left ?_ hA
      have h5 : ((N : ℤ) - i + 1) * (N - i + 1 + k) ≤ N * (k * (N + 1)) := by
        have : ((N : ℤ) - i + 1) * (N - i + 1 + k) ≤ N * (N + 1) :=
          mul_le_mul (by omega) (by omega) (by omega) (by omega)
        refine this.trans (mul_le_mul_of_nonneg_left ?_ hNz.le)
        exact le_mul_of_one_le_left (by omega) (by exact_mod_cast hk)
      have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg py.le pP)
      linear_combination h6 - N * e
    have c2 : y * Q ≤ N * (y * Q - x * Q') := by
      have hA : 0 < (i + k) * ((N : ℤ) - i + 1) := mul_pos (by omega) (by omega)
      have e : (i + k) * ((N : ℤ) - i + 1) * (y * Q - x * Q') = y * Q * (k * (N + 1)) := by
        linear_combination (-(N - i + 1) * x) * r3 + (N - i - k + 1) * Q * r1
      refine le_of_mul_le_mul_left ?_ hA
      have h5 : (i + k) * ((N : ℤ) - i + 1) ≤ N * (k * (N + 1)) := by
        have : (i + k) * ((N : ℤ) - i + 1) ≤ N * (N + 1) :=
          mul_le_mul (by omega) (by omega) (by omega) (by omega)
        refine this.trans (mul_le_mul_of_nonneg_left ?_ hNz.le)
        exact le_mul_of_one_le_left (by omega) (by exact_mod_cast hk)
      have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg py.le pQ)
      linear_combination h6 - N * e
    have px' : (0 : ℝ) < x := by exact_mod_cast px
    have py' : (0 : ℝ) < y := by exact_mod_cast py
    have key : ∀ {R S : ℤ}, x ≤ 4 ^ k * R → y * R ≤ N * S → 2 * η * (x * y) ≤ (S : ℝ) := by
      intro R S h5 h6
      have h7 : x * y ≤ 4 ^ k * N * S := by
        have := mul_le_mul_of_nonneg_left h5 py.le
        have h8 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℤ) ≤ 4 ^ k)
        linarith
      have h7' : (x : ℝ) * y ≤ 4 ^ k * N * S := by exact_mod_cast h7
      have hS : (0 : ℝ) ≤ S := by
        have h9 : (0 : ℝ) < 4 ^ k * N := by positivity
        exact nonneg_of_mul_nonneg_right ((mul_pos px' py').le.trans h7') h9
      calc 2 * η * (x * y) ≤ 2 * η * (4 ^ k * N * S) := mul_le_mul_of_nonneg_left h7' (by positivity)
        _ = η * (2 * 4 ^ k * N) * S := by ring
        _ ≤ 1 * S := mul_le_mul_of_nonneg_right h1 hS
        _ = S := one_mul _
    have k1 := mul_le_mul_of_nonneg_left (key n1 c1) hd
    have k2 := mul_le_mul_of_nonneg_left (key n2 c2) hd'
    have f1 := mul_neg_of_pos_of_neg py' g1
    have f2 := mul_neg_of_pos_of_neg px' g2
    push_cast at k1 k2 f1 f2
    nlinarith

/-- The gain on the central layer, once the index exceeds half of `(t - 1) (k - 1)`. -/
lemma central_gain {h k t i : ℕ} (hk : 1 ≤ k) (hi : (t - 1) * (k - 1) + 1 ≤ 2 * i)
    (hh : 2 * k ^ 2 * ((t - 1) * (k - 1) + 1) ≤ h + 1) :
    (i : ℤ) * k * ch (2 * h + 1) (h + 1) ≤
      (((t - 1) * (k - 1) + 1 : ℕ) : ℤ) * (h + 1) * (i * df h k - (t - 1 : ℕ) * cu h k) := by
  set β := ch (2 * h + 1) (h + 1) with hβ
  have pβ : 0 ≤ β := ch_nonneg _ _
  have mono : ∀ l : ℕ, 1 ≤ l → ch (2 * h + 1) (h + l) ≤ β := fun l hl =>
    ch_anti (by omega) (by push_cast; omega)
  have a0 : ∀ l : ℕ, 1 ≤ l → ((h : ℤ) + 1) * df h l ≤ 2 * l * β := fun l hl => by
    have h1 := df_mul h l
    have h2 := mul_le_mul_of_nonneg_left (mono l hl) (by positivity : (0 : ℤ) ≤ 2 * l)
    have h3 := mul_nonneg (by positivity : (0 : ℤ) ≤ l) (df_nonneg h l)
    push_cast at h1
    linarith
  have a1 : ((h : ℤ) + 1) * cu h k ≤ k * (k - 1) * β := by
    clear hi hh
    induction k, hk using Nat.le_induction with
    | base => rw [cu_one]; simp
    | succ l hl ih =>
      rw [cu_succ]
      have := a0 l hl
      push_cast
      linarith
  have e1 : ch (2 * h + 1) (h + k) = β - cu h k := by rw [cu]; ring
  have a2 : 2 * (k : ℤ) * β * (h + 1 - k ^ 2) ≤ ((h : ℤ) + 1) ^ 2 * df h k := by
    have h1 := df_mul h k
    rw [e1] at h1
    have h2 := mul_le_mul_of_nonneg_left (a0 k hk) (by positivity : (0 : ℤ) ≤ k)
    have h3 := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℤ) ≤ 2 * k)
    push_cast at h1
    have h4 : ((h : ℤ) + 1) ^ 2 * df h k = (h + 1) * (2 * k * (β - cu h k)) -
        k * ((h + 1) * df h k) := by linear_combination (h + 1 : ℤ) * h1
    rw [h4]
    linarith
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (t - 1) * (k - 1) := ⟨_, rfl⟩
  rw [← hT] at hi hh ⊢
  have hT' : (T : ℤ) = (t - 1 : ℕ) * (k - 1) := by
    rw [hT]; push_cast [Nat.cast_sub hk]; ring
  have a3 : ((h : ℤ) + 1) * ((t - 1 : ℕ) * cu h k) ≤ k * T * β := by
    have := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℤ) ≤ (t - 1 : ℕ))
    rw [hT']; linarith
  have hH : (0 : ℤ) < h + 1 := by positivity
  refine le_of_mul_le_mul_left ?_ hH
  have hi' : (T : ℤ) + 1 ≤ 2 * i := by exact_mod_cast hi
  have hh' : 2 * (k : ℤ) ^ 2 * (T + 1) ≤ h + 1 := by exact_mod_cast hh
  have b1 := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℤ) ≤ (T + 1) * i)
  have b2 := mul_le_mul_of_nonneg_left a3 (by positivity : (0 : ℤ) ≤ (T + 1) * (h + 1))
  have b3 : (i : ℤ) * (h + 1) ≤ (T + 1) * (2 * i * (h + 1 - k ^ 2) - T * (h + 1)) := by
    have c1 := mul_le_mul_of_nonneg_right hi' (by positivity : (0 : ℤ) ≤ T * (h + 1))
    have c2 := mul_le_mul_of_nonneg_left hh' (by positivity : (0 : ℤ) ≤ i)
    linarith
  have b4 := mul_le_mul_of_nonneg_left b3 (mul_nonneg (by positivity) pβ : (0 : ℤ) ≤ k * β)
  push_cast
  linarith

/-- The two levels have nearly equal size. -/
lemma levels_close {r t k : ℕ} (hr : 2 * k * (t + 2 * k) ≤ r + 1) (hkr : k ≤ r) :
    ((r : ℤ) + 1) * ((2 * r + t + 1).choose (r + t) - (2 * r + t + 1).choose (r + t + k)) ≤
      2 * k * (t + 2 * k) * (2 * r + t + 1).choose (r + t + k) := by
  set n := 2 * r + t + 1 with hn
  set M : ℤ := (n.choose (r + t) : ℤ) with hM
  have h1 : ∀ l ≤ k, ((r : ℤ) + 1) * (M - n.choose (r + t + l)) ≤ l * (t + 2 * k) * M ∧
      (n.choose (r + t + l) : ℤ) ≤ M := by
    intro l
    induction l with
    | zero => intro _; simp [hM]
    | succ l ih =>
      intro hl
      obtain ⟨i1, i2⟩ := ih (by omega)
      have h2 := Nat.choose_succ_right_eq n (r + t + l)
      have h3 : (n.choose (r + t + (l + 1)) : ℤ) * (r + t + l + 1) =
          n.choose (r + t + l) * (r + 1 - l) := by
        have : ((n.choose (r + t + l + 1) * (r + t + l + 1) : ℕ) : ℤ) =
          (n.choose (r + t + l) * (n - (r + t + l)) : ℕ) := by rw [h2]
        rw [show n - (r + t + l) = r + 1 - l by omega] at this
        push_cast [Nat.cast_sub (by omega : l ≤ r + 1)] at this
        exact this
      have h5 : (0 : ℤ) ≤ n.choose (r + t + (l + 1)) := by positivity
      have h6 : (0 : ℤ) ≤ n.choose (r + t + l) := by positivity
      have hl' : (l : ℤ) + 1 ≤ k := by exact_mod_cast hl
      have h7 : ((r : ℤ) + t + l + 1) * (n.choose (r + t + l) - n.choose (r + t + (l + 1))) =
          (t + 2 * l) * n.choose (r + t + l) := by linear_combination -h3
      have h8 : (0 : ℤ) ≤ n.choose (r + t + l) - n.choose (r + t + (l + 1)) := by
        refine nonneg_of_mul_nonneg_right (a := (r : ℤ) + t + l + 1) ?_ (by positivity)
        rw [h7]; positivity
      refine ⟨?_, by linarith⟩
      have h9 : ((r : ℤ) + 1) * (n.choose (r + t + l) - n.choose (r + t + (l + 1))) ≤
          (t + 2 * k) * M := by
        calc _ ≤ ((r : ℤ) + t + l + 1) * (n.choose (r + t + l) - n.choose (r + t + (l + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith [(by positivity : (0:ℤ) ≤ t),
                (by positivity : (0:ℤ) ≤ l)]) h8
          _ = _ := h7
          _ ≤ (t + 2 * k) * M := mul_le_mul (by linarith) i2 h6 (by positivity)
      push_cast
      linarith
  obtain ⟨h2, h3⟩ := h1 k le_rfl
  have hr' : 2 * (k : ℤ) * (t + 2 * k) ≤ r + 1 := by exact_mod_cast hr
  have hM0 : 0 ≤ M := by positivity
  have h4 : M ≤ 2 * n.choose (r + t + k) := by
    have h5 := mul_le_mul_of_nonneg_right hr' hM0
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℤ) < r + 1)
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℤ) ≤ k * (t + 2 * k))
  linarith

lemma choose_le_pow_mul (x : ℕ) : ∀ d j, (x + d).choose j ≤ 2 ^ d * x.choose (x / 2) := by
  intro d
  induction d with
  | zero => intro j; simpa using Nat.choose_le_middle j x
  | succ d ih =>
    intro j
    rcases j with _ | j
    · have := ih 0
      rw [Nat.choose_zero_right] at this ⊢
      rw [pow_succ, mul_right_comm]; omega
    · rw [← add_assoc, Nat.choose_succ_succ, pow_succ, mul_right_comm, Nat.succ_eq_add_one]
      have := ih j
      have := ih (j + 1)
      omega

/-- Coefficients near the middle of a slightly shorter row have the order of the largest one. -/
lemma choose_le_const {x e E : ℕ} (hx : 10 * E + 10 ≤ x) (h1 : x ≤ 2 * e + E) (h2 : 2 * e ≤ x + E)
    (d j : ℕ) : (x + d).choose j ≤ 2 ^ d * 4 ^ E * x.choose e := by
  refine (choose_le_pow_mul x d j).trans ?_
  rw [mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  have hx2 := Nat.div_add_mod x 2
  have hx3 := Nat.mod_lt x two_pos
  have key : ∀ d ≤ E, x.choose (x / 2) ≤ 4 ^ d * x.choose e →
      x.choose (x / 2) ≤ 4 ^ E * x.choose e := fun d hd h => h.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hd))
  rcases le_total (x / 2) e with h | h
  · refine key (e - x / 2) (by omega) ?_
    have := (ch_near (N := x) (x := (x / 2 : ℕ)) (e - x / 2) (by omega) (by omega)).1
    rw [show ((x / 2 : ℕ) : ℤ) + (e - x / 2 : ℕ) = (e : ℕ) by omega, ch_natCast, ch_natCast] at this
    exact_mod_cast this
  · by_cases h' : x / 2 = e
    · rw [h']; exact Nat.le_mul_of_pos_left _ (by positivity)
    refine key (x / 2 - e) (by omega) ?_
    have := (ch_near (N := x) (x := (e : ℕ)) (x / 2 - e) (by omega) (by omega)).2
    rw [show ((e : ℕ) : ℤ) + (x / 2 - e : ℕ) = (x / 2 : ℕ) by omega, ch_natCast, ch_natCast] at this
    exact_mod_cast this

/-- The first candidate score is not too small. -/
lemma c_zero_lower {t r k : ℕ} (hk : 2 ≤ k) (hr : 20 ≤ r) :
    2 * ((2 * r + t + 1).choose (r + t) : ℤ) ≤ 2 ^ t * 4 * ((r + 2) * c t r k 0) := by
  have h1 := choose_le_const (x := 2 * r + 1) (e := r + 1) (E := 1) (by omega) (by omega)
    (by omega) t (r + t)
  rw [show 2 * r + 1 + t = 2 * r + t + 1 by ring, pow_one] at h1
  have h2 : df r 1 ≤ cu r k := by
    clear h1
    induction k, hk using Nat.le_induction with
    | base => rw [cu_succ, cu_one, zero_add]
    | succ l _ ih => rw [cu_succ]; have := df_nonneg r l; omega
  have h3 := df_mul r 1
  have h4 : c t r k 0 = cu r k := by
    rw [c_zero, cu, ch_symm' (by push_cast; ring : (r : ℤ) + (r + 1) = (2 * r + 1 : ℕ))]
  have h5 : ch (2 * r + 1) (r + (1 : ℕ)) = (2 * r + 1).choose (r + 1) := by
    rw [← ch_natCast]; push_cast; rfl
  rw [h5] at h3
  push_cast at h3
  rw [h4]
  have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℤ) ≤ r + 2)
  have h7 : ((2 * r + t + 1).choose (r + t) : ℤ) ≤ 2 ^ t * 4 * (2 * r + 1).choose (r + 1) := by
    exact_mod_cast h1
  have h8 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℤ) ≤ 2 ^ t * 4)
  have h9 := congrArg (fun z : ℤ => 2 ^ t * 4 * z) h3
  linarith

end DeepIntersectingShadows
