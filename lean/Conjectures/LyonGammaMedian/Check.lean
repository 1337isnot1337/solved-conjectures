import Conjectures.LyonGammaMedian.Interval

/-!
# The certificate checker and its soundness

An entry `(N, L, U)` stands for the node `a = N/10⁶` with median bracket `(L/10¹², U/10¹²)`.
-/

namespace LyonGammaMedian

open Real

abbrev Entry := ℕ × ℕ × ℕ

/-- Checks `L < U ≤ L + 4` and `P(a, L/10¹²) < 1/2 < P(a, U/10¹²)`. -/
def nodeCheck (e : Entry) : Bool :=
  let N := e.1
  let L := e.2.1
  let U := e.2.2
  let lg := lgPair N
  decide (0 < N) && decide (0 < L) && decide (L < U) && decide (U ≤ L + 4) &&
  decide (2 * U ≤ 1000000 * (N + 42 * 1000000)) &&
  decide (0 < sLo N L) && decide (0 < sLo N U) &&
  decide (cdfHi N L lg.1 < 0) && decide (0 < cdfLo N U lg.2)

/-- `exp` upper bound by 22 Taylor terms. -/
def expSum (t : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, p, _ => (0, p)
  | n + 1, p, j =>
    let r := expSum t n (cdiv (p * t) (Sc * j)) (j + 1)
    (p + r.1, r.2)

def expHi (t : ℕ) : ℕ :=
  let r := expSum t 22 Sc 1
  r.1 + cdiv (r.2 * 23) 22

/-- Lower bound for `2^{-10⁶/A}`. -/
def twoPowLo (A : ℕ) : ℕ :=
  let t := cdiv ((1000000 % A) * LN2hi.toNat) A
  Sc * Sc / (2 ^ (1000000 / A) * expHi t)

/-- Lower bound for `e^{-log 2 / a} + log 2 · L / a²`. -/
def rhsLo (A L B : ℕ) : ℕ := twoPowLo A + LN2lo.toNat * L / (B * B)

/-- The secant criterion on the cell `[a,b]`, with margin more than `1125·10⁻⁷`. -/
def tripleCheck (e f g : Entry) : Bool :=
  decide (100000 ≤ e.1) && decide (e.1 ≤ f.1) && decide (f.1 < g.1) && decide (f.2.1 ≤ g.2.2) &&
  decide ((g.2.2 - f.2.1) * Sc * 10 ^ 7 + 1125 * (10 ^ 6 * (g.1 - f.1)) * Sc
    < rhsLo e.1 e.2.1 f.1 * (10 ^ 6 * (g.1 - f.1)) * 10 ^ 7)

def checkTriples : List Entry → Bool
  | e :: f :: g :: l => tripleCheck e f g && checkTriples (f :: g :: l)
  | _ => true

def checkChunk (l : List Entry) : Bool := l.all nodeCheck && checkTriples l

lemma nodeCheck_sound {N L U : ℕ} (h : nodeCheck (N, L, U) = true) :
    0 < L ∧ L < U ∧ U ≤ L + 4 ∧
    P ((N:ℝ) / 1000000) ((L:ℝ) / 1000000000000) < 1 / 2 ∧
    1 / 2 < P ((N:ℝ) / 1000000) ((U:ℝ) / 1000000000000) := by
  unfold nodeCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hN, hL⟩, hLU⟩, hw⟩, hr⟩, s1⟩, s2⟩, c1⟩, c2⟩ := h
  have U0 : 0 < U := hL.trans hLU
  have a0 : (0:ℝ) < (N:ℝ) / 1000000 := by
    have : (0:ℝ) < N := by exact_mod_cast hN
    positivity
  have pos : ∀ X : ℕ, 0 < X → 0 < 2 * P ((N:ℝ) / 1000000) ((X:ℝ) / 1000000000000) := by
    intro X hX
    have x0 : (0:ℝ) < (X:ℝ) / 1000000000000 := by
      have : (0:ℝ) < X := by exact_mod_cast hX
      positivity
    have : P ((N:ℝ) / 1000000) 0 = 0 := by
      unfold P; rw [intervalIntegral.integral_same, zero_div]
    have := P_strictMono a0 le_rfl x0
    linarith
  have sc : (0:ℝ) < Sc * 1000000000000 := mul_pos ScR_pos (by norm_num)
  refine ⟨hL, hLU, hw, ?_, ?_⟩
  · have spec := (cdf_spec hN hL (by omega) s1).2
    have c : (cdfHi N L (lgPair N).1 : ℝ) < 0 := by exact_mod_cast c1
    have lt : log (2 * P ((N:ℝ) / 1000000) ((L:ℝ) / 1000000000000)) < 0 := by
      by_contra hc
      exact absurd (lt_of_le_of_lt spec c) (not_lt.2 (mul_nonneg (not_lt.1 hc) sc.le))
    have := (log_neg_iff (pos L hL)).1 lt
    linarith
  · have spec := (cdf_spec hN U0 hr s2).1
    have c : (0:ℝ) < cdfLo N U (lgPair N).2 := by exact_mod_cast c2
    have gt : 0 < log (2 * P ((N:ℝ) / 1000000) ((U:ℝ) / 1000000000000)) :=
      (pos_iff_pos_of_mul_pos (c.trans_le spec)).2 sc
    have := (log_pos_iff (pos U U0).le).1 gt
    linarith

lemma expSum_spec (t : ℕ) (u : ℝ) (hu : 0 ≤ u) (ht : u * Sc ≤ (t:ℝ)) :
    ∀ (n p j : ℕ), u ^ j / j.factorial * Sc ≤ (p:ℝ) →
      (∑ i ∈ Finset.range n, u ^ (j + i) / (j + i).factorial) * Sc
        ≤ ((expSum t n p (j + 1)).1 : ℝ) ∧
      u ^ (j + n) / (j + n).factorial * Sc ≤ ((expSum t n p (j + 1)).2 : ℝ)
  | 0, _, _, h => by simp [expSum, h]
  | n + 1, p, j, h => by
    have nxt : u ^ (j + 1) / (j + 1).factorial * Sc ≤ (cdiv (p * t) (Sc * (j + 1)) : ℝ) := by
      refine le_trans ?_ (le_cast_cdiv _ (Nat.mul_pos Sc_pos (Nat.succ_pos j)))
      rw [le_div_iff₀ (by exact_mod_cast Nat.mul_pos Sc_pos (Nat.succ_pos j)),
        Nat.cast_mul p, Nat.cast_mul Sc]
      have e : u ^ (j + 1) / (j + 1).factorial * Sc * ((Sc:ℝ) * ((j + 1 : ℕ) : ℝ))
          = (u ^ j / j.factorial * Sc) * (u * Sc) := by
        rw [Nat.factorial_succ, pow_succ, Nat.cast_mul]
        have : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have : (j.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      rw [e]
      exact mul_le_mul h ht (mul_nonneg hu ScR_pos.le) (Nat.cast_nonneg _)
    have ih := expSum_spec t u hu ht n _ (j + 1) nxt
    have shift : ∑ i ∈ Finset.range (n + 1), u ^ (j + i) / (j + i).factorial
        = u ^ j / j.factorial
          + ∑ i ∈ Finset.range n, u ^ (j + 1 + i) / (j + 1 + i).factorial := by
      rw [Finset.sum_range_succ', add_comm, add_zero]
      refine congrArg _ (Finset.sum_congr rfl (fun i _ => ?_))
      rw [show j + (i + 1) = j + 1 + i by omega]
    rw [shift, add_mul]
    simp only [expSum, Nat.cast_add]
    refine ⟨add_le_add h ih.1, ?_⟩
    rw [show j + (n + 1) = j + 1 + n by omega]; exact ih.2

lemma expHi_spec {t : ℕ} {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : u * Sc ≤ (t:ℝ)) :
    exp u * Sc ≤ (expHi t : ℝ) := by
  have h := expSum_spec t u hu ht 22 Sc 0 (by simp)
  simp only [zero_add] at h
  have b := exp_bound' hu hu1 (n := 22) (by norm_num)
  have tail : u ^ 22 * ((22:ℕ) + 1) / ((Nat.factorial 22 : ℝ) * (22:ℕ)) * Sc
      ≤ (cdiv ((expSum t 22 Sc 1).2 * 23) 22 : ℝ) := by
    refine le_trans ?_ (le_cast_cdiv _ (by norm_num))
    have e : u ^ 22 * ((22:ℕ) + 1) / ((Nat.factorial 22 : ℝ) * (22:ℕ)) * Sc
        = (u ^ 22 / (Nat.factorial 22 : ℝ) * Sc) * 23 / 22 := by
      have : (Nat.factorial 22 : ℝ) ≠ 0 := by positivity
      push_cast; field_simp; ring
    rw [e, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    gcongr
    exact h.2
  have := mul_le_mul_of_nonneg_right b ScR_pos.le
  rw [add_mul] at this
  unfold expHi
  dsimp only
  rw [Nat.cast_add]
  exact this.trans (add_le_add h.1 tail)

lemma twoPowLo_spec {A : ℕ} (hA : 100000 ≤ A) :
    (twoPowLo A : ℝ) ≤ exp (-(log 2) / ((A:ℝ) / 1000000)) * Sc := by
  have A0 : 0 < A := by omega
  have AR : (0:ℝ) < A := by exact_mod_cast A0
  set k := 1000000 / A with hk
  set r := 1000000 % A with hr
  set u : ℝ := (r:ℝ) * log 2 / A with hu
  have l2 := log_pos (one_lt_two (α := ℝ))
  have u0 : 0 ≤ u := div_nonneg (mul_nonneg (Nat.cast_nonneg _) l2.le) AR.le
  have rA : (r:ℝ) ≤ A := by exact_mod_cast (Nat.mod_lt _ A0).le
  have u1 : u ≤ 1 := by
    rw [hu, div_le_one AR]
    have := log_two_lt_d9
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have L := LN2_enc.2
  have nn : (0:ℤ) ≤ LN2hi := by decide
  have Ln : ((LN2hi.toNat : ℕ) : ℝ) = (LN2hi:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg nn
  have tb : u * Sc ≤ (cdiv (r * LN2hi.toNat) A : ℝ) := by
    refine le_trans ?_ (le_cast_cdiv _ A0)
    rw [Nat.cast_mul, Ln, hu, div_mul_eq_mul_div, mul_assoc]
    gcongr
  have eh := expHi_spec u0 u1 tb
  have split : log 2 / ((A:ℝ) / 1000000) = k * log 2 + u := by
    have h := Nat.div_add_mod 1000000 A
    rw [← hk, ← hr] at h
    have hR : (A:ℝ) * k + r = 1000000 := by exact_mod_cast h
    rw [hu, ← hR]; have := AR.ne'; field_simp
  have val : exp (-(log 2) / ((A:ℝ) / 1000000)) = (2 ^ k * exp u)⁻¹ := by
    rw [neg_div, split, exp_neg, exp_add, exp_nat_mul, exp_log two_pos]
  have den : (0:ℝ) < 2 ^ k * exp u * Sc := mul_pos (mul_pos (by positivity) (exp_pos _)) ScR_pos
  unfold twoPowLo
  rw [← hk, ← hr]
  dsimp only
  refine (cast_floor_le _ _).trans ?_
  have le : (2:ℝ) ^ k * exp u * Sc
      ≤ ((2 ^ k * expHi (cdiv (r * LN2hi.toNat) A) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    exact mul_le_mul_of_nonneg_left eh (by positivity)
  refine (div_le_div_of_nonneg_left (Nat.cast_nonneg _) den le).trans (le_of_eq ?_)
  rw [val, Nat.cast_mul]
  have := (exp_pos u).ne'
  have := ScR_pos.ne'
  field_simp

lemma rhsLo_spec {A L B : ℕ} (hA : 100000 ≤ A) (hB : 0 < B) :
    (rhsLo A L B : ℝ) ≤ (exp (-(log 2) / ((A:ℝ) / 1000000))
      + log 2 * ((L:ℝ) / 1000000000000) / ((B:ℝ) / 1000000) ^ 2) * Sc := by
  have AR : (0:ℝ) < B := by exact_mod_cast hB
  have l := LN2_enc.1
  have nn : (0:ℤ) ≤ LN2lo := by decide
  have Ln : ((LN2lo.toNat : ℕ) : ℝ) = (LN2lo:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg nn
  have b : ((LN2lo.toNat * L / (B * B) : ℕ) : ℝ)
      ≤ log 2 * ((L:ℝ) / 1000000000000) / ((B:ℝ) / 1000000) ^ 2 * Sc := by
    refine (cast_floor_le _ _).trans ?_
    have e : log 2 * ((L:ℝ) / 1000000000000) / ((B:ℝ) / 1000000) ^ 2 * Sc
        = (log 2 * Sc) * L / ((B:ℝ) * B) := by
      have := AR.ne'; field_simp; ring
    rw [e, Nat.cast_mul, Ln, Nat.cast_mul B]
    gcongr
  unfold rhsLo
  rw [Nat.cast_add, add_mul]
  exact add_le_add (twoPowLo_spec hA) b

lemma tripleCheck_sound {e f g : Entry} (h : tripleCheck e f g = true) :
    100000 ≤ e.1 ∧ e.1 ≤ f.1 ∧ f.1 < g.1 ∧
    ((g.2.2:ℝ) / 1000000000000 - (f.2.1:ℝ) / 1000000000000)
        / ((g.1:ℝ) / 1000000 - (f.1:ℝ) / 1000000) + 1125 / 10 ^ 7
      < exp (-(log 2) / ((e.1:ℝ) / 1000000))
        + log 2 * ((e.2.1:ℝ) / 1000000000000) / ((f.1:ℝ) / 1000000) ^ 2 := by
  unfold tripleCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hA, hAB⟩, hBC⟩, hLU⟩, hc⟩ := h
  refine ⟨hA, hAB, hBC, ?_⟩
  have hr := rhsLo_spec (L := e.2.1) (B := f.1) hA (by omega)
  set R := rhsLo e.1 e.2.1 f.1
  have d0 : (0:ℝ) < (g.1:ℝ) - f.1 := sub_pos.2 (by exact_mod_cast hBC)
  have cR : ((g.2.2:ℝ) - f.2.1) * Sc * 10 ^ 7 + 1125 * (10 ^ 6 * ((g.1:ℝ) - f.1)) * Sc
      < R * (10 ^ 6 * ((g.1:ℝ) - f.1)) * 10 ^ 7 := by
    have := (Nat.cast_lt (α := ℝ)).2 hc
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hLU,
      Nat.cast_sub hBC.le] at this
    exact this
  refine lt_of_lt_of_le (b := (R:ℝ) / Sc) ?_ ((div_le_iff₀ ScR_pos).2 hr)
  set d := (g.1:ℝ) - f.1 with hd
  have e1 : ((g.2.2:ℝ) / 1000000000000 - (f.2.1:ℝ) / 1000000000000)
      / ((g.1:ℝ) / 1000000 - (f.1:ℝ) / 1000000) = ((g.2.2:ℝ) - f.2.1) / (10 ^ 6 * d) := by
    have : (g.1:ℝ) / 1000000 - (f.1:ℝ) / 1000000 = d / 1000000 := by rw [hd]; ring
    rw [this]; have := d0.ne'; field_simp; ring
  have : 0 < (Sc:ℝ) := ScR_pos
  rw [e1, div_add_div _ _ (by positivity) (by positivity),
    div_lt_div_iff₀ (by positivity) this]
  nlinarith only [cR]

end LyonGammaMedian
