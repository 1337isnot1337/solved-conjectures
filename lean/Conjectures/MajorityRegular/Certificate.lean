module

public import Conjectures.MajorityRegular.System

/-!
# An exact certificate at outdegree 87

The rows give the number of marks and an upper bound on the pivot
probability in units of 10⁻⁷. Through position 67 a single choice
suffices. All comparisons are checked by kernel evaluation.
-/

@[expose] public section

namespace RegularMajority
open Finset

def seedData : List (ℕ × ℕ) := [
  (36,2), (36,3), (35,4), (35,7), (35,11), (34,17), (34,27), (33,41), (33,62),
  (32,93), (32,136), (31,197), (31,279), (31,392), (30,541), (30,740), (29,997),
  (29,1327), (28,1747)]

def seedRow (m : ℕ) : ℕ × ℕ :=
  if m < 43 then (0,0) else if m < 68 then (43,1) else seedData[m-68]?.getD (0,0)

def marks (m : ℕ) := (seedRow m).1
def units (m : ℕ) := (seedRow m).2

def checkRow (m : ℕ) : Bool :=
  let d := marks m
  let a := 3^d * ways (m-d) (43-d)
  let b := ways m 44
  decide (units m ≤ 1750) &&
    (decide (m < 43) ||
      (decide (d ≤ 43) && decide (b < a) &&
      decide (10^7 * layer m 43 * 1033^(2+d) ≤ 9 * (a-b) * units m * 1000^(2+d))))

def checkRows : ℕ → Bool
  | 0 => true
  | m+1 => checkRows m && checkRow m

def unitSum : ℕ → ℕ
  | 0 => 0
  | m+1 => unitSum m + units m

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem seed_check : checkRows 87 = true ∧ unitSum 87 = 6648 := by decide +kernel

theorem check_at {m n : ℕ} (h : checkRows n = true) (hm : m < n) : checkRow m = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkRows,Bool.and_eq_true] at h
    by_cases e : m = n
    · subst n; exact h.2
    · exact ih h.1 (by omega)

noncomputable section

def L0 : ℝ := 1033 / 1000
def X0 : ℝ := 665 / 10^6
def Y0 (s : ℕ) : ℝ := (77 / 5000) / ((2*s+2 : ℕ) : ℝ)
def seed (m : ℕ) : ℝ := (units m : ℝ) / 10^7

theorem seed_sum (n : ℕ) : ∑ m ∈ range n, seed m = (unitSum n : ℝ) / 10^7 := by
  induction n with
  | zero => simp [unitSum]
  | succ n ih => rw [sum_range_succ,ih,unitSum,Nat.cast_add,add_div,seed]

theorem seed_total : ∑ m ∈ range 87, seed m ≤ X0 := by
  rw [seed_sum,seed_check.2]
  norm_num [X0]

theorem seed_max (m : ℕ) (hm : m ≤ 86) : seed m ≤ Y0 43 := by
  have h := check_at seed_check.1 (show m < 87 by omega)
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at h
  have hu : (units m : ℝ) ≤ 1750 := by exact_mod_cast h.1
  unfold seed Y0
  norm_num
  linarith

structure Certificate (s : ℕ) (w : ℕ → ℝ) : Prop where
  nn : ∀ m, 0 ≤ w m
  total : ∑ m ∈ range (2*s+1), w m ≤ X0
  largest : ∀ m ≤ 2*s, w m ≤ Y0 s
  count : ∀ m, s ≤ m → m ≤ 2*s → ∃ d ≤ s, 0 < crossingCount m s d ∧
    (layer m s : ℝ) * L0^(2+d) ≤ 9 * crossingCount m s d * w m

theorem first_certificate : Certificate 43 seed := by
  refine ⟨by intro m; unfold seed; positivity,seed_total,seed_max,?_⟩
  intro m hm hm'
  have h := check_at seed_check.1 (show m < 87 by omega)
  simp only [checkRow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    not_lt.mpr hm, false_or] at h
  obtain ⟨_,⟨hd,hpos⟩,hval⟩ := h
  refine ⟨marks m,hd,?_,?_⟩
  · refine sub_pos.mpr ?_
    exact_mod_cast hpos
  · let d := marks m
    have step : (10:ℝ)^7 * layer m 43 * 1033^(2+d) ≤
        9 * (3^d * ways (m-d) (43-d) - (ways m 44 : ℝ)) * units m * 1000^(2+d) := by
      have lift := Nat.cast_le (α := ℝ) |>.mpr hval
      simp only [Nat.cast_mul, Nat.cast_sub hpos.le] at lift
      push_cast at lift
      norm_num
      exact lift
    unfold crossingCount L0 seed
    change (layer m 43 : ℝ) * (1033/1000)^(2+d) ≤
      9 * (3^d * ways (m-d) (43-d) - (ways m 44 : ℝ)) * ((units m : ℝ)/10^7)
    rw [div_pow]
    field_simp
    linarith only [step]

end
end RegularMajority

/-!
# Extend a crossing certificate by two degrees

Increase the number of marks by one. All but the final term grow by
at most a factor of two in the exact layer count, against three for
the crossing count. The final term instead uses factors eight and nine.
-/

namespace RegularMajority
noncomputable section
open Finset

theorem layer_up {n s : ℕ} (hn : n ≤ 2*s) :
    layer (n+1) (s+1) ≤ 2 * layer n s := by
  have h : (n+1).choose (s+1) ≤ 2 * n.choose s := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < s+1 by omega)
    rw [← Nat.add_one_mul_choose_eq]
    calc
      _ ≤ (2*(s+1)) * n.choose s := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  unfold layer
  rw [Nat.add_sub_add_right,← mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem layer_last (s : ℕ) :
    layer (2*s+2) (s+1) ≤ 8 * layer (2*s) s := by
  have h : layer (2*s+2) (s+1) = 4 * layer (2*s+1) (s+1) := by
    unfold layer
    rw [show 2*s+2 = 2*s+1+1 by rfl,Nat.choose_succ_succ',Nat.choose_symm_half,
      show 2*s+1+1-(s+1) = 2*s+1-(s+1)+1 by omega,pow_succ]
    ring
  have step := layer_up (s := s) (n := 2*s) le_rfl
  omega

theorem ways_add (n q : ℕ) : 3 * ways n q ≤ ways (n+1) q := by
  cases q with
  | zero => rw [ways_zero,ways_zero,pow_succ,mul_comm]
  | succ q =>
    have h := ways_split n q
    rw [ways]
    omega

theorem ways_raise (n q : ℕ) : ways (n+1) (q+1) ≤ 3 * ways n q := by
  have h := ways_split n q
  rw [ways]
  omega

theorem ways_last {s : ℕ} (hs : 1 ≤ s) :
    ways (2*s+2) (s+2) ≤ 9 * ways (2*s) (s+1) := by
  have h : layer (2*s) s ≤ 4 * layer (2*s) (s+1) := by
    have h' : (2*s).choose s ≤ 2 * (2*s).choose (s+1) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < s+1 by omega)
      rw [mul_assoc,Nat.choose_succ_right_eq,show 2*s-s = s by omega]
      calc
        _ ≤ (2*s).choose s * (2*s) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    unfold layer
    rw [show 2*s-s = 2*s-(s+1)+1 by omega,pow_succ]
    refine (Nat.mul_le_mul_right _ h').trans ?_
    exact le_of_eq (by ring)
  have a := ways_split (2*s) s
  have b := ways_split (2*s) (s+1)
  have step (i j : ℕ) : ways (i+1) (j+1) = ways i j + 2*ways i (j+1) := by rw [ways]
  rw [step (2*s+1) (s+1),step (2*s) s,step (2*s) (s+1)]
  omega

theorem crossing_up (n s d : ℕ) :
    3 * crossingCount n s d ≤ crossingCount (n+1) (s+1) (d+1) := by
  have h : (ways (n+1) (s+1+1) : ℝ) ≤ 3 * ways n (s+1) := by
    exact_mod_cast ways_raise n (s+1)
  unfold crossingCount
  rw [Nat.add_sub_add_right,Nat.add_sub_add_right,pow_succ]
  linarith only [h]

theorem crossing_last {s d : ℕ} (hs : 1 ≤ s) (hd : d ≤ s) :
    9 * crossingCount (2*s) s d ≤ crossingCount (2*s+2) (s+1) (d+1) := by
  have h : (ways (2*s+2) (s+2) : ℝ) ≤ 9 * ways (2*s) (s+1) := by
    exact_mod_cast ways_last hs
  have a : (3:ℝ) * ways (2*s-d) (s-d) ≤ ways (2*s-d+1) (s-d) := by
    exact_mod_cast ways_add (2*s-d) (s-d)
  unfold crossingCount
  rw [show 2*s+2-(d+1) = 2*s-d+1 by omega,Nat.add_sub_add_right,pow_succ]
  linarith only [h,mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ 3^d)]

/-- A common algebraic step for both endpoint recurrences. -/
lemma pivot_step {m m' s d : ℕ} {a b z : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hz : 0 ≤ z)
    (h : (layer m s : ℝ) * L0^(2+d) ≤ 9 * crossingCount m s d * z)
    (h1 : (layer m' (s+1) : ℝ) ≤ a * layer m s)
    (h2 : b * crossingCount m s d ≤ crossingCount m' (s+1) (d+1)) :
    (layer m' (s+1) : ℝ) * L0^(2+(d+1)) ≤
      9 * crossingCount m' (s+1) (d+1) * (a*L0/b*z) := by
  have hL : 0 < L0 := by unfold L0; positivity
  rw [← add_assoc,pow_succ]
  calc
    _ ≤ a * layer m s * (L0^(2+d)*L0) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (layer m s * L0^(2+d)) * (a*L0) := by ring
    _ ≤ (9 * crossingCount m s d * z) * (a*L0) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = 9 * (b * crossingCount m s d) * (a*L0/b*z) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity)

def advance (s : ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 2*s+2 then 8*L0/9*w (2*s) else if m = 0 then 0 else 2*L0/3*w (m-1)

theorem advance_first {s m : ℕ} {w : ℕ → ℝ} (hm : m ≤ 2*s) :
    advance s w (m+1) = 2*L0/3*w m := by
  simp [advance,show m ≠ 2*s+1 by omega]

theorem y_bound {s : ℕ} (hs : 43 ≤ s) : Y0 s ≤ 175/10^6 := by
  have h : (43:ℝ) ≤ s := by exact_mod_cast hs
  unfold Y0
  push_cast
  field_simp
  linarith

theorem y_step {s : ℕ} (hs : 43 ≤ s) : 8*L0/9*Y0 s ≤ Y0 (s+1) := by
  have h : (43:ℝ) ≤ s := by exact_mod_cast hs
  unfold Y0 L0
  push_cast
  field_simp
  linarith

theorem next_certificate {s : ℕ} {w : ℕ → ℝ} (hs : 43 ≤ s) (c : Certificate s w) :
    Certificate (s+1) (advance s w) := by
  have hl : 0 < L0 := by unfold L0; positivity
  have last : advance s w (2*s+2) = 8*L0/9*w (2*s) := by simp [advance]
  refine ⟨?_,?_,?_,?_⟩
  · intro m
    have h1 := c.nn (2*s)
    have h2 := c.nn (m-1)
    unfold advance
    split_ifs <;> positivity
  · rw [show 2*(s+1)+1 = 2*s+2+1 by omega,sum_range_succ,last,sum_range_succ']
    have none : advance s w 0 = 0 := by simp [advance]
    have total : ∑ m ∈ range (2*s+1), advance s w (m+1) =
        2*L0/3 * ∑ m ∈ range (2*s+1), w m := by
      rw [mul_sum]
      exact sum_congr rfl fun m hm => advance_first (Nat.le_of_lt_succ (mem_range.mp hm))
    rw [total,none,add_zero]
    refine (add_le_add (mul_le_mul_of_nonneg_left c.total (by positivity))
      (mul_le_mul_of_nonneg_left ((c.largest (2*s) le_rfl).trans (y_bound hs))
        (by positivity))).trans ?_
    norm_num [L0,X0]
  · intro m hm
    refine le_trans ?_ (y_step hs)
    by_cases he : m = 2*s+2
    · rw [he,last]
      exact mul_le_mul_of_nonneg_left (c.largest _ le_rfl) (by positivity)
    unfold advance
    rw [ite_eq_right he]
    split
    · unfold Y0; positivity
    · exact mul_le_mul (by norm_num [L0]) (c.largest _ (by omega)) (c.nn _) (by positivity)
  · intro m hm hm'
    by_cases he : m = 2*s+2
    · obtain ⟨d,hd,hpos,hc⟩ := c.count (2*s) (by omega) le_rfl
      rw [he,last]
      have hr := crossing_last (show 1 ≤ s by omega) hd
      refine ⟨d+1,by omega,lt_of_lt_of_le (by positivity) hr,?_⟩
      exact pivot_step (by norm_num) (by norm_num) (c.nn _) hc
        (by exact_mod_cast layer_last s) hr
    cases m with
    | zero => omega
    | succ m =>
      have hx : m ≤ 2*s := by omega
      obtain ⟨d,hd,hpos,hc⟩ := c.count m (by omega) hx
      have hr := crossing_up m s d
      refine ⟨d+1,by omega,lt_of_lt_of_le (by positivity) hr,?_⟩
      rw [advance_first hx]
      exact pivot_step (by norm_num) (by norm_num) (c.nn _) hc
        (by exact_mod_cast layer_up hx) hr

lemma cost_power (a y : ℝ) (ha : 0 < a) (hy : 0 ≤ y) (n : ℕ) :
    (a - n*y) * (1+y/a)^n ≤ a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) ih
    rw [Nat.cast_succ]
    field_simp
    nlinarith [show 0 ≤ (n:ℝ)*y^2 by positivity]

lemma cost_bound (s : ℕ) :
    (1/(1-X0))^2 * (1+Y0 s/(1-X0))^(2*(2*s+2)) ≤ L0 := by
  have hx : 0 < 1-X0 := by norm_num [X0]
  have hy : 0 ≤ Y0 s := by unfold Y0; positivity
  have h := cost_power _ _ hx hy (2*s+2)
  have hc : ((2*s+2 : ℕ) : ℝ)*Y0 s = 77/5000 := by
    unfold Y0
    field_simp
  rw [hc] at h
  rw [mul_comm 2 (2*s+2), pow_mul, ← mul_pow]
  have he : 1/(1-X0)*(1+Y0 s/(1-X0))^(2*s+2) ≤ 1/(1-X0-77/5000) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ hx (by norm_num [X0]),one_mul,mul_comm]
    exact h
  refine le_trans (pow_le_pow_left₀ (by positivity) he 2) ?_
  norm_num [X0,L0]

theorem has_budget {s : ℕ} (hs : 43 ≤ s) :
    ∃ w, Budget s (2*s+2) w X0 (Y0 s) L0 := by
  have cert : ∃ w, Certificate s w := by
    induction s, hs using Nat.le_induction with
    | base => exact ⟨_,first_certificate⟩
    | succ s hs ih =>
      obtain ⟨w,c⟩ := ih
      exact ⟨_,next_certificate hs c⟩
  obtain ⟨w,c⟩ := cert
  refine ⟨w,by norm_num [X0],by unfold Y0; positivity,by norm_num [X0],
    by norm_num [L0],cost_bound _,c.nn,c.total,c.largest,?_⟩
  intro m h₁ h₂
  obtain ⟨d,hd,h⟩ := c.count m h₁ h₂
  exact ⟨d,hd.trans h₁,h⟩

end
end RegularMajority
