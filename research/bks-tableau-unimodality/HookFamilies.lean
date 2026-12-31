import HookAudit
import Mathlib.Tactic.Ring

/-!
# The infinite exceptions of BKS 8.1, from the hook identities

The inputs are the product formulas for the normalized polynomial.
Symmetry is a consequence of the identities and finite support.
See THIN.md for the earlier finite-difference argument.
Here we need only a single descent per shape. The coefficients of the
reciprocal of three factors have zero third difference along each
progression whose step is divisible by all three degrees.
-/

namespace HookAudit.Families

private theorem descent {D i : ℕ} {f : Seq} (sym : ∀ k ≤ D, f k = f (D-k))
    (hi : 1 ≤ i) (half : i ≤ D / 2) (h : diff 1 f i < 0) : ¬ Unimodal D f := by
  intro hu
  have inc := (symmetric_test sym).mp hu i hi half
  rw [diff, ite_eq_left hi] at h
  omega

private theorem first (l : List ℕ) (pos : ∀ i ∈ l, 0 < i) (f : Seq) :
    factors l f 0 = f 0 ∧ factors l f 1 = f 1 - l.count 1 * f 0 := by
  induction l generalizing f with
  | nil => simp [factors]
  | cons a l ih =>
    have ha := pos a List.mem_cons_self
    obtain ⟨h0,h1⟩ := ih (fun i hi => pos i (List.mem_cons_of_mem a hi)) (diff a f)
    rw [factors, h0, h1, diff, diff, ite_eq_right (by omega : ¬a ≤ 0), sub_zero]
    by_cases e : a = 1
    · subst a
      simp only [le_refl, ite_true, Nat.sub_self, List.count_cons_self,
        Int.natCast_add, Int.natCast_one, true_and]
      ring
    · simp [show ¬a ≤ 1 by omega, e]

private theorem unique {l : List ℕ} {x y : Seq} (pos : ∀ i ∈ l, 0 < i)
    (e : factors l x = factors l y) : x = y := by
  funext k
  apply Int.modEq_zero_iff.mp
  exact cancel_all (m := 0) (K := k) pos (by rw [e]; exact fun _ _ => Int.ModEq.rfl) k le_rfl

def Polynomial (f : Seq) := ∃ n, ∀ i > n, f i = 0

private def Deg (n : ℕ) (f : Seq) := ∀ i > n, f i = 0

private theorem next_deg {n : ℕ} {f : Seq} (u : Deg n f) (a : ℕ) : Deg (n+a) (diff a f) := by
  intro i hi
  rw [diff, u i (by omega), ite_eq_left (by omega), u _ (by omega), sub_zero]

private theorem past (l : List ℕ) {n : ℕ} {f : Seq} (u : Deg n f) :
    Deg (n+l.sum) (factors l f) := by
  induction l generalizing n f with
  | nil => simpa [factors]
  | cons a l ih =>
    rw [List.sum_cons, ← Nat.add_assoc, factors]
    exact ih (next_deg u a)

private theorem back (l : List ℕ) {n : ℕ} {f : Seq} (pos : ∀ i ∈ l, 0 < i)
    (fin : Polynomial f) (u : Deg (n+l.sum) (factors l f)) : Deg n f := by
  induction l generalizing n f with
  | nil => simpa [factors] using u
  | cons a l ih =>
    obtain ⟨b,hb⟩ := fin
    have ha := pos a List.mem_cons_self
    rw [List.sum_cons, ← Nat.add_assoc, factors] at u
    have hd := ih (fun i hi => pos i (List.mem_cons_of_mem _ hi))
      ⟨b+a, next_deg hb a⟩ u
    intro i hi
    have same (r : ℕ) : f (i+r*a) = f i := by
      induction r with
      | zero => simp
      | succ r hr =>
        rw [Nat.succ_mul, ← Nat.add_assoc]
        have e := hd (i+r*a+a) (by omega)
        rw [diff, ite_eq_left (by omega), Nat.add_sub_cancel, hr] at e
        omega
    have hmul : b ≤ b*a := Nat.le_mul_of_pos_right _ ha
    rw [← same b, hb _ (by omega)]

private def mirror (D : ℕ) (f : Seq) : Seq := fun i => if i ≤ D then f (D-i) else 0

private theorem negate (l : List ℕ) (f : Seq) :
    factors l (fun i => -f i) = fun i => -factors l f i := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    have e : diff a (fun i => -f i) = fun i => -diff a f i := by
      funext i
      simp only [diff]
      split <;> omega
    rw [factors, e, ih, factors]

private theorem reversal (l : List ℕ) {D : ℕ} {f : Seq} (u : Deg D f) (i : ℕ) :
    factors l (mirror D f) i =
      (-1 : ℤ)^l.length * mirror (D+l.sum) (factors l f) i := by
  induction l generalizing D f with
  | nil => simp [factors]
  | cons a l ih =>
    have e : diff a (mirror D f) = fun j => -mirror (D+a) (diff a f) j := by
      funext j
      simp only [diff, mirror, show D+a-j-a=D-j by omega]
      by_cases hj : a ≤ j
      · rw [ite_eq_left hj, show D-(j-a)=D+a-j by omega]
        split_ifs <;> omega
      · rw [ite_eq_right hj, u (D+a-j) (by omega)]
        split_ifs <;> omega
    rw [factors, e, negate]
    change -(factors l (mirror (D+a) (diff a f)) i) = _
    rw [ih (next_deg u a), List.length_cons, List.sum_cons,
      ← Nat.add_assoc, factors, pow_succ]
    ring

/-- A finite polynomial satisfying the hook identity has the stated
degree bound and is symmetric. The two lists have the same length. -/
theorem symmetric {N H : List ℕ} {D : ℕ} {f : Seq}
    (formula : factors H f = factors N start) (pos : ∀ i ∈ H, 0 < i)
    (len : H.length = N.length) (deg : N.sum = D+H.sum) (fin : Polynomial f) :
    ∀ k ≤ D, f k = f (D-k) := by
  have z : Deg 0 start := fun i hi => ite_eq_right (by omega)
  have b : Deg D f := back H pos fin (by rw [formula, ← deg, ← Nat.zero_add N.sum]; exact past N z)
  have flip : mirror 0 start = start := by
    funext i
    cases i <;> simp [mirror, start]
  have e : mirror D f = f := by
    apply unique pos
    funext i
    have h := reversal N z i
    rw [flip, Nat.zero_add, deg] at h
    rw [reversal H b, formula, len, h.symm]
  intro k hk
  simpa only [mirror, ite_eq_left hk] using (congrFun e k).symm

/-- A nontrivial rectangle has degree at least two, and only the
southeast cell has hook length one. -/
theorem rectangle {N H : List ℕ} {D : ℕ} {f : Seq}
    (formula : factors H f = factors N start)
    (hn : ∀ i ∈ N, 0 < i) (hh : ∀ i ∈ H, 0 < i)
    (cn : N.count 1 = 1) (ch : H.count 1 = 1)
    (len : H.length = N.length) (deg : N.sum = D + H.sum) (hd : 2 ≤ D)
    (fin : Polynomial f) : ¬ Unimodal D f := by
  have sym := symmetric formula hh len deg fin
  have h0 := congrFun formula 0
  have h1 := congrFun formula 1
  rw [(first H hh f).1, (first N hn start).1] at h0
  rw [(first H hh f).2, (first N hn start).2, cn, ch, h0] at h1
  apply descent (i := 1) sym (by decide) (by omega)
  simp [start, diff] at h0 h1 ⊢
  omega

private theorem comm (l r : List ℕ) (x : Seq) :
    factors l (factors r x) = factors r (factors l x) := by
  rw [← factors_append, ← factors_append]
  exact factors_perm List.perm_append_comm x

private def even (k : ℕ) : ℤ := if k % 2 = 0 then 1 else 0

private theorem even_ok : diff 2 even = start := by
  funext k
  unfold diff even start
  split_ifs <;> omega

/-- First row 2t+4 and tail (2). -/
theorem two (t : ℕ) (f : Seq)
    (formula : factors [1,2] f = factors [2*t+3,2*t+6] start)
    (fin : Polynomial f) :
    diff 1 f (2*t+3) = -1 ∧
      ¬ Unimodal (4*t+6) f := by
  have sym := symmetric (D := 4*t+6) formula (by simp) rfl
    (by simp only [List.sum_cons, List.sum_nil]; omega) fin
  have e : diff 1 f = factors [2*t+3,2*t+6] even := by
    apply unique (l := [2]) (by simp)
    rw [comm]
    change factors [1,2] f = factors _ (diff 2 even)
    rw [even_ok, formula]
  suffices value : diff 1 f (2*t+3) = -1 from
    ⟨value, descent (i := 2*t+3) sym (by omega) (by omega) (by rw [value]; decide)⟩
  rw [e]
  simp only [factors, diff, even]
  split_ifs <;> omega

private def delta (p : ℕ) (x : Seq) : Seq := fun k => x (k+p) - x k

private theorem swap (a b : ℕ) (x : Seq) :
    delta a (delta b x) = delta b (delta a x) := by
  funext k
  simp only [delta, show k+a+b=k+b+a by omega]
  omega

private theorem scale {a p : ℕ} {x : Seq} (h : delta a x = 0) (dv : a ∣ p) :
    delta p x = 0 := by
  obtain ⟨r, rfl⟩ := dv
  funext k
  change x (k+a*r) - x k = 0
  induction r with
  | zero => simp
  | succ r ih =>
    have e : x (k+a*r+a) - x (k+a*r) = 0 := congrFun h (k+a*r)
    rw [Nat.mul_succ, ← Nat.add_assoc]
    omega

-- Pad with three initial zeros. The smallest argument used in the
-- numerator expansion is -3, and the sum of the three degrees exceeds 3.
private def pad (x : Seq) : Seq := fun k => if 3 ≤ k then x (k-3) else 0

private theorem padded (a : ℕ) (x : Seq) : delta a (pad x) = fun i => pad (diff a x) (i+a) := by
  funext k
  simp only [delta, pad, diff, show k+a-3-a = k-3 by omega]
  split_ifs <;> omega

private def Quad (x : Seq) := delta 6 (delta 6 (delta 6 x)) = 0

private theorem stretch {a b c : ℕ} {x : Seq} (h : factors [a,b,c] x = start)
    (size : 3 < a+b+c) {p : ℕ} (da : a ∣ p) (db : b ∣ p) (dc : c ∣ p) :
    delta p (delta p (delta p (pad x))) = 0 := by
  have z : delta c (delta b (delta a (pad x))) = 0 := by
    funext k
    rw [padded]
    have sh (u v : ℕ) (y : Seq) : delta u (fun i => y (i+v)) =
        fun i => delta u y (i+v) := by
      funext i
      simp only [delta, show i+u+v=i+v+u by omega]
    rw [sh, padded]
    change pad (diff b (diff a x)) (k+c+a+b) -
      pad (diff b (diff a x)) (k+a+b) = 0
    rw [show k+c+a+b = k+a+b+c by omega]
    change delta c (pad (diff b (diff a x))) (k+a+b) = 0
    rw [padded]
    change pad (factors [a,b,c] x) (k+a+b+c) = 0
    rw [h, pad, start, ite_eq_left (by omega), ite_eq_right (by omega)]
  have z1 := scale z dc
  rw [swap p b] at z1
  have z2 := scale z1 db
  rw [swap p a, swap p a] at z2
  exact scale z2 da

private theorem ray {a b c : ℕ} {x : Seq} (h : factors [a,b,c] x = start)
    (size : 3 < a+b+c) (r d : ℕ) (da : a ∣ d*6) (db : b ∣ d*6) (dc : c ∣ d*6) :
    Quad (fun i => pad x (d*i+r)) := by
  funext i
  have e := congrFun (stretch h size da db dc) (d*i+r)
  simp only [delta, Nat.mul_add, Pi.zero_apply] at e ⊢
  rw [show d*i+d*6+r=d*i+r+d*6 by omega,
    show d*i+d*6+d*6+r=d*i+r+d*6+d*6 by omega,
    show d*i+d*6+d*6+d*6+r=d*i+r+d*6+d*6+d*6 by omega]
  exact e

private theorem Quad.sub {x y : Seq} (a : Quad x) (b : Quad y) :
    Quad (fun i => x i - y i) := by
  funext k
  have e := congrFun a k
  have g := congrFun b k
  simp only [delta, Pi.zero_apply] at e g ⊢
  omega

private theorem Quad.addConst {x : Seq} (a : Quad x) (c : ℤ) :
    Quad (fun i => x i + c) := by
  funext k
  have e := congrFun a k
  simp only [delta, Pi.zero_apply] at e ⊢
  omega

private def depth (grow : Bool) (t : ℕ) : ℤ :=
  if grow then (((t+6)/6 : ℕ) : ℤ) + if (t+6)%6 = 4 then 1 else 0 else 1

private def Check (grow : Bool) (x : Seq) := ∀ r : Fin 6,
    x r.val = -depth grow r.val ∧ delta 6 x r.val = (if grow then -1 else 0) ∧
      delta 6 (delta 6 x) r.val = 0

private theorem propagate (x : Seq) (a : Quad x) {grow : Bool}
    (h : Check grow x) (k : ℕ) : x k = -depth grow k := by
  suffices ∀ i, x i = -depth grow i ∧ delta 6 x i = (if grow then -1 else 0) ∧
      delta 6 (delta 6 x) i = 0 from (this k).1
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases sm : i < 6
    · exact h ⟨i,sm⟩
    have pre := ih (i-6) (by omega)
    have rec3 := congrFun a (i-6)
    have step : depth grow i = depth grow (i-6) - (if grow then -1 else 0) := by
      unfold depth
      split_ifs <;> omega
    rw [step]
    simp only [delta, Pi.zero_apply, Nat.sub_add_cancel (show 6 ≤ i by omega)] at pre rec3 ⊢
    omega

private def reciprocal (a b c : ℕ) :=
  quotient 0 a (quotient 0 b (quotient 0 c start))

private theorem reciprocal_ok (a b c : ℕ) :
    factors [a+1,b+1,c+1] (reciprocal a b c) = start := by
  have undo (i : ℕ) (x : Seq) : diff (i+1) (quotient 0 i x) = x := by
    funext k
    exact (Int.modEq_zero_iff.mp (quotient_step (m := 0) (K := k) (a := x) i k le_rfl)).symm
  simp only [reciprocal, factors, undo]

private theorem use_formula (a b c : ℕ) {f : Seq} {l : List ℕ}
    (formula : factors [1,a+1,b+1,c+1] f = factors l start) :
    diff 1 f = factors l (reciprocal a b c) := by
  apply unique (l := [a+1,b+1,c+1]) (by simp)
  rw [comm, reciprocal_ok]
  exact formula

private theorem expansion (x : Seq) (a b c d k : ℕ)
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (ac : k < a+c) (upper : d ≤ k+3) :
    factors [a,b,c,d] x k = pad x (k+3) - pad x (k+3-a) -
      pad x (k+3-b) - pad x (k+3-c) - pad x (k+3-d) +
      (if a+b ≤ k then x (k-a-b) else 0) := by
  have tiny (i : ℕ) (h : i < a) :
      diff b (diff a x) i = x i ∧ diff c (diff b (diff a x)) i = x i := by
    simp [diff, show ¬ a ≤ i by omega, show ¬b ≤ i by omega, show ¬c ≤ i by omega]
  have takeC : (if c ≤ k then diff b (diff a x) (k-c) else 0) = pad x (k+3-c) := by
    by_cases h : c ≤ k
    · rw [ite_eq_left h, (tiny _ (by omega)).1, pad, ite_eq_left (by omega),
        show k+3-c-3=k-c by omega]
    · rw [ite_eq_right h, pad, ite_eq_right (by omega)]
  have takeD : (if d ≤ k then diff c (diff b (diff a x)) (k-d) else 0) = pad x (k+3-d) := by
    by_cases h : d ≤ k
    · rw [ite_eq_left h, (tiny _ (by omega)).2, pad, ite_eq_left (by omega),
        show k+3-d-3=k-d by omega]
    · rw [ite_eq_right h, pad, ite_eq_right (by omega)]
  simp only [factors]
  rw [diff, takeD, diff, takeC]
  simp only [diff, pad, show k-b-a=k-a-b by omega, show k+3-a-3=k-a by omega,
    show k+3-b-3=k-b by omega, show k+3-3=k by omega]
  split_ifs <;> omega

private def fourSeq (y : Seq) : Seq := fun t =>
  y (4*t+12) - y (2*t+9) - y (2*t+4) - y (2*t+3) - y (2*t+2)
private def hookSeq (y : Seq) : Seq := fun t =>
  y (4*t+6) - y (2*t+5) - y (2*t+3) - y (2*t+2) - y (2*t+0)
private def squareSeq (y : Seq) : Seq := fun t =>
  y (2*t+14) - y (1*t+9) - y (1*t+8) - y (1*t+5) - y (1*t+4) + y 3

set_option maxHeartbeats 2000000 in
private theorem fourCheck : Check false (fourSeq (pad (reciprocal 3 2 1))) := by
  unfold Check
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem hookCheck : Check false (hookSeq (pad (reciprocal 3 1 0))) := by
  unfold Check
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem squareCheck : Check true (squareSeq (pad (reciprocal 2 1 1))) := by
  unfold Check
  decide +kernel

/-- First row 2t+6 and tail (4). Test one place before the midpoint. -/
theorem four (t : ℕ) (f : Seq)
    (formula : factors [1,4,3,2] f = factors [2*t+3,2*t+8,2*t+9,2*t+10] start)
    (fin : Polynomial f) :
    diff 1 f (4*t+9) = -1 ∧
      ¬ Unimodal (8*t+20) f := by
  have sym := symmetric (D := 8*t+20) formula (by simp) rfl
    (by simp only [List.sum_cons, List.sum_nil]; omega) fin
  have h : Quad (fourSeq (pad (reciprocal 3 2 1))) := by
    unfold fourSeq
    repeat' apply Quad.sub
    all_goals apply ray (reciprocal_ok 3 2 1) <;> decide
  have neg := propagate _ h fourCheck t
  suffices value : diff 1 f (4*t+9) = -1 from
    ⟨value, descent (i := 4*t+9) sym (by omega) (by omega) (by rw [value]; decide)⟩
  rw [use_formula 3 2 1 formula, expansion _ _ _ _ _ _ (by omega) (by omega) (by omega)
    (by omega) (by omega), ite_eq_right (by omega)]
  simp only [fourSeq] at neg
  rw [show 4*t+9+3=4*t+12 by omega, show 4*t+12-(2*t+3)=2*t+9 by omega,
    show 4*t+12-(2*t+8)=2*t+4 by omega, show 4*t+12-(2*t+9)=2*t+3 by omega,
    show 4*t+12-(2*t+10)=2*t+2 by omega, add_zero]
  exact neg

/-- First row 2t+2 and tail (2,1,1). -/
theorem hook (t : ℕ) (f : Seq)
    (formula : factors [1,4,2,1] f = factors [2*t+1,2*t+3,2*t+4,2*t+6] start)
    (fin : Polynomial f) :
    diff 1 f (4*t+3) = -1 ∧
      ¬ Unimodal (8*t+6) f := by
  have sym := symmetric (D := 8*t+6) formula (by simp) rfl
    (by simp only [List.sum_cons, List.sum_nil]; omega) fin
  have h : Quad (hookSeq (pad (reciprocal 3 1 0))) := by
    unfold hookSeq
    repeat' apply Quad.sub
    all_goals apply ray (reciprocal_ok 3 1 0) <;> decide
  have neg := propagate _ h hookCheck t
  suffices value : diff 1 f (4*t+3) = -1 from
    ⟨value, descent (i := 4*t+3) sym (by omega) (by omega) (by rw [value]; decide)⟩
  rw [use_formula 3 1 0 formula, expansion _ _ _ _ _ _ (by omega) (by omega) (by omega)
    (by omega) (by omega), ite_eq_right (by omega)]
  simp only [hookSeq] at neg
  rw [show 4*t+3+3=4*t+6 by omega, show 4*t+6-(2*t+1)=2*t+5 by omega,
    show 4*t+6-(2*t+3)=2*t+3 by omega, show 4*t+6-(2*t+4)=2*t+2 by omega,
    show 4*t+6-(2*t+6)=2*t+0 by omega, add_zero]
  exact neg

/-- First row t+6 and tail (2,2). Here a pair of numerator exponents
sums to the midpoint, contributing one additional term. -/
theorem square (t : ℕ) (f : Seq)
    (formula : factors [1,3,2,2] f = factors [t+5,t+6,t+9,t+10] start)
    (fin : Polynomial f) :
    diff 1 f (2*t+11) = -((((t+6)/6 : ℕ) : ℤ) + if (t+6)%6 = 4 then 1 else 0) ∧
      ¬ Unimodal (4*t+22) f := by
  have sym := symmetric (D := 4*t+22) formula (by simp) rfl
    (by simp only [List.sum_cons, List.sum_nil]; omega) fin
  have h : Quad (squareSeq (pad (reciprocal 2 1 1))) := by
    unfold squareSeq
    apply Quad.addConst
    repeat' apply Quad.sub
    all_goals apply ray (reciprocal_ok 2 1 1) <;> decide
  have neg := propagate _ h squareCheck t
  suffices value : diff 1 f (2*t+11) = -((((t+6)/6 : ℕ) : ℤ) + if (t+6)%6 = 4 then 1 else 0) from
    ⟨value, descent (i := 2*t+11) sym (by omega) (by omega) (by rw [value]; split <;> omega)⟩
  rw [use_formula 2 1 1 formula, expansion _ _ _ _ _ _ (by omega) (by omega) (by omega)
    (by omega) (by omega), ite_eq_left (by omega)]
  simp only [squareSeq] at neg
  rw [show 2*t+11+3=2*t+14 by omega, show 2*t+14-(t+5)=1*t+9 by omega,
    show 2*t+14-(t+6)=1*t+8 by omega, show 2*t+14-(t+9)=1*t+5 by omega,
    show 2*t+14-(t+10)=1*t+4 by omega, show 2*t+11-(t+5)-(t+6)=0 by omega]
  exact neg

end HookAudit.Families
