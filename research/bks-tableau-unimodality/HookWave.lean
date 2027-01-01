import HookCubic

/-!
# Recurrence certificates for six reciprocal hooks

In addition to a quintic there is a sum of periodic quadratic corrections.
Check each summand with its own period. This avoids differencing a quintic
at step 420. Only the first H.sum coefficients need the combined formula.
-/

namespace HookAudit.Seven

abbrev Row := ℤ × ℤ × ℤ
abbrev Wave := List Row

structure Curve where
  H : List ℕ
  scale : ℤ
  A : ℤ
  B : ℤ
  E : ℤ
  period : ℕ
  waves : List Wave

def Curve.s (c : Curve) : ℤ := c.H.sum

def atWave (w : Wave) (n : ℕ) : Row := w[n % w.length]?.getD (0,0,0)

def coeff : List Wave → ℕ → Row
  | [], _ => (0,0,0)
  | w :: ws, n =>
    let a := atWave w n
    let b := coeff ws n
    (a.1+b.1, a.2.1+b.2.1, a.2.2+b.2.2)

def quad (v : Row) (x : ℤ) : ℤ := v.1*x^2 + v.2.1*x + v.2.2

def Curve.main (c : Curve) (x : ℤ) : ℤ := 3*x^5 - c.A*x^3

def Curve.top (c : Curve) (n : ℕ) : ℤ := c.main (2 * (n : ℤ) + c.s)

def Curve.wave (c : Curve) (w : Wave) (n : ℕ) : ℤ :=
  quad (atWave w n) (2 * (n : ℤ) + c.s)

def Curve.correction (c : Curve) (ws : List Wave) (n : ℕ) : ℤ :=
  quad (coeff ws n) (2 * (n : ℤ) + c.s)

def Curve.value (c : Curve) (n : ℕ) : ℤ :=
  c.top n + c.correction c.waves n

def law (p i : ℕ) (f : Seq) : Prop :=
  f (i+p+p+p+p+p+p) - 6*f (i+p+p+p+p+p) + 15*f (i+p+p+p+p) -
    20*f (i+p+p+p) + 15*f (i+p+p) - 6*f (i+p) + f i = 0

set_option maxHeartbeats 1000000 in
private theorem quintic (c : Curve) (i : ℕ) : law 1 i c.top := by
  simp only [law,Curve.top,Curve.main,Nat.cast_add,Nat.cast_one]
  ring

private theorem quadratic (c : Curve) (w : Wave) (i : ℕ) : law w.length i (c.wave w) := by
  simp only [law,Curve.wave,quad,atWave,Nat.add_mod_right,Nat.cast_add]
  ring

private theorem apply_law {p : ℕ} {f : Seq} (h : ∀ i, law p i f)
    (A : List ℕ) (i : ℕ) (lo : A.sum ≤ i) : law p i (factors A f) := by
  induction A generalizing i with
  | nil => exact h i
  | cons a A ih =>
    rw [List.sum_cons] at lo
    have row := ih i (by omega)
    have col := ih (i-a) (by omega)
    have flip (j : ℕ) (le : a ≤ j) : j+p-a = j-a+p := by omega
    rw [factors,← factors_comm]
    simp only [law,diff,ite_eq_left (show a ≤ i by omega),
      ite_eq_left (show a ≤ i+p by omega),ite_eq_left (show a ≤ i+p+p by omega),
      ite_eq_left (show a ≤ i+p+p+p by omega),ite_eq_left (show a ≤ i+p+p+p+p by omega),
      ite_eq_left (show a ≤ i+p+p+p+p+p by omega),ite_eq_left (show a ≤ i+p+p+p+p+p+p by omega),
      flip _ (show a ≤ i+p+p+p+p+p by omega),flip _ (show a ≤ i+p+p+p+p by omega),
      flip _ (show a ≤ i+p+p+p by omega),flip _ (show a ≤ i+p+p by omega),
      flip _ (show a ≤ i+p by omega),flip _ (show a ≤ i by omega)] at row col ⊢
    omega

def vanish (H : List ℕ) (p : ℕ) (f : Seq) : Prop :=
  0 < p ∧ ∀ j : Fin (6*p), factors H f (H.sum+j.val) = 0

instance (H : List ℕ) (p : ℕ) (f : Seq) : Decidable (vanish H p f) := by
  unfold vanish
  infer_instance

private theorem propagate {H : List ℕ} {p : ℕ} {f : Seq}
    (h : ∀ i, law p i f) (base : vanish H p f) (i : ℕ) (lo : H.sum ≤ i) :
    factors H f i = 0 := by
  obtain ⟨pos,base⟩ := base
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases near : i < H.sum+6*p
    · have e := base ⟨i-H.sum,by omega⟩
      rw [show H.sum+(⟨i-H.sum,by omega⟩ : Fin (6*p)).val = i from Nat.add_sub_of_le lo] at e
      exact e
    let j := i-6*p
    have e := apply_law h H j (by omega)
    rw [law,show j+p+p+p+p+p+p = i by omega,
      ih (j+p+p+p+p+p) (by omega) (by omega),ih (j+p+p+p+p) (by omega) (by omega),
      ih (j+p+p+p) (by omega) (by omega),ih (j+p+p) (by omega) (by omega),
      ih (j+p) (by omega) (by omega),ih j (by omega) (by omega)] at e
    omega

private theorem add (H : List ℕ) (f g : Seq) (n : ℕ) :
    factors H (fun i => f i + g i) n = factors H f n + factors H g n := by
  induction H generalizing n with
  | nil => rfl
  | cons a H ih =>
    simp only [factors,← factors_comm,diff,ih]
    split <;> omega

private theorem drift (c : Curve) (ws : List Wave)
    (check : ∀ w ∈ ws, vanish c.H w.length (c.wave w)) (i : ℕ) (lo : c.H.sum ≤ i) :
    factors c.H (c.correction ws) i = 0 := by
  induction ws with
  | nil =>
    have e : c.correction [] = fun _ => 0 := by funext n; simp [Curve.correction,coeff,quad]
    rw [e]
    suffices ∀ H : List ℕ, factors H (fun _ => 0) = fun _ => 0 by rw [this c.H]
    intro H
    induction H with
    | nil => rfl
    | cons a H ih => rw [factors,← factors_comm,ih]; funext k; simp [diff]
  | cons w ws ih =>
    have e : c.correction (w :: ws) = fun n => c.wave w n + c.correction ws n := by
      funext n
      simp only [Curve.correction,Curve.wave,quad,coeff]
      ring
    rw [e,add,propagate (quadratic c w) (check w List.mem_cons_self) i lo,
      ih (fun v hv => check v (List.mem_cons_of_mem w hv)),zero_add]

def Curve.check (c : Curve) : Prop :=
  0 < c.H.sum ∧
  (∀ n : Fin c.H.sum, factors c.H c.value n.val = c.scale * start n.val) ∧
  vanish c.H 1 c.top ∧ ∀ w ∈ c.waves, vanish c.H w.length (c.wave w)

instance (c : Curve) : Decidable c.check := by unfold Curve.check; infer_instance

theorem reciprocal {c : Curve} (h : c.check) :
    factors c.H c.value = fun i => c.scale * start i := by
  obtain ⟨pos,first,top,waves⟩ := h
  funext i
  by_cases near : i < c.H.sum
  · exact first ⟨i,near⟩
  change factors c.H (fun n => c.top n + c.correction c.waves n) i = _
  rw [add,propagate (quintic c) top i (by omega),drift c _ waves i (by omega),
    start,ite_eq_right (by omega),mul_zero,zero_add]

end HookAudit.Seven
