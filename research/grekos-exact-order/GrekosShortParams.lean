import GrekosShortDefs

/-!
# Integer bounds for short representations

The first t steps use a coefficient depending on b = 2^t. A restart
replaces these steps by b simultaneous insertions. In either case we
bound the scaled cost at the transition to ordinary steps. Each ordinary
step squares that scaled cost.
-/

namespace GrekosScalar

def prefixCost (b : ℕ) : ℕ → ℕ
  | 0 => 4
  | j+1 => 16*b^2*(prefixCost b j)^2

def finalCost (m K : ℕ) : ℕ → ℕ
  | 0 => K
  | j+1 => 4*m^2*(finalCost m K j)^2

variable {m b j K t : ℕ}

private theorem prefix_formula (b j : ℕ) :
    16*b^2*prefixCost b j = (64*b^2)^(2^j) := by
  induction j with
  | zero => simp [prefixCost]; ring
  | succ j ih =>
    rw [pow_succ (2 : ℕ) j, Nat.pow_mul, ← ih, prefixCost]
    ring

private theorem final_formula (m K j : ℕ) :
    4*m^2*finalCost m K j = (4*m^2*K)^(2^j) := by
  induction j with
  | zero => simp [finalCost]
  | succ j ih =>
    rw [pow_succ (2 : ℕ) j, Nat.pow_mul, ← ih, finalCost]
    ring

private theorem prefix_bound (hb : 16 ≤ b) (j : ℕ) :
    prefixCost b j ≤ (64*b^2)^(2^j) := by
  have : 0 < b := by omega
  rw [← prefix_formula]
  exact Nat.le_mul_of_pos_left _ (by positivity)

private theorem base_bound (hb : 16 ≤ b) : 64*b^2 ≤ 2^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2 : ℕ) n]
    nlinarith [Nat.mul_le_mul_right n hn]

private theorem finish {x : ℕ} (hm : 0 < m) (hx : x ≤ m+1)
    (scale : 4*m^2*K ≤ (256*b^2)^(2^x)) :
    finalCost m K (m+1-x) ≤ batchN m b := by
  calc
    _ ≤ 4*m^2*finalCost m K (m+1-x) := Nat.le_mul_of_pos_left _ (by positivity)
    _ = (4*m^2*K)^(2^(m+1-x)) := final_formula _ _ _
    _ ≤ ((256*b^2)^(2^x))^(2^(m+1-x)) := Nat.pow_le_pow_left scale _
    _ = batchN m b := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_sub_of_le hx, batchN]

/-- With no restart, the switch to ordinary steps costs at most a factor
4^b on top of the prefix bound (64 b²)^b. -/
theorem prefix_end (hb : 16 ≤ b) (hm : b^2 ≤ m) (ht : b = 2^t) (hn : m^2 ≤ 2^b) :
    finalCost m (prefixCost b t) (m+1-t) ≤ batchN m b := by
  have bm : b ≤ m := (Nat.le_self_pow (by decide : 2 ≠ 0) b).trans hm
  have tb : t < b := ht.symm ▸ Nat.lt_two_pow_self
  apply finish (by omega) (by omega)
  have factor : 4*m^2 ≤ 4^b := by
    calc
      _ ≤ 2^2 * 2^b := Nat.mul_le_mul_left _ hn
      _ ≤ 2^(2*b) := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4^b := by rw [Nat.pow_mul]
  calc
    _ ≤ 4^(2^t) * (64*b^2)^(2^t) := Nat.mul_le_mul (ht ▸ factor) (prefix_bound hb t)
    _ = _ := by rw [← Nat.mul_pow, ← Nat.mul_assoc]

/-- Before the switch the prefix cost is at most 2^m. -/
private theorem prefix_small (hb : 16 ≤ b) (hm : b^2 ≤ m) (ht : b = 2^t) (hj : j < t) :
    prefixCost b j ≤ 2^m := by
  have exp : 2^j ≤ b := (Nat.pow_le_pow_right (by decide) hj.le).trans_eq ht.symm
  calc
    _ ≤ (64*b^2)^(2^j) := prefix_bound hb j
    _ ≤ (2^b)^(2^j) := Nat.pow_le_pow_left (base_bound hb) _
    _ ≤ 2^m := by
      rw [← Nat.pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      exact (Nat.mul_le_mul_left b exp).trans (by rwa [← pow_two])

/-- The restart uses b copies of the short representation. Since
16b ≤ m, even the scaled cost has exponent at most m² in base two. -/
private theorem restart_bound (hb : 16 ≤ b) (hm : b^2 ≤ m) (hn : m^2 ≤ 2^b)
    (small : K ≤ 2^m) :
    4*m^2*restartCost b (shortCost m K) ≤ (256*b^2)^(2^b) := by
  have spread : 16*b ≤ m := (Nat.mul_le_mul_right b hb).trans (by rwa [← pow_two])
  have pos : 0 < m := by omega
  have sum : 2+b+(2+(1+(m+1+m)*2)*b) ≤ m^2 := by
    nlinarith only [Nat.mul_le_mul_right m spread, Nat.le_mul_of_pos_left b pos, hb]
  have comp : compressed m K ≤ 2^(m+1+m) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ small
  have cost : shortCost m K ≤ 2^(1+(m+1+m)*2) := by
    rw [Nat.pow_add, Nat.pow_mul]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left comp _)
  calc
    _ ≤ (2^2 * 2^b) * (2^2 * (2^(1+(m+1+m)*2))^b) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hn)
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left cost b))
    _ = 2^(2+b+(2+(1+(m+1+m)*2)*b)) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    _ ≤ 2^(2^b) := Nat.pow_le_pow_right (by decide) (sum.trans hn)
    _ ≤ _ := Nat.pow_le_pow_left (by nlinarith only [hb]) _

/-- There is room for the ordinary steps remaining after the b simultaneous
insertions. -/
theorem restart_end (hb : 16 ≤ b) (hm : b^2 ≤ m) (ht : b = 2^t) (hn : m^2 ≤ 2^b)
    (hj : j < t) :
    finalCost m (restartCost b (shortCost m (prefixCost b j))) (m+1-b) ≤ batchN m b := by
  have bm := (Nat.le_self_pow (by decide : 2 ≠ 0) b).trans hm
  exact finish (by omega) (by omega) (restart_bound hb hm hn (prefix_small hb hm ht hj))

/-- At each early step the same scaled restart bound pays for both
partner estimates and the discarded tuples with repeated marks. -/
theorem prefix_ready (hb : 16 ≤ b) (hm : b^2 ≤ m) (ht : b = 2^t) (hn : m^2 ≤ 2^b)
    (hj : j < t) :
    2*(m+1)*(2*b*prefixCost b j) ≤ batchN m b ∧
    2*(m+1)*compressed m (prefixCost b j) ≤ batchN m b ∧
    2*m^2*(shortCost m (prefixCost b j))^b ≤ batchN m b := by
  have bm : 2*b ≤ m := (Nat.mul_le_mul_right b (by omega : 2 ≤ b)).trans
    (by rwa [← pow_two])
  have bp : 0 < b := by omega
  let K := prefixCost b j
  let J := shortCost m K
  have upper : 4*m^2*restartCost b J ≤ batchN m b := by
    refine (restart_bound hb hm hn (prefix_small hb hm ht hj)).trans ?_
    exact Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by decide) (by omega))
  have comp : compressed m K ≤ restartCost b J := by
    calc
      _ ≤ (compressed m K)^2 := Nat.le_self_pow (by decide) _
      _ ≤ J := Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
      _ ≤ J^b := Nat.le_self_pow bp.ne' _
      _ ≤ restartCost b J := Nat.le_mul_of_pos_left _ (by decide : 0 < 4)
  have room : 2*(m+1)*compressed m K ≤ batchN m b :=
    (Nat.mul_le_mul (show 2*(m+1) ≤ 4*m^2 by nlinarith) comp).trans upper
  have first : 2*b ≤ 2^(m+1) := (bm.trans (Nat.le_succ m)).trans Nat.lt_two_pow_self.le
  exact ⟨(Nat.mul_le_mul_left _ (Nat.mul_le_mul_right K first)).trans room, room,
    (Nat.mul_le_mul (Nat.mul_le_mul_right (m^2) (by decide : 2 ≤ 4))
      (Nat.le_mul_of_pos_left (J^b) (by decide : 0 < 4))).trans upper⟩

end GrekosScalar
