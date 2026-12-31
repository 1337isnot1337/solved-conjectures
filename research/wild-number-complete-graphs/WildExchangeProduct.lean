import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Product estimate for the number of paths

The recurrences are indexed by directed edges. At a vertex of degree d
each forward choice occurs exactly d-1 times across the d incoming edges.
Use AM-GM with integer arguments to keep all bounds in ℕ.
-/

namespace WildExchange
open Finset
variable {V : Type*} [DecidableEq V]

private theorem smooth {a m b : ℕ} (ha : a ≤ m) (hb : m ≤ b) :
    a * b ≤ m * (a + b - m) := by
  have aux : a + b - m = a + (b-m) := by omega
  rw [aux, Nat.mul_add]
  calc
    a*b = a*m + a*(b-m) := by rw [← Nat.mul_add,Nat.add_sub_of_le hb]
    _ ≤ a*m + m*(b-m) := Nat.add_le_add_left (Nat.mul_le_mul_right (b-m) ha) _
    _ = _ := by rw [Nat.mul_comm a m]

private theorem product_mean (S : Finset V) (f : V → ℕ) (m : ℕ)
    (eq : ∑ i ∈ S, f i = S.card * m) : ∏ i ∈ S, f i ≤ m^S.card := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases ok : ∀ i ∈ S, f i ≤ m
    · exact prod_le_pow_card S f m ok
    push Not at ok
    obtain ⟨j,hj,b⟩ := ok
    have existsSmall : ∃ i ∈ S, f i ≤ m := by
      by_contra! none
      have h : ∑ _ ∈ S, m < ∑ i ∈ S, f i := sum_lt_sum_of_nonempty ⟨j,hj⟩ none
      rw [sum_const,Nat.nsmul_eq_mul,eq] at h
      exact lt_irrefl _ h
    obtain ⟨i,hi,a⟩ := existsSmall
    have jne : j ≠ i := fun h => b.not_ge (h.symm ▸ a)
    let T := S.erase i
    have jt : j ∈ T := mem_erase.mpr ⟨jne,hj⟩
    let g := Function.update f j (f i + f j - m)
    have same (k : V) (hk : k ∈ T.erase j) : g k = f k :=
      Function.update_of_ne (mem_erase.mp hk).1 _ _
    have val : g j = f i + f j - m := Function.update_self _ _ _
    have num : S.card = T.card + 1 := (card_erase_add_one hi).symm
    have mass : ∑ k ∈ T, g k = T.card*m := by
      rw [← add_sum_erase S f hi,← add_sum_erase T f jt,num,Nat.succ_mul] at eq
      rw [← add_sum_erase T g jt,val,sum_congr rfl same]
      have sub : f i + f j - m + m = f i + f j := Nat.sub_add_cancel (by omega)
      change f i + (f j + (T.erase j).sum f) = T.card*m + m at eq
      change f i + f j - m + (T.erase j).sum f = T.card * m
      omega
    have h := ih T (erase_ssubset hi) g mass
    rw [← mul_prod_erase S f hi,← mul_prod_erase T f jt,← Nat.mul_assoc,num,pow_succ']
    have lower := Nat.mul_le_mul_left m h
    rw [← mul_prod_erase T g jt,val,prod_congr rfl same,← Nat.mul_assoc] at lower
    exact (Nat.mul_le_mul_right _ (smooth a b.le)).trans lower

private theorem mean (S : Finset V) (f : V → ℕ) :
    S.card^S.card * (∏ v ∈ S, f v) ≤ (∑ v ∈ S, f v)^S.card := by
  have h := product_mean S (fun i => S.card * f i) (∑ i ∈ S, f i) (mul_sum ..).symm
  rwa [prod_mul_distrib,prod_const] at h

private theorem count_others (S : Finset V) (f : V → ℕ) :
    (∏ v ∈ S, ∏ w ∈ S.erase v, f w) = (∏ v ∈ S, f v)^(S.card-1) := by
  calc
    _ = ∏ v ∈ S, ∏ w ∈ S, if w ≠ v then f w else 1 := by
      refine prod_congr rfl fun v _ => ?_
      rw [← prod_filter, filter_ne']
    _ = _ := by
      rw [prod_comm,← prod_pow]
      refine prod_congr rfl fun w hw => ?_
      rw [← prod_filter,filter_ne,prod_const,card_erase_of_mem hw]

theorem product_forward (S : Finset V) (h : 2 ≤ S.card) (f : V → ℕ) :
    (S.card-1)^S.card * (∏ v ∈ S, f v) ≤
      ∏ v ∈ S, (∑ w ∈ S.erase v, f w) := by
  have z : (∏ v ∈ S, ((S.card-1)^(S.card-1) * ∏ w ∈ S.erase v, f w))
      ≤ ∏ v ∈ S, (∑ w ∈ S.erase v, f w)^(S.card-1) := by
    apply prod_le_prod
    intro v hv
    have m := mean (S.erase v) f
    rwa [card_erase_of_mem hv] at m
  rw [prod_mul_distrib,prod_const,count_others,prod_pow,← pow_mul,
    Nat.mul_comm (S.card-1) S.card,pow_mul,← mul_pow] at z
  exact (Nat.pow_le_pow_iff_left (by omega : S.card-1 ≠ 0)).mp z

-- Integer supporting inequalities at degree 6 and on [2,3].
private theorem six (d : ℕ) (lo : 2 ≤ d) :
    5^d * (7^d * 2^6) ≤ (d-1)^d * (2^d * 7^6) := by
  by_cases small : d ≤ 18
  · interval_cases d <;> decide +kernel
  rw [← mul_assoc,← mul_pow,← mul_assoc,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) d) (by decide)

private theorem low (d : ℕ) (lo : 2 ≤ d) :
    8^d ≤ (d-1)^d * 2^6 := by
  by_cases small : d ≤ 8
  · interval_cases d <;> decide +kernel
  exact (Nat.pow_le_pow_left (by omega : 8 ≤ d-1) d).trans
    (Nat.le_mul_of_pos_right _ (by decide))

def growth (S : Finset V) (d : V → ℕ) := ∏ v ∈ S, (d v-1)^(d v)

omit [DecidableEq V] in
theorem six_growth (S : Finset V) (d : V → ℕ) (lo : ∀ v ∈ S, 2 ≤ d v)
    (high : 6*S.card ≤ ∑ v ∈ S, d v) :
    5^(∑ v ∈ S, d v) ≤ growth S d := by
  have main := prod_le_prod (s := S) (fun v hv => six (d v) (lo v hv))
  simp only [prod_mul_distrib,prod_pow_eq_pow_sum,sum_const,Nat.nsmul_eq_mul] at main
  rw [Nat.mul_comm S.card 6] at main
  let D := ∑ v ∈ S, d v
  let k := 6*S.card
  have ratio : 2^D * 7^k ≤ 7^D * 2^k := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show k ≤ D from high)
    rw [hj,pow_add,pow_add]
    calc
      _ = (2^k * 7^k) * 2^j := by ring
      _ ≤ (2^k * 7^k) * 7^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j)
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right (main.trans (Nat.mul_le_mul_left _ ratio))
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

omit [DecidableEq V] in
theorem low_growth (S : Finset V) (d : V → ℕ) (lo : ∀ v ∈ S, 2 ≤ d v)
    (high : 8*S.card ≤ 3 * ∑ v ∈ S, d v) :
    8^(∑ v ∈ S, d v) ≤ (growth S d)^4 := by
  have main := prod_le_prod (s := S) (fun v hv => low (d v) (lo v hv))
  rw [prod_mul_distrib,prod_const,prod_pow_eq_pow_sum,← pow_mul] at main
  let D := ∑ v ∈ S, d v
  let k := 6*S.card
  have z : 8^D * (2^k)^4 ≤ (8^D)^4 := by
    change (2^3)^D * (2^k)^4 ≤ ((2^3)^D)^4
    rw [← pow_mul,← pow_mul, ← pow_add, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold k D
    omega
  have h := z.trans (Nat.pow_le_pow_left main 4)
  rw [mul_pow] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos (Nat.pow_pos (by decide)))

end WildExchange
