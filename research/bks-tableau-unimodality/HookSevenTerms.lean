import HookQuintic
import HookFiveSign

/-!
# Numerator shifts and three ranges for seven cells

For a first row L put r=L+3 and write each numerator exponent as
r+d. Expand by subset size q and total offset d. Throughout the
first half, x=2k+s is less than 7r. For large r the fourth and all
higher orders vanish. In the middle range a triple can still meet
the first two terms of the zero-extended reciprocal series.
-/

namespace HookAudit.Seven
open Five (ext)

structure Term where
  q : ℕ
  d : ℤ

def bump (a : ℤ) (e : Term) : Term := ⟨e.q+1,a+e.d⟩

def terms : List ℤ → List Term
  | [] => [⟨0,0⟩]
  | d :: ds => let t := terms ds; t ++ t.map (bump d)

def offsets (N : List ℕ) (r : ℤ) := N.map (fun a : ℕ => (a:ℤ)-r)

def Term.idx (e : Term) (r k : ℤ) : ℤ := k - e.q*r - e.d

def Term.coeff (e : Term) (r k : ℤ) (f : Seq) : ℤ :=
  (-1)^e.q * ext f (e.idx r k)

private theorem bump_coeff (a : ℕ) (r k : ℤ) (f : Seq) (e : Term) :
    (bump (a-r) e).coeff r k f = -e.coeff r (k-a) f := by
  have e0 : (bump (a-r) e).idx r k = e.idx r (k-a) := by
    simp only [Term.idx,bump,Nat.cast_add,Nat.cast_one]
    ring
  unfold Term.coeff
  rw [e0]
  simp only [bump,pow_succ]
  ring

theorem expand (N : List ℕ) (f : Seq) (r k : ℤ) :
    ext (factors N f) k =
      ((terms (offsets N r)).map fun e => e.coeff r k f).sum := by
  induction N generalizing k with
  | nil => simp [factors,terms,offsets,Term.coeff,Term.idx]
  | cons a N ih =>
    rw [factors,← factors_comm,Five.shift,ih,ih]
    change _ = ((terms (((a:ℤ)-r)::offsets N r)).map _).sum
    rw [terms,List.map_append,List.sum_append,List.map_map,sub_eq_add_neg]
    congr 1
    have neg (l : List Term) :
        - (l.map fun e => e.coeff r (k-a) f).sum =
          (l.map fun e => (bump (a-r) e).coeff r k f).sum := by
      induction l with
      | nil => simp
      | cons e l i => simp only [List.map_cons,List.sum_cons,neg_add,i,bump_coeff]
    exact neg _

def bot (g : ℕ) (r : ℤ) : ℤ := 2*g*r + if g = 1 then -1 else 0

def cap (g : ℕ) (r : ℤ) : ℤ := if g = 3 then 7*r-1 else 2*(g+1)*r

def farPrice (g q : ℕ) : ℤ := if g = 2 ∧ q = 3 then -60000000 else 0

def Term.x (e : Term) (r x : ℤ) : ℤ := x - 2*e.q*r - 2*e.d

def price (c : Curve) (g : ℕ) (r x : ℤ) (e : Term) : ℤ :=
  if e.q ≤ g then
    let y := e.x r x
    (-1)^e.q * c.main y - c.B*y^2 - c.E
  else farPrice g e.q

private theorem near_bound {c : Curve} (h : Valid c) (q : ℕ) (n : ℤ)
    (lo : -22 ≤ 2*n+c.s) :
    (-1)^q * c.main (2*n+c.s) - c.B*(2*n+c.s)^2 - c.E ≤
      (-1)^q * ext c.value n := by
  obtain ⟨l,u⟩ := envelope h.bounds n lo
  unfold Curve.lower at l
  unfold Curve.upper at u
  have sign (j : ℕ) : (-1:ℤ)^j = 1 ∨ (-1:ℤ)^j = -1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ]; rcases ih with t|t <;> simp [t]
  rcases sign q with t|t <;> rw [t] <;> linarith only [l,u]

private theorem far_bound {c : Curve} (h : Valid c) (q g : ℕ) (n r : ℤ)
    (area : g = 1 ∨ g = 2 ∨ g = 3) (big : 13 ≤ r) (skip : g < q)
    (hi : 2*n + c.s ≤ cap g r - 2*(q:ℤ)*r + 20) :
    farPrice g q ≤ (-1)^q * ext c.value n := by
  have s := h.bounds.1
  by_cases fourth : 4 ≤ q
  · have t : 8*r ≤ 2*(q:ℤ)*r :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have a : cap g r ≤ 7*r-1 := by
      rcases area with rfl|rfl|rfl <;> simp [cap] <;> omega
    simp [ext,show n < 0 by omega,farPrice,show q ≠ 3 by omega]
  rcases (show q = 2 ∨ q = 3 by omega) with rfl | rfl
  · simpa [farPrice] using nonneg h n
  have left : g = 1 ∨ g = 2 := by omega
  rcases left with rfl | rfl
  · norm_num [cap] at hi
    simp [farPrice,ext,show n < 0 by omega]
  · norm_num [cap] at hi
    have t := before h.bounds n (by omega)
    norm_num [farPrice]
    omega

theorem price_le {c : Curve} (h : Valid c) (e : Term) (g : ℕ) (r k : ℤ)
    (area : g = 1 ∨ g = 2 ∨ g = 3) (big : 13 ≤ r)
    (lo : bot g r ≤ 2*k+c.s) (hi : 2*k+c.s ≤ cap g r)
    (bound : -10 ≤ e.d ∧ e.d ≤ 10) :
    price c g r (2*k+c.s) e ≤ e.coeff r k c.value := by
  have eq : e.x r (2*k+c.s) = 2*e.idx r k + c.s := by
    unfold Term.x Term.idx
    ring
  unfold Term.coeff price
  split
  · rename_i t
    rw [eq]
    apply near_bound h
    have d : 2*(e.q:ℤ)*r ≤ 2*(g:ℤ)*r :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [← eq]
    unfold Term.x bot at *
    split at lo <;> omega
  · apply far_bound h _ _ _ r area big (by omega)
    rw [← eq]
    unfold Term.x
    omega

end HookAudit.Seven
