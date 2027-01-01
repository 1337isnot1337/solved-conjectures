import HookSevenGrid
import HookSevenTerms

/-!
# Checking the three intervals

For each shifted argument X, the linear form on the endpoints equals
(u+v)X at u=cap−x and v=x−bot. Multiply each bound by (u+v)^5 to use
only integer arithmetic. The final grid must be entrywise nonnegative.
-/

namespace HookAudit.Seven

open Grid

def ends (g : ℕ) (R : ℤ) (e : Term) : Edge :=
  ((e.x R (bot g R),2*g-2*e.q),
   (e.x R (cap g R),(if g = 3 then 7 else 2*(g+1:ℤ))-2*e.q))

def unit : Edge := ((1,0),(1,0))

private theorem interp (g : ℕ) (R r x u v : ℤ) (e : Term)
    (a : u = cap g r - x) (b : v = x - bot g r) :
    atEdge (r-R) u v (ends g R e) = (u+v)*e.x r x := by
  have l : atLine (r-R) (ends g R e).1 = e.x r (bot g r) := by
    simp only [atLine,ends,Term.x,bot]
    ring
  have h : atLine (r-R) (ends g R e).2 = e.x r (cap g r) := by
    by_cases m : g = 3 <;> simp [atLine,ends,Term.x,cap,m] <;> ring
  rw [atEdge,l,h,a,b]
  unfold Term.x
  ring

def grid (c : Curve) (g : ℕ) (R : ℤ) (e : Term) : Table :=
  let p := ends g R e
  let w := unit
  if e.q ≤ g then
    let sign := (-1:ℤ)^e.q
    add (product (3*sign) [p,p,p,p,p])
      (add (product (-c.A*sign) [p,p,p,w,w])
        (add (product (-c.B) [p,p,w,w,w]) (product (-c.E) [w,w,w,w,w])))
  else if g = 2 ∧ e.q = 3 then product (-60000000) [w,w,w,w,w] else []

private theorem five (z u v a : ℤ) (p q r s t : Edge) :
    eval z u v 5 (product a [p,q,r,s,t]) =
      a * (atEdge z u v p * (atEdge z u v q * (atEdge z u v r *
        (atEdge z u v s * atEdge z u v t)))) := by
  simpa only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one] using eval_prod z u v a [p,q,r,s,t]

private theorem eval_grid (c : Curve) (g : ℕ) (R r x u v : ℤ) (e : Term)
    (a : u = cap g r - x) (b : v = x - bot g r) :
    eval (r-R) u v 5 (grid c g R e) = (u+v)^5 * price c g r x e := by
  have one : atEdge (r-R) u v unit = u+v := by simp [atEdge,atLine,unit]
  by_cases inc : e.q ≤ g
  · simp only [grid,price,ite_eq_left inc,eval_add,five,interp g R r x u v e a b,one,Curve.main]
    ring
  by_cases mid : g = 2 ∧ e.q = 3
  · simp only [grid,price,farPrice,ite_eq_right inc,ite_eq_left mid,five,one]
    ring
  simp only [grid,price,farPrice,ite_eq_right inc,ite_eq_right mid,eval,mul_zero]

def combined (c : Curve) (g : ℕ) (R : ℤ) : List Term → Table
  | [] => []
  | e :: es => add (grid c g R e) (combined c g R es)

private theorem eval_le {c : Curve} (h : Valid c) (g : ℕ) (R r k u v : ℤ) (es : List Term)
    (area : g = 1 ∨ g = 2 ∨ g = 3) (big : 13 ≤ r)
    (a : u = cap g r - (2*k+c.s)) (b : v = 2*k+c.s - bot g r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (bound : ∀ e ∈ es, -10 ≤ e.d ∧ e.d ≤ 10) :
    eval (r-R) u v 5 (combined c g R es) ≤
      (u+v)^5 * (es.map fun e => e.coeff r k c.value).sum := by
  induction es with
  | nil => simp [eval,combined]
  | cons e es ih =>
    rw [combined,eval_add,eval_grid c g R r _ u v e a b,List.map_cons,List.sum_cons,mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (add_nonneg hu hv) _)) ?_
    · exact price_le h e g r k area big (by omega) (by omega) (bound e List.mem_cons_self)
    · exact ih fun j hj => bound j (List.mem_cons_of_mem _ hj)

/-- Require a margin of one after removing the homogeneous factor. -/
def succeeds (t : Table) : Prop :=
  positive (add (product (-1) [unit,unit,unit,unit,unit]) t)

instance (t : Table) : Decidable (succeeds t) := by unfold succeeds; infer_instance

theorem interval {c : Curve} (h : Valid c) (g : ℕ) (R r k : ℤ) (es : List Term)
    (area : g = 1 ∨ g = 2 ∨ g = 3) (big : 13 ≤ R) (long : R ≤ r)
    (low : bot g r ≤ 2*k+c.s) (high : 2*k+c.s ≤ cap g r)
    (bound : ∀ e ∈ es, -10 ≤ e.d ∧ e.d ≤ 10)
    (ok : succeeds (combined c g R es)) :
    0 < (es.map fun e => e.coeff r k c.value).sum := by
  let u := cap g r - (2*k+c.s)
  let v := 2*k+c.s - bot g r
  have hu : 0 ≤ u := by unfold u; omega
  have hv : 0 ≤ v := by unfold v; omega
  have pos : 0 < u+v := by
    unfold u v
    rcases area with rfl|rfl|rfl <;> norm_num [bot,cap] <;> omega
  have e := eval_le h g R r k u v es area (by omega) rfl rfl hu hv bound
  have z := Grid.nonneg (r-R) u v ok 5 (by omega) hu hv
  have one : atEdge (r-R) u v unit = u+v := by simp [atEdge,atLine,unit]
  rw [eval_add,five,one] at z
  have w := pow_pos pos 5
  apply pos_of_mul_pos_right _ w.le
  exact lt_of_lt_of_le (by linarith only [w,z]) e

end HookAudit.Seven
