import WildThirdPlans
import WildThirdFees

/-!
# Choose one orientation before placing the three variable marks

The choice is made from the individual upper costs. No single
event of failure is required to be independent of another.
-/

namespace WildExchange.Teams.Third
open Finset

def repeated (j : Fin 6) := 36*(5-j.val) + 6*j.val

/-- In the common-seed case the choice can depend on its third point. -/
inductive Common
  | two (p q r : Fin 6) (i j : Fin 9) (k : Fin 27)
  | three (x y : Fin 216) (h : coherent x.val y.val = true) (m : Fin 24)

def Common.plan : Common → Plan
  | .two p q r i j k =>
    ((repeated p,i.val),(opposite (repeated q),j.val),(repeated r,9+k.val))
  | .three x y _ m => prefer (common x.val y.val (last x.val y.val) m.val)

abbrev ListOfJobs (b : Mode) := Fin (exceptions b) → Job

def invoice {b : Mode} (p : ListOfJobs b) : ℕ := ∑ i, table (p i).1 (p i).2

def jobs (p : Plan) (j : Fin 3) : Job :=
  if j.val = 0 then p.1 else if j.val = 1 then p.2.1 else p.2.2

/-- Five marked colours in the first team and one in the second.
The diagonal counts in the first team give the equation total. -/
structure Six where
  p : Fin 6
  q : Fin 6
  rest : Fin 4 → Fin 6
  total : p.val + (∑ i, (rest i).val) = q.val
  a : Fin 9
  b : Fin 9
  c : Fin 4 → Fin 27

def Six.plan (d : Six) : ListOfJobs .five :=
  Fin.cons (repeated d.p,d.a.val) (Fin.cons (opposite (repeated d.q),d.b.val)
    fun i : Fin 4 => (repeated (d.rest i),9+(d.c i).val))

inductive Schedule : Mode → Type
  | together (p : Fin 5 → Common) : Schedule .joint
  | apart (x y : Fin 216) (h : coherent x.val y.val = true) : Schedule .split
  | six (s : Fin 20 → Six) : Schedule .five

def Schedule.plan {b : Mode} : Schedule b → Fin (choices b) → ListOfJobs b
  | .together p, i => jobs (p i).plan
  | .apart x y _, i =>
    let z := last x.val y.val
    jobs (prefer (if i.val = 0 then splitPlan x.val y.val z
      else if i.val = 1 then splitPlan y.val z x.val else splitPlan z x.val y.val))
  | .six s, i => (s i).plan

def tasks (mode : Mode) (q : Job) :=
  let n := q.1
  let a := q.2
  if n < 216 ∧ a < 39 ∧ feasible n = true ∧ (decide (36 ≤ a)) = divided mode then
    leaves (initial (n/36) (n/6%6) (n%6)) a
  else []

def work (mode : Mode) (p : ListOfJobs mode) (j : Fin (exceptions mode)) := tasks mode (p j)

def Rates := ∀ {n a : ℕ}, n < 216 → a < 39 → feasible n = true → value n a = table n a
def Checks := ∀ x y : Fin 216, check x.val y.val = true

private theorem compare_one (h : Rates) (mode : Mode) (q : Job) :
    bound (minimum mode) (prices (tasks mode q)) ≤ table q.1 q.2 := by
  unfold tasks
  dsimp only
  split
  · rename_i r
    obtain ⟨n,a,u,v⟩ := r
    rw [← h n a u]
    have same : minimum mode = if q.2 < 36 then 669 else 670 := by
      cases mode <;> simp [divided] at v <;> simp [minimum,v]
    rw [same]
    exact le_rfl
  cases mode <;> exact Nat.zero_le _

theorem compare_all (h : Rates) (mode : Mode) (p : ListOfJobs mode) :
    ∑ j, bound (minimum mode) (prices (work mode p j)) ≤ invoice (b := mode) p :=
  sum_le_sum fun j _ => compare_one h mode (p j)

private theorem double_home :
    (∀ p : Fin 6, ∀ i : Fin 9, table (repeated p) i.val ≤ 76776) ∧
    (∀ p : Fin 6, ∀ i : Fin 9, table (opposite (repeated p)) i.val ≤ 76776) ∧
    (∀ p : Fin 6, ∀ i : Fin 27, table (repeated p) (9+i.val) ≤ 59213) := by
  decide +kernel

private theorem winner (p : Plan) : bill (prefer p) = best p := by
  unfold prefer best
  split
  · exact (min_eq_left ‹_›).symm
  exact (min_eq_right (le_of_not_ge ‹_›)).symm

private theorem both (h : Checks) {x y : Fin 216}
    (ok : coherent x.val y.val = true) :
    splitTotal x.val y.val (last x.val y.val) ≤ 747906 ∧
    ∀ m : Fin 24, best (common x.val y.val (last x.val y.val) m.val) ≤ 233482 := by
  have t := h x y
  simp only [check,ok,ite_true,Bool.and_eq_true,List.all_eq_true,fits,Bool.or_eq_true,
    decide_eq_true_eq] at t
  exact ⟨t.1,fun m => min_le_iff.mpr (t.2 _ (List.mem_range.mpr m.isLt))⟩

theorem affordable (h : Checks) (w : Common) : bill w.plan ≤ 233482 := by
  cases w with
  | two p q r i j k =>
    have a := double_home.1 p i
    have b := double_home.2.1 q j
    have c := double_home.2.2 r k
    simp only [Common.plan,bill]
    omega
  | three x y ok m =>
    rw [Common.plan,winner]
    exact (both h ok).2 m

private theorem prices_six :
    (∀ p : Fin 6, ∀ i : Fin 9, table (repeated p) i.val ≤ 41319 + 23000*p.val) ∧
    (∀ p : Fin 6, ∀ i : Fin 9, table (opposite (repeated p)) i.val + 23000*p.val ≤ 158749) ∧
    (∀ p : Fin 6, ∀ i : Fin 27, table (repeated p) (9+i.val) ≤ 26105 + 23000*p.val) := by
  decide +kernel

theorem six_total (d : Six) : invoice (b := .five) d.plan ≤ 304488 := by
  have a := prices_six.1 d.p d.a
  have b := prices_six.2.1 d.q d.b
  have c := sum_le_sum (s := univ) fun i _ => prices_six.2.2 (d.rest i) (d.c i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,← mul_sum] at c
  have t := d.total
  change (∑ i : Fin 6, table (d.plan i).1 (d.plan i).2) ≤ _
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  change table (repeated d.p) d.a.val + (table (opposite (repeated d.q)) d.b.val +
    (∑ i : Fin 4, table (repeated (d.rest i)) (9+(d.c i).val))) ≤ _
  omega

private theorem bill_three (p : Plan) :
    (∑ j : Fin 3, table (jobs p j).1 (jobs p j).2) = bill p := by
  rw [Fin.sum_univ_three]
  rfl

theorem combined (h : Checks) {m : Mode} (w : Schedule m) :
    ∑ i, invoice (b := m) (w.plan i) ≤ choices m * cap m := by
  cases w with
  | together p =>
    have t := sum_le_sum (s := univ) fun i _ => affordable h (p i)
    rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at t
    have eq (i : Fin 5) : invoice (b := .joint) ((Schedule.together p).plan i) =
        bill (p i).plan := bill_three _
    change (∑ i : Fin 5, invoice (b := .joint) ((Schedule.together p).plan i)) ≤ _
    simp_rw [eq]
    exact t
  | apart x y ok =>
    let z := last x.val y.val
    have eq (i : Fin 3) : invoice (b := .split) ((Schedule.apart x y ok).plan i) =
        best (if i.val = 0 then splitPlan x.val y.val z
          else if i.val = 1 then splitPlan y.val z x.val else splitPlan z x.val y.val) :=
      (bill_three _).trans (winner _)
    change (∑ i : Fin 3, invoice (b := .split) ((Schedule.apart x y ok).plan i)) ≤ 747906
    simp_rw [eq]
    rw [Fin.sum_univ_three]
    simp
    exact (both h ok).1
  | six s =>
    have t := sum_le_sum (s := univ) fun i _ => six_total (s i)
    rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at t
    exact t

end WildExchange.Teams.Third
