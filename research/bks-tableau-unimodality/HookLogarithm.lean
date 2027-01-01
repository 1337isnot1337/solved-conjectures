import HookConvolution

/-! # Logarithmic derivatives of products of finite differences -/

namespace HookAudit.Forms
open Finset

def euler (a : Seq) : Seq := fun i => (i:ℤ)*a i

def logTerm (d : ℕ) : Seq := fun i => if 0 < i ∧ d ∣ i then d else 0

def logSum : List ℕ → Seq
  | [] => 0
  | d::ds => logTerm d + logSum ds

theorem conv_sub (a b c : Seq) : conv (a-b) c = conv a c - conv b c := by
  funext n
  simp only [conv,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem conv_add (a b c : Seq) : conv (a+b) c = conv a c + conv b c := by
  funext n
  simp only [conv,Pi.add_apply,add_mul,sum_add_distrib]

private theorem factors_sub (ds : List ℕ) (a b : Seq) :
    factors ds (a-b) = factors ds a - factors ds b := by
  induction ds generalizing a b with
  | nil => rfl
  | cons d ds ih =>
    have eq : diff d (a-b) = diff d a - diff d b := by
      funext i
      simp only [diff,Pi.sub_apply]
      split <;> omega
    rw [factors,eq,ih,factors,factors]

private theorem log_diff {d : ℕ} (pos : 0 < d) (i : ℕ) :
    diff d (logTerm d) i = if i = d then d else 0 := by
  rw [diff]
  rcases lt_trichotomy i d with h|rfl|h
  · have no : ¬ (0 < i ∧ d ∣ i) := fun x => h.not_ge (Nat.le_of_dvd x.1 x.2)
    simp [logTerm,no,h.ne,h.not_ge]
  · simp [logTerm,pos]
  have e : d ∣ i ↔ d ∣ i-d := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_sub_mod h.le]
  rw [ite_eq_left h.le,ite_eq_right h.ne']
  simp only [logTerm,show 0 < i by omega,show 0 < i-d by omega,true_and]
  by_cases hi : d ∣ i
  · rw [ite_eq_left hi,ite_eq_left (e.mp hi),sub_self,Nat.cast_zero]
  rw [ite_eq_right hi,ite_eq_right (mt e.mpr hi),sub_self,Nat.cast_zero]

private theorem log_conv {d : ℕ} (pos : 0 < d) (a : Seq) (i : ℕ) :
    conv (logTerm d) (diff d a) i = if d ≤ i then (d:ℤ)*a (i-d) else 0 := by
  rw [conv_diff,conv_comm,← conv_diff,conv_comm,conv]
  simp [log_diff pos]

private theorem euler_diff {d : ℕ} (pos : 0 < d) (a : Seq) :
    euler (diff d a) = diff d (euler a) - conv (logTerm d) (diff d a) := by
  funext i
  rw [Pi.sub_apply,log_conv pos]
  simp only [euler,diff]
  split
  next h =>
    rw [Nat.cast_sub h]
    ring
  ring

theorem derivative {ds : List ℕ} (pos : ∀ d ∈ ds, 0 < d) (a : Seq) :
    euler (factors ds a) = factors ds (euler a) - conv (logSum ds) (factors ds a) := by
  induction ds generalizing a with
  | nil =>
    funext i
    simp [logSum,factors,conv]
  | cons d ds ih =>
    rw [factors,ih (fun j h => pos _ (List.mem_cons_of_mem _ h)),
      euler_diff (pos d List.mem_cons_self),factors_sub,← conv_factors,logSum,conv_add,factors]
    exact sub_sub _ _ _

theorem divide_factors {ds : List ℕ} (pos : ∀ d ∈ ds, 0 < d) (a : Seq) :
    ∃ b, factors ds b = a := by
  induction ds with
  | nil => exact ⟨a,rfl⟩
  | cons d ds ih =>
    obtain ⟨b,hb⟩ := ih (fun j m => pos _ (List.mem_cons_of_mem _ m))
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (pos d List.mem_cons_self).ne'
    have eq : b = diff (k+1) (HookAudit.quotient 0 k b) := by
      funext i
      exact Int.modEq_zero_iff.mp (quotient_step (a := b) (m := 0) (K := i) k i le_rfl)
    exact ⟨_,by rw [factors,← eq,hb]⟩

theorem recurrence {ds ns : List ℕ} (pd : ∀ d ∈ ds, 0 < d) (pn : ∀ d ∈ ns, 0 < d)
    {a : Seq} (product : factors ds a = factors ns HookAudit.start) :
    a 0 = 1 ∧ euler a = conv (logSum ds - logSum ns) a := by
  have zero := congrFun product 0
  rw [at_zero pd,at_zero pn] at zero
  refine ⟨zero,?_⟩
  have z : euler HookAudit.start = 0 := by
    funext i
    simp [euler,HookAudit.start]
  have v : factors ns 0 = 0 := by
    clear product
    induction ns with
    | nil => rfl
    | cons d ns ih =>
      rw [factors,show diff d 0 = 0 by funext j; simp [diff]]
      exact ih (fun j h => pn _ (List.mem_cons_of_mem _ h))
  have h := congrArg euler product
  rw [derivative pd,derivative pn,z,v,← product] at h
  have eq : factors ds (euler a) = factors ds (conv (logSum ds - logSum ns) a) := by
    rw [← conv_factors,conv_sub]
    exact by linear_combination h
  funext i
  exact Int.modEq_zero_iff.mp (cancel_all (m := 0) (K := i) pd
    (fun k _ => Int.modEq_zero_iff.mpr (congrFun eq k)) i le_rfl)

end HookAudit.Forms
