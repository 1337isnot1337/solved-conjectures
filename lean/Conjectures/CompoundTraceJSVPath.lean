import Conjectures.CompoundTraceJSVRoute

/-! # A one-ended augmenting path with at most n moves -/

namespace CompoundTrace.RandomTape.JSV
open Equiv Equiv.Perm Finset
noncomputable section

variable {n : ℕ}

structure Circuit (f : Matching n) (a : Fin n) (d : ℕ) : Prop where
  bound : d < n
  terminal : (f^(d+1)) a = a
  simple : ∀ i j : ℕ, i < j → j ≤ d → (f^i) a ≠ (f^j) a

theorem circuit_exists (f : Matching n) (a : Fin n) : ∃ d, Circuit f a d := by
  obtain ⟨d,e,b,s⟩ := simple_path (SameCycle.refl f a).apply_left
  refine ⟨d,b,by rw [pow_succ,mul_apply,e],?_⟩
  intro i j ij jd
  cases j with
  | zero => omega
  | succ j =>
    cases i with
    | zero =>
      rw [pow_zero,one_apply,pow_succ,mul_apply]
      exact fun h => s j d (by omega) le_rfl (h.symm.trans e.symm)
    | succ i =>
      rw [pow_succ,mul_apply,pow_succ,mul_apply]
      exact s _ _ (by omega) (by omega)

variable {f : Matching n} {a : Fin n} {d : ℕ} {p : Duo n}

theorem Circuit.cover (c : Circuit f a d) (j : Fin n) (hj : f.SameCycle a j) :
    ∃ i ≤ d, (f^i) a = j := by
  let P := fun k => ∃ i ≤ d, (f^i) a = k
  refine same_cycle_closed (P:=P) hj ⟨0,by omega,by simp⟩ ?_
  rintro _ ⟨i,hi,rfl⟩
  rcases eq_or_lt_of_le hi with e|e
  · subst i
    exact ⟨0,by omega,by rw [← mul_apply,← pow_succ',c.terminal,pow_zero,one_apply]⟩
  exact ⟨i+1,e,by rw [pow_succ',mul_apply]⟩

private def Reached (a : Fin n) (p : Duo n) (t : ℕ) (s : Track n) :=
  let z := fun i : ℕ => (next p ^ i) a
  s.1 = z t ∧ s.2.2 a = p.2 (z t) ∧
    (∀ i < t, s.2.1 (z i) = p.2 (z i)) ∧
    (∀ j, (∀ i ≤ t, z i ≠ j) → s.2.1 j = p.1 j ∧ s.2.2 j = p.2 j)

private theorem reached (c : Circuit (next p) a d) {t : ℕ} (ht : t ≤ d) :
    Reached a p t (walk a p t) := by
  induction t with
  | zero => exact ⟨rfl,rfl,fun _ h => by omega,fun _ _ => ⟨rfl,rfl⟩⟩
  | succ t ih =>
    let z := fun i : ℕ => (next p ^ i) a
    let s := walk a p t
    have prev : Reached a p t s := ih (by omega)
    obtain ⟨curr,pend,done,free⟩ := prev
    have fresh : ∀ i ≤ t, z i ≠ z (t+1) := fun i hi => c.simple i _ (by omega) ht
    obtain ⟨unused,other⟩ := free (z (t+1)) fresh
    have move : follow a s = z (t+1) := by
      apply s.2.1.injective
      rw [follow,apply_symm_apply,unused,pend]
      unfold z
      rw [pow_succ',mul_apply,next_edge]
    rw [walk_step]
    change Reached a p (t+1) (advance a s)
    unfold advance
    rw [move]
    refine ⟨rfl,?_,?_,?_⟩
    · rw [mul_apply,swap_apply_left,other]
    · intro i hi
      rw [mul_apply,curr]
      rcases eq_or_lt_of_le (show i ≤ t by omega) with e|e
      · subst i
        rw [swap_apply_left,unused]
        unfold z
        rw [pow_succ',mul_apply,next_edge]
      rw [swap_apply_of_ne_of_ne (c.simple _ _ e (by omega)) (fresh i e.le)]
      exact done i e
    intro j hj
    have ja : j ≠ a := Ne.symm (by simpa [z] using hj 0 (by omega))
    have jc : j ≠ s.1 := by rw [curr]; exact Ne.symm (hj t (by omega))
    have jy := Ne.symm (hj (t+1) le_rfl)
    rw [mul_apply,swap_apply_of_ne_of_ne jc jy,mul_apply,swap_apply_of_ne_of_ne ja jy]
    exact free j fun i hi => hj i (by omega)

theorem Circuit.flow_eq (M : Input n) (c : Circuit (next p) a d) {t : ℕ} (ht : t ≤ d) :
    flow M a (walk a p t) = cut M a p.1 * full M p.2 := by
  induction t with
  | zero => exact flow_start _ _ _
  | succ t ih =>
    rw [walk_step,← ih (by omega)]
    apply advance_flow
    intro e
    have h := (reached c ht).1
    rw [walk_step] at h
    change follow a (walk a p t) = _ at h
    exact c.simple 0 (t+1) (by omega) ht (by simpa [e] using h)

theorem Circuit.finish (c : Circuit (next p) a d) :
    (walk a p d).2.1 = (exchange {a} p).1 ∧ (walk a p d).2.2 a = p.1 a := by
  obtain ⟨curr,pend,done,free⟩ := reached c (le_refl d)
  change (walk a p d).1 = (next p ^ d) a at curr
  have last : p.2 ((next p^d) a) = p.1 a := by
    rw [← next_edge p,← mul_apply (next p) (next p ^ d),← pow_succ',c.terminal]
  refine ⟨?_,pend.trans last⟩
  apply Equiv.ext
  intro j
  by_cases hit : (next p).SameCycle a j
  · rw [(exchange_on ((meet_one a p j).mpr hit)).1]
    obtain ⟨i,hi,rfl⟩ := c.cover j hit
    rcases eq_or_lt_of_le hi with e|e
    · subst i
      rw [last,← curr,walk_hole]
    exact done i e
  rw [(exchange_off (mt (meet_one a p j).mp hit)).1]
  refine (free j ?_).1
  rintro i _ rfl
  exact hit (SameCycle.refl _ _).pow_right

end
end CompoundTrace.RandomTape.JSV
