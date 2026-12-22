import Conjectures.CompoundTraceJSVSchedule
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! # Splitting a permutation cycle at two distinguished columns -/

namespace CompoundTrace.RandomTape.JSV
open Equiv Equiv.Perm Finset

variable {n : ℕ} {f : Perm (Fin n)} {x y : Fin n}

/-- The shortest nonnegative path in a permutation is simple. -/
theorem simple_path (h : f.SameCycle x y) :
    ∃ d : ℕ, (f^d) x = y ∧ d < n ∧
      ∀ i j : ℕ, i < j → j ≤ d → (f^i) x ≠ (f^j) x := by
  let d := Nat.find h.exists_nat_pow_eq
  have hd : (f^d) x = y := Nat.find_spec h.exists_nat_pow_eq
  have simple (i j : ℕ) (ij : i < j) (jd : j ≤ d) :
      (f^i) x ≠ (f^j) x := by
    intro eq
    have shorter : (f^(d-j+i)) x = y := by
      rw [pow_add,mul_apply,eq,← mul_apply,← pow_add,Nat.sub_add_cancel jd,hd]
    have := Nat.find_min' h.exists_nat_pow_eq shorter
    change d ≤ _ at this
    omega
  refine ⟨d,hd,?_,simple⟩
  have inj : Function.Injective (fun k : Fin (d+1) => (f^k.val) x) := by
    intro i j e
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact (simple _ _ l (by omega) e).elim
    · exact Fin.ext l
    exact (simple _ _ l (by omega) e.symm).elim
  change d+1 ≤ n
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

theorem same_cycle_closed (h : f.SameCycle x y) {P : Fin n → Prop}
    (start : P x) (step : ∀ a, P a → P (f a)) : P y := by
  obtain ⟨i,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => simpa
  | succ i ih => rw [pow_succ',mul_apply]; exact step _ ih

theorem split_cycle (hne : x ≠ y) (h : f.SameCycle x y) :
    ¬ (f * swap x y).SameCycle x y := by
  obtain ⟨d,hd,_,simple⟩ := simple_path h
  have pos : 0 < d := Nat.pos_of_ne_zero fun e => hne (by simpa [e] using hd)
  let P := fun z => ∃ i : ℕ, 0 < i ∧ i ≤ d ∧ (f^i) x = z
  have sy : P y := ⟨d,pos,le_rfl,hd⟩
  have sx : ¬ P x := by
    rintro ⟨i,pi,id,eq⟩
    exact simple 0 i pi id (by simpa using eq.symm)
  intro same
  refine sx (same_cycle_closed same.symm sy ?_)
  intro z hz
  rw [mul_apply]
  by_cases zy : z = y
  · rw [zy,swap_apply_right]
    exact ⟨1,by decide,pos,by rw [pow_one]⟩
  have zx : z ≠ x := fun e => sx (e ▸ hz)
  rw [swap_apply_of_ne_of_ne zx zy]
  obtain ⟨i,_,id,eq⟩ := hz
  have ne : i ≠ d := by rintro rfl; exact zy (eq.symm.trans hd)
  exact ⟨i+1,by omega,by omega,by rw [pow_succ',mul_apply,eq]⟩

end CompoundTrace.RandomTape.JSV
