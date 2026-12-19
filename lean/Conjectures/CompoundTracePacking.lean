import Conjectures.CompoundTraceTruncation

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {A B : Matrix I I ℝ} {z : ℂ} {d : I → ℝ} {t : ℕ} {L : ℝ}

variable {k m : Degree I}

def Packing (E : I → I → ℝ) (k : ℕ) :=
  ∃ S : Finset I, k ≤ S.card ∧ ∃ e : Equiv.Perm ↥S, ∀ j, 0 < E (e j) j

theorem diag_eq (E : I → I → ℝ) (x : Face I m) :
    compound E m x x = ∑ e : Equiv.Perm ↥(active x), ∏ j : active x, E (e j) j := by
  change allDegrees E x.val x.val = _
  rw [all_entry]
  exact perfect_sum E _ _

theorem get_cycle (hE : Positive E) (ht : 0 < (compound E m).trace) :
    ∃ (x : Face I m) (e : Equiv.Perm ↥(active x)), ∀ j, 0 < E (e j) j := by
  rw [Matrix.trace] at ht
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero ht.ne'
  rw [Matrix.diag_apply,diag_eq] at hx
  obtain ⟨e,_,he⟩ := exists_ne_zero_of_sum_ne_zero hx
  exact ⟨x,e,fun j => lt_of_le_of_ne (hE _ _)
    (Ne.symm (prod_ne_zero_iff.mp he _ (mem_univ j)))⟩

theorem cycle_trace (hE : Positive E) (x : Face I m) (e : Equiv.Perm ↥(active x)) :
    (∏ j : active x, E (e j) j) ≤ (compound E m).trace := by
  rw [Matrix.trace]
  refine le_trans ?_ (single_le_sum (f:=fun i => Matrix.diag (compound E m) i)
    (fun i _ => compound_nn hE m i i) (mem_univ x))
  rw [Matrix.diag_apply,diag_eq]
  exact single_le_sum (f:=fun e : Equiv.Perm ↥(active x) => ∏ j : active x, E (e j) j)
    (fun _ _ => prod_nonneg (fun _ _ => hE _ _)) (mem_univ e)

theorem cycles (hE : Positive E) (k : Degree I) :
    0 < rho E k ↔ Packing E k.val := by
  rw [positive_iff hE]
  constructor
  · rintro ⟨m,hk,ht⟩
    obtain ⟨x,e,he⟩ := get_cycle hE ht
    exact ⟨active x,(active_card x).symm ▸ (show k.val ≤ m.val from hk),e,he⟩
  rintro ⟨S,hs,e,he⟩
  let m : Degree I := ⟨S.card,Nat.lt_succ_of_le (card_le_univ S)⟩
  let x : Face I m := (index m).symm ⟨S,rfl⟩
  refine ⟨m,hs,?_⟩
  have h : active x = S := congrArg Subtype.val ((index m).apply_symm_apply ⟨S,rfl⟩)
  have hp : 0 < perfect E S S := by
    rw [perfect_sum]
    exact (prod_pos (s:=univ) (f := fun j : S => E (e j) j) (fun j _ => he j)).trans_le
      (single_le_sum (f:=fun g : Equiv.Perm ↥S => ∏ j : S, E (g j) j)
        (fun _ _ => prod_nonneg (fun _ _ => hE _ _)) (mem_univ e))
  rw [Matrix.trace]
  refine lt_of_lt_of_le ?_ (single_le_sum (f:=fun i => Matrix.diag (compound E m) i)
    (fun i _ => compound_nn hE m i i) (mem_univ x))
  change 0 < allDegrees E x.val x.val
  rw [all_entry]
  change 0 < perfect E (active x) (active x)
  rwa [h]

end
end CompoundTrace
