import Conjectures.UlamLowTuple
import Conjectures.UlamMomentEqual

namespace Ulam.Low
open Finset Function PCF Moment
open scoped Classical
noncomputable section

variable {n k : ℕ} {S : Fin k → Side n} {u v w : Fin k → ℝ}

def same (i : Fin k) (x y : Tuple S) := (y i).val 1 = (x i).val 1

theorem same_prob (c : Caps S u v w) (i : Fin k) (x : Tuple S) :
    prob (fun y => same i x y) ≤ u i := by
  let P (j : Fin k) (y : ↥(S j)) := j = i → y.val 1 = (x i).val 1
  have a : prob (P i) ≤ u i := by
    simpa [P] using sub_prob (c.active i) (fun t => t 1 = (x i).val 1) (c.y i ((x i).val 1))
  have b (j) (_ : j ∈ univ.erase i) : prob (P j) ≤ 1 := by
    have _ := (c.active j).to_subtype
    exact prob_le_one _
  have d (y : Tuple S) (e : same i x y) (j) : P j (y j) := by
    intro eq
    subst j
    exact e
  simpa only [prod_const_one,mul_one] using
    prescribed (b:=fun _ => 1) i P d a b

theorem pair_prob (c : Caps S u v w) (i : Fin k) (x : Tuple S)
    (a : Fin 3) (ha : a = 0 ∨ a = 2) :
    prob (fun t : ↥(S i) => t.val 1 = (x i).val 1 ∧ t.val a = (x i).val a) ≤
      (n:ℝ)/(S i).card := by
  let h : Fin 3 := if a = 0 then 2 else 0
  let E (t : Fin 3 → Fin n) := t 1 = (x i).val 1 ∧ t a = (x i).val a
  have cover (j : Fin 3) : j = 1 ∨ j = a ∨ j = h := by
    rcases ha with rfl|rfl <;> fin_cases j <;> simp [h]
  have b : ((S i).filter E).card ≤ (univ : Finset (Fin n)).card := by
    apply card_le_card_of_injOn (fun t => t h) (fun _ _ => mem_univ _)
    intro f hf g hg e
    obtain ⟨r,s⟩ := (mem_filter.mp hf).2
    obtain ⟨p,q⟩ := (mem_filter.mp hg).2
    funext j
    rcases cover j with rfl|rfl|rfl
    · exact r.trans p.symm
    · exact s.trans q.symm
    exact e
  rw [card_univ,Fintype.card_fin] at b
  refine sub_prob (c.active i) E ?_
  rw [div_mul_cancel₀ _ (c.pos i).ne']
  exact_mod_cast b

theorem triple_prob (i : Fin k) (x : Tuple S) :
    prob (fun t : ↥(S i) => t.val 1 = (x i).val 1 ∧
      t.val 0 = (x i).val 0 ∧ t.val 2 = (x i).val 2) ≤ 1/(S i).card := by
  refine (prob_mono (F:=fun t => t = x i) ?_).trans ?_
  · intro t e
    apply Subtype.ext
    funext j
    fin_cases j
    · exact e.2.1
    · exact e.1
    exact e.2.2
  rw [prob_singleton,Fintype.card_coe,one_div]

end
end Ulam.Low
