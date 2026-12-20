import Conjectures.UlamLowHeavy

/-! Choose a low-degree middle vertex in the exceptional host, and a low-codegree outside pair in every other host. -/

namespace Ulam.Low
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Many UnavoidablePartite UnavoidableBranching
variable {n m k : ℕ} {i j : Fin k} {A : System (Fin n)}
  {S : Side n} {x y z : Fin n} {u v w : ℝ}


theorem inner (tr : Triple A)
    (many : m ≤ 2*(A.filter fun e => ∃ x ∈ e, (Ulam.degree A x:ℝ) ≤ u).card) :
    ∃ S : Side n, m ≤ 200*S.card ∧ Partite S ∧ (∀ f ∈ S, edge f ∈ A) ∧
      ∀ f ∈ S, (Ulam.degree A (f 1):ℝ) ≤ u := by
  let R := A.filter fun e => ∃ x ∈ e, (Ulam.degree A x:ℝ) ≤ u
  have rt : Triple R := fun e he => tr e (mem_filter.mp he).1
  have get (e) (he : e ∈ R) :
      ∃ f : Fin 3 → Fin n, edge f = e ∧ (Ulam.degree A (f 1):ℝ) ≤ u := by
    obtain ⟨_,y,ye,low⟩ := mem_filter.mp he
    obtain ⟨x,z,_,eq⟩ := card_eq_two.mp (show (e.erase y).card = 2 by
      rw [card_erase_of_mem ye,rt e he])
    refine ⟨![x,y,z],?_,low⟩
    rw [arr,insert_comm,← eq,insert_erase ye]
  obtain ⟨S,cnt,part,ok⟩ := roles rt (fun f => (Ulam.degree A (f 1):ℝ) ≤ u) get
  refine ⟨S,?_,part,fun f hf => (mem_filter.mp (ok f hf).1).1,fun f hf => (ok f hf).2⟩
  change m ≤ 2*R.card at many
  omega

theorem other (tr : Triple A) (hn : 1 < (n:ℝ))
    (cap : ∀ x, (Ulam.degree A x:ℝ) ≤ outer k n m) (big : m ≤ 2*A.card)
    (loss : n*(neighbours k n m)^2 ≤ (m:ℝ)/4) :
    ∃ S : Side n, m ≤ 200*S.card ∧ Partite S ∧ (∀ f ∈ S, edge f ∈ A) ∧
      ∀ f ∈ S, (codegree A {f 0,f 2}:ℝ) ≤ (n:ℝ)^(1-a k) := by
  let u := (n:ℝ)^(1-a k)
  let R := A.filter (selectable A u)
  have rt : Triple R := fun e he => tr e (mem_filter.mp he).1
  obtain ⟨S,cnt,part,ok⟩ := roles rt
    (fun f => (codegree A {f 0,f 2}:ℝ) ≤ u) (fun _ he => (mem_filter.mp he).2)
  refine ⟨S,?_,part,fun f hf => (mem_filter.mp (ok f hf).1).1,fun f hf => (ok f hf).2⟩
  have estimate := (failure_bound tr (partner_count tr hn cap)).trans loss
  have bound : 4*(A.filter fun e => ¬selectable A u e).card ≤ m := by
    have h := (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp estimate
    rw [mul_comm] at h
    exact_mod_cast h
  have sum := card_filter_add_card_filter_not (s:=A) (selectable A u)
  change R.card + (A.filter fun e => ¬selectable A u e).card = _ at sum
  omega

end
end Ulam.Low
