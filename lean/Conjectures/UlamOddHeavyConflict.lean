import Conjectures.UlamOddHeavyDefs

namespace Ulam.Odd.Align.Heavy
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d K n j : ℕ} {C t z N : ℝ}

variable {V Ω : Type} [DecidableEq V] {R Q F : System V}
    {P : Batch V} {l : Finset V → Finset V} {b : Ω → Finset V}
    {p : Finset V × Finset V} {L : ℝ}

variable [Fintype V] [Nonempty V]

theorem map_fail (r : Uniform (d+1) R) (h : Labels d R l L)
    (hi : j ≤ d) (size : ∀ i, (b i).card = j)
    (a : Prepared Q P d j) (hp : p ∈ P) (g : Finset V → Ω) :
    prob (fun f => hit R (b (g p.1)) p.2 f ∧ ¬GoodMap R l P b p g f) ≤
      ((p.2.card*(support P).card/(Fintype.card V:ℝ)) + P.card*(L^2/Fintype.card V)) *
        prob (hit R (b (g p.1)) p.2) := by
  let E := hit R (b (g p.1)) p.2
  let D (f : V → V) := E f ∧ ¬CleanAt (support P) p.2 f
  let A (q : Finset V × Finset V) (f : V → V) := q.2 ≠ p.2 ∧ E f ∧
    conflict R l (b (g p.1)) p.2 (b (g q.1)) q.2 f
  have cover (f) (v : E f ∧ ¬ GoodMap R l P b p g f) :
      D f ∨ ∃ q ∈ P, A q f := by
    obtain ⟨m,w⟩ := v
    by_cases e : CleanAt (support P) p.2 f
    · unfold GoodMap at w
      have k := (not_and.mp w) e
      push Not at k
      obtain ⟨q,hq,ne,c⟩ := k
      exact Or.inr ⟨q,hq,ne,m,c⟩
    exact Or.inl ⟨m,e⟩
  have sz (q) (hq : q ∈ P) : (b (g q.1)).card + q.2.card = d+1 := by
    rw [size,(a.sizes _ hq).2]
    omega
  refine (prob_mono cover).trans ((prob_or _ _).trans ?_)
  rw [add_mul]
  refine add_le_add (unique_bound r (sz _ hp) _) ((prob_exists _ A).trans ?_)
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro q hq
  by_cases ne : q.2 ≠ p.2
  · have nonsub : ¬ q.2 ⊆ p.2 := fun sub => ne (eq_of_subset_of_card_le sub (by
      rw [(a.sizes _ hp).2,(a.sizes _ hq).2]))
    obtain ⟨x,hx,out⟩ := not_subset.mp nonsub
    refine (prob_mono (E:=A q) (F:=fun f => E f ∧
      conflict R l (b (g p.1)) p.2 (b (g q.1)) q.2 f) (fun _ v => v.2)).trans ?_
    exact conflict_bound r h (sz _ hq) out hx
  have z : prob (A q) = 0 := by simp [A,ne,prob,avg_const]
  rw [z]
  exact mul_nonneg (by positivity) (prob_nonneg _)

end
end Ulam.Odd.Align.Heavy
