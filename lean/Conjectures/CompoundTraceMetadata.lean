import Conjectures.CompoundTraceBinarySetup

/-! Include the final traversal of the schedule counters in the work
bound. Input fields carry their binary widths and matrix indices are
available in order. -/

namespace CompoundTrace.RandomTape.Binary

private theorem sum_widths {r : Field → ℕ} {L : ℕ} (h : ∀ i, r i ≤ L) (xs : List Formula) :
    (((xs.map (Formula.run r)).map (fun x => x.bits.length)).map (· + 1)).sum ≤
      (Formula.sumCost xs).eval L := by
  induction xs with
  | nil => simp [Formula.sumCost]
  | cons x xs ih =>
    have := (Formula.run_bound h x).1
    simp only [List.map_cons,List.sum_cons,Formula.sumCost,Polynomial.eval_add,Polynomial.eval_ofNat]
    omega

variable {I : Type} [Fintype I] (Q : I → I → ℚ) (ε δ : ℚ) (k : Degree I)

def traversal (A d : ℕ) :=
  ((dimensionsOf Q ε δ k A d).widths.map (· + 1)).sum

theorem traversal_bound (he : 0 < ε) (hd : 0 < δ) (A d : ℕ) :
    traversal Q ε δ k A d ≤ (setupPoly A d).eval (inputSize Q ε δ) := by
  obtain ⟨hx,hn,hb,ht,_⟩ := major_bounds Q ε δ he
  obtain ⟨ha,hc,_⟩ := prepare_spec (Fintype.card I) he hd
  let y := major (inputSize Q ε δ)
  have hk : k.val ≤ y := (Nat.le_of_lt_succ k.isLt).trans hn
  have hm : ⌈1/δ⌉₊.size ≤ y := (by unfold inputSize parameter; omega :
    ⌈1/δ⌉₊.size ≤ inputSize Q ε δ).trans hx
  have hr : ∀ i, environment (Fintype.card I) (digits Q) k.val
      (prepare (Fintype.card I) ε δ) i ≤ y := by
    intro i
    cases i <;> simp only [environment,ha,hc] <;> assumption
  rw [setup_eval]
  exact (sum_widths hr (Formula.programs A d)).trans
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

end CompoundTrace.RandomTape.Binary
