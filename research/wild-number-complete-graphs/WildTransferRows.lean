import WildTransferFee

/-! # Prices for the old matchings

With at most one double, charge one unit for an unused colour.
With two doubles, use the published slot prices. The corresponding
kernel checks exclude every underpriced assignment missing score 46.
-/

namespace WildFour.Factorization.Rooted.Transfer
open Finset WildExtensions

def mode (d : ℕ) : Option ℕ := if d ≤ 1 then some d else none

def target (d : ℕ) (r : Row) : ℕ := if d ≤ 1 then 1 else r.target

def cost (d : ℕ) (r : Row) (es : List ℕ) : ℕ :=
  if d ≤ 1 then d - blanks es else price r es + (d - blanks es) * r.unused

def budget (d : ℕ) (r : Row) : ℕ :=
  if d ≤ 1 then 4 * d else (r.fees.map (·.2.2)).sum + 4 * d * r.unused

private theorem checked {r : Row} (h : r ∈ rows) : check r = true := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact price1
  · exact price2
  · exact price3
  · exact price4
  · exact price5
  · exact price6
  · exact price7
  · exact price8
  · exact price9
  · exact price10
  · exact price11

variable {d : ℕ} {r : Row}

theorem verified (std : Standard d r) : noViolation r (mode d) = true := by
  rcases std with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,h⟩
  · exact noDouble
  · exact rootDouble
  · exact otherDouble
  exact (Bool.and_eq_true _ _ |>.mp (checked h)).2

theorem nonblank (std : Standard d r) : ∀ f ∈ r.fees, f.2.1 ≠ 0 := by
  rcases std with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,h⟩
  · simp [thin]
  · simp [thin]
  · simp [thin]
  have test := checked h
  simp only [check, Bool.and_eq_true, List.all_eq_true] at test
  exact fun f hf => bne_iff_ne.mp (test.1.2 f hf).1.2

theorem cheap_of_lt (std : Standard d r) {es : List ℕ}
    (few : blanks es ≤ d) (lt : cost d r es < target d r) : Cheap r (mode d) es := by
  by_cases h : d ≤ 1
  · simp only [mode, cost, target, ite_eq_left h, Cheap] at lt ⊢
    omega
  obtain ⟨rfl,hr⟩ : d = 2 ∧ r ∈ rows := by rcases std with h|h|h <;> first | exact h | omega
  have test := checked hr
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at test
  exact ⟨few, test.1.1.1.2, lt⟩

theorem target_pos (std : Standard d r) : 0 < target d r := by
  rcases std with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,h⟩
  · decide
  · decide
  · decide
  have test := checked h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at test
  exact test.1.1.1.1

/-- The exceptional nested row pays three units per good extension.
Every other row can use the ordinary two-unit charge. -/
theorem table (std : Standard d r) :
    ∃ w : ℕ, (w = 2 ∨ (w = 3 ∧ d = 2 ∧ r = row5)) ∧
      upper d r ≤ (10 - 2*d - budget d r / target d r) * w := by
  rcases std with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,h⟩
  · exact ⟨2, Or.inl rfl, by decide +kernel⟩
  · exact ⟨2, Or.inl rfl, by decide +kernel⟩
  · exact ⟨2, Or.inl rfl, by decide +kernel⟩
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact ⟨3, Or.inr ⟨rfl,rfl,rfl⟩, by decide +kernel⟩
    | exact ⟨2, Or.inl rfl, by decide +kernel⟩

end WildFour.Factorization.Rooted.Transfer
