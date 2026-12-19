import Std

/-!
# Sharp gap for Grundy value three in i-Mark: IMarkBase

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of IMarkBase.lean to Lean 4.35.
-/

namespace NHLocal

namespace IMark

abbrev GVal := BitVec 2

/-- Missing division options use 3 as a placeholder. With at most three real
options this leaves the least excluded value unchanged. -/
def mex (a b c : GVal) : GVal :=
  if a != 0 && b != 0 && c != 0 then 0
  else if a != 1 && b != 1 && c != 1 then 1
  else if a != 2 && b != 2 && c != 2 then 2
  else 3

/-- Sprague-Grundy function for subtract-one or exact division by two or three. -/
def value (n : Nat) : GVal :=
  if n = 0 then 0 else
    mex (value (n-1))
      (if n%2=0 then value (n/2) else 3)
      (if n%3=0 then value (n/3) else 3)
termination_by n
decreasing_by all_goals omega

set_option maxRecDepth 35000
set_option maxHeartbeats 12000000
/-- A move removes one token or makes one of the two legal exact divisions. -/
def Move (n m : Nat) : Prop :=
  0 < n ∧ (m=n-1 ∨ (n%2=0 ∧ m=n/2) ∨ (n%3=0 ∧ m=n/3))

private theorem mex_character (a b c i : GVal) (useB useC : Bool) :
    let g := mex a (if useB then b else 3) (if useC then c else 3)
    (g ≠ a ∧ (useB=true → g ≠ b) ∧ (useC=true → g ≠ c)) ∧
    (i < g → i=a ∨ (useB=true ∧ i=b) ∨ (useC=true ∧ i=c)) := by
  decide +revert

/-- Standard mex specification for the actual (unpadded) set of legal options. -/
theorem grundy_spec (n : Nat) :
    (∀ m, Move n m → value n ≠ value m) ∧
    (∀ i : GVal, i < value n → ∃ m, Move n m ∧ value m=i) := by
  by_cases h : n = 0
  · subst n
    have hz : value 0 = 0 := by rw [value.eq_def]; rfl
    simp [Move, hz]
  · have hn : 0 < n := by omega
    have H (i : GVal) := mex_character (value (n-1)) (value (n/2)) (value (n/3)) i
      (decide (n%2=0)) (decide (n%3=0))
    simp only [decide_eq_true_eq] at H
    have eq := value.eq_def n
    rw [ite_eq_right h] at eq
    constructor
    · intro m hm
      rw [eq]
      rcases hm.2 with rfl|⟨ha,rfl⟩|⟨ha,rfl⟩
      · exact (H 0).1.1
      · exact (H 0).1.2.1 ha
      · exact (H 0).1.2.2 ha
    · intro i hi
      rw [eq] at hi
      rcases (H i).2 hi with hh | ⟨hb,hh⟩ | ⟨hc,hh⟩
      · exact ⟨_,⟨hn,Or.inl rfl⟩,hh.symm⟩
      · exact ⟨_,⟨hn,Or.inr (Or.inl ⟨hb,rfl⟩)⟩,hh.symm⟩
      · exact ⟨_,⟨hn,Or.inr (Or.inr ⟨hc,rfl⟩)⟩,hh.symm⟩

end IMark

end NHLocal
