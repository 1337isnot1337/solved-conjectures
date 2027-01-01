import HookPathProfiles

/-! # Locating a cut and recording the exceptional degree on two lines -/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells

variable {t : Shape} {a p : ℕ}

theorem drop_cons (h : a < t.length) : t.drop a = width t a :: t.drop (a+1) := by
  induction t generalizing a with
  | nil => simp at h
  | cons x t ih =>
    cases a with
    | zero => rfl
    | succ a =>
      have b : a < t.length := by simpa using h
      simpa [width] using ih b

theorem drop_le (t : Shape) (G : Finset ℕ) (a : ℕ) : tally G (t.drop a) ≤ tally G t := by
  simpa using below G (t.take a) (t.drop a)

theorem cut_exists (hp : 1 ≤ p) (large : p ≤ (t.drop 1).sum) :
    ∃ a, 1 ≤ a ∧ p ≤ (t.drop a).sum ∧ (t.drop (a+1)).sum < p := by
  have ex : ∃ a, (t.drop (a+1)).sum < p := by
    exact ⟨t.length,by simp [List.drop_eq_nil_of_le (Nat.le_succ _)]; omega⟩
  let a := Nat.find ex
  have h : (t.drop (a+1)).sum < p := Nat.find_spec ex
  have pos : 1 ≤ a := by
    by_contra! no
    rw [show a = 0 by omega,Nat.zero_add] at h
    omega
  have v := Nat.find_min ex (show a-1 < a by omega)
  rw [Nat.sub_add_cancel pos] at v
  exact ⟨a,pos,not_lt.mp v,h⟩

def lineDebt (t : Shape) := if t.length = 2 then width t 0 - width t 1 + 1 else 0

def debt (t : Shape) := max (lineDebt t) (lineDebt (transpose t))

private theorem not_one (unequal : Unequal t) : lineDebt t ≠ 1 := by
  unfold lineDebt
  split
  next count =>
    obtain ⟨i,pos,low⟩ := unequal
    have b : i < t.length := by
      by_contra! no
      simp [width,List.getElem?_eq_none no] at pos
    have e : i = 1 := by
      by_contra! no
      rw [show i = 0 by omega] at low
      omega
    subst i
    omega
  omega

theorem debt_not_one (shape : t.Pairwise (· ≥ ·)) (pos : ∀ x ∈ t, 0 < x)
    (unequal : Unequal t) : debt t ≠ 1 := by
  have l := not_one unequal
  have r := not_one (flip_shorter shape unequal pos)
  unfold debt
  omega

theorem debt_transpose (shape : t.Pairwise (· ≥ ·)) (pos : ∀ x ∈ t, 0 < x) :
    debt (transpose t) = debt t := by
  rw [debt,debt,transpose_back shape pos,max_comm]

theorem debt_two {b c : ℕ} (big : 3 ≤ c) : debt [c,b] = c-b+1 := by
  have e : width [c,b] 0 = c := rfl
  have ff : width [c,b] 1 = b := rfl
  simp [debt,lineDebt,across,e,ff,show c ≠ 2 by omega]

end HookAudit.Gaps
