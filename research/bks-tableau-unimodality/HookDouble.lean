import HookSuffix

/-!
# Equality with two longest rows

If the top row has no gap hook, two belongs to the semigroup.
Only the small odd gaps 1, 3, 5 and 7 are needed.
-/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells

variable {G : Finset ℕ} {P L : ℕ} {t : Shape}

private theorem odd_gaps (sem : Closed G) (two : 2 ∉ G) (mem : P ∈ G) :
    P%2 = 1 ∧ ∀ x ≤ P, x%2 = 1 → x ∈ G := by
  have even (n : ℕ) : 2*n ∉ G := by
    induction n with
    | zero => simpa using sem.zero
    | succ n ih =>
      rw [Nat.mul_succ]
      exact sem.add _ ih 2 two
  have p : P%2 = 1 := by
    by_contra h
    exact even (P/2) (by rwa [show 2*(P/2) = P by omega])
  refine ⟨p,?_⟩
  intro x le e
  by_contra no
  have h := sem.add x no _ (even ((P-x)/2))
  rw [show x + 2*((P-x)/2) = P by omega] at h
  exact h mem

private theorem triple (t : Shape) :
    width t 0 + width t 1 + width t 2 ≤ t.sum := by
  rcases t with _ | ⟨x,_ | ⟨y,_ | ⟨z,t⟩⟩⟩ <;> simp [width]
  omega

theorem double (shape : (L::t).Pairwise (· ≥ ·)) (non : 0 < t.sum)
    (shorter : ∀ x ∈ t, x < L) (orientation : t.length+2 ≤ L)
    (sem : Closed G) (mem : P ∈ G) (bound : ∀ x ∈ G, x ≤ P)
    (small : t.sum < P) (large : 2*P ≤ L+(L+t.sum)) :
    G.card < tally G (L::L::t) := by
  by_contra! bad
  have top (j : ℕ) (lo : 0 < j) (le : j ≤ L) : j+1+height t (L-j) ∉ G := by
    have h := clear sem bound (by rw [List.sum_cons]; omega : P ≤ (L::t).sum) shape bad
      (L-j) (by omega)
    rwa [topLength,rise,ite_eq_left (by omega : L-j < L),
      show L-(L-j) = j by omega,← Nat.add_assoc] at h
  have two := top 1 (by decide) (by omega)
  rw [height_zero _ _ (fun u h => Nat.le_sub_one_of_lt (shorter _ h)),Nat.add_zero] at two
  have odds := odd_gaps sem two mem
  have gt : 0 < t.length := List.length_pos_of_ne_nil fun h => by simp [h] at non
  have g₃ := odds.2 3 (by omega) rfl
  have leg₁ : 1 ≤ height t (L-2) := by
    have z := top 2 (by decide) (by omega)
    by_contra! h
    rw [show height t (L-2) = 0 by omega] at z
    exact z g₃
  have t₀ := at_height (List.pairwise_cons.mp shape).2 (show 0 < height t (L-2) from leg₁)
  have fit := triple t
  by_cases firstCase : P ≤ 3
  · obtain rfl : P = 3 := by omega
    obtain rfl : L = 3 := by omega
    obtain rfl : t = [2] := by
      rcases t with _ | ⟨x,_ | ⟨y,t⟩⟩ <;>
        simp [width] at orientation small gt t₀ ⊢
      omega
    have one := contains_one sem mem
    have e : G = {1,3} := by
      ext x
      simp only [mem_insert,mem_singleton]
      constructor
      · intro h
        have := bound _ h
        have := (odd_gaps sem two h).1
        omega
      rintro (rfl|rfl) <;> assumption
    subst G
    exact (by decide +kernel : ({1,3} : Finset ℕ).card < tally {1,3} [3,3,2]).not_ge bad
  have g₅ := odds.2 5 (by omega) rfl
  have leg₂ : 2 ≤ height t (L-3) := by
    have z := top 3 (by decide) (by omega)
    have step := heights_down t (show L-3 ≤ L-2 by omega)
    by_contra! h
    rw [show height t (L-3) = 1 by omega] at z
    exact z g₅
  have t₁ := at_height (List.pairwise_cons.mp shape).2 (show 1 < height t (L-3) from leg₂)
  have l₂ := height_le t (L-3)
  have g₇ := odds.2 7 (by omega) rfl
  have leg₃ : 3 ≤ height t (L-4) := by
    have z := top 4 (by decide) (by omega)
    have step := heights_down t (show L-4 ≤ L-3 by omega)
    by_contra! h
    rw [show height t (L-4) = 2 by omega] at z
    exact z g₇
  have t₂ := at_height (List.pairwise_cons.mp shape).2 (show 2 < height t (L-4) from leg₃)
  have l₃ := height_le t (L-4)
  omega

end HookAudit.Gaps
