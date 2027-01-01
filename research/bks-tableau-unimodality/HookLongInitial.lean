import HookQuadratic

/-!
# Moving coefficients at small indices forward by twos and threes
-/

namespace HookAudit.Long
open Finset Forms Formula

variable {m n k : ℕ} {a : Seq} {ds : List ℕ}

theorem undo (pos : ∀ d ∈ ds, 0 < d) (good : ∀ j ≤ k, 0 ≤ factors ds a j) :
    ∀ j ≤ k, 0 ≤ a j := by
  induction ds generalizing a with
  | nil => exact good
  | cons d ds ih =>
    have pd := pos d List.mem_cons_self
    have step := ih (a := diff d a) (fun x h => pos _ (List.mem_cons_of_mem _ h)) good
    intro j
    induction j using Nat.strong_induction_on with
    | h j ind =>
      intro le
      have x := step j le
      rw [diff] at x
      split at x
      · have := ind (j-d) (by omega) (by omega)
        omega
      omega

theorem far_factors (outside : ∀ d ∈ ds, k < d) : factors ds a k = a k := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih =>
    rw [factors,ih (fun x h => outside _ (List.mem_cons_of_mem _ h)),diff,
      ite_eq_right (not_le.mpr (outside d List.mem_cons_self)),sub_zero]

theorem initial_move (wide : 40*m ≤ n) (size : 3 ≤ m)
    (prod : factors (second m 0) a = factors ((numbers n).drop (n-2*m)) HookAudit.start)
    {j u : ℕ} (lo : j+2 ≤ u) (hi : u ≤ n/2) : a j ≤ a u := by
  have pd : ∀ d ∈ second m 0, 0 < d :=
    fun _ h => numbers_pos _ _ (List.erase_subset (List.erase_subset h))
  have good (t) (low : t ≤ n/2) : 0 ≤ factors (second m 0) a t := by
    rw [prod,far_factors (fun d h => lt_of_le_of_lt (by omega : t ≤ n-2*m)
      (above_cut n (n-2*m) d h))]
    unfold HookAudit.start
    split <;> omega
  have step (d : ℕ) (sm : 2 ≤ d) (le : d ≤ 3) (v : ℕ) (w : v+d ≤ n/2) :
      a v ≤ a (v+d) := by
    have mem : d ∈ second m 0 := by
      rw [second,List.mem_erase_of_ne (by omega : d ≠ 1),List.mem_erase_of_ne (by omega : d ≠ 0)]
      exact number_mem.mpr ⟨by omega,by omega⟩
    have h : ∀ t ≤ n/2, 0 ≤ factors ((second m 0).erase d) (diff d a) t := by
      intro t ht
      have e := good t ht
      rwa [factors_perm (List.perm_cons_erase mem),factors] at e
    have z := undo (fun j m => pd _ (List.erase_subset m)) h _ w
    rw [diff,ite_eq_left (by omega : d ≤ v+d),Nat.add_sub_cancel] at z
    exact sub_nonneg.mp z
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases near : u ≤ j+3
    · simpa [show j+(u-j) = u by omega] using
        step (u-j) (by omega) (by omega) j (by omega)
    have z := step 2 (by decide) (by decide) (u-2) (by omega)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ u)] at z
    exact (ih (u-2) (by omega) (by omega) (by omega)).trans z

end HookAudit.Long
