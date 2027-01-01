import HookAdvanceLabels

/-! # Descent on a nonrectangle -/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells

variable {a : Shape} {G : Finset ℕ}

private theorem box (shape : a.Pairwise (· ≥ ·)) :
    a.sum ≤ a.length * width a 0 := by
  rw [← cells_total]
  have h : (∑ i : Fin a.length, width a i.val) ≤ ∑ _ : Fin a.length, width a 0 :=
    sum_le_sum fun i _ => decreasing shape (Nat.zero_le i.val)
  simpa using h

private theorem descend (shape : a.Pairwise (· ≥ ·)) (pos : ∀ x ∈ a, 0 < x)
    (short : Unequal a) (orient : width a 0 ≤ a.length)
    (sem : Closed G) (non : G.Nonempty) (seven : 7 ≤ a.sum) (tail : Tail G a.sum)
    (bad : tally G a ≤ G.card) :
    ∃ b : Shape, b.sum < a.sum ∧ b.Pairwise (· ≥ ·) ∧ (∀ x ∈ b, 0 < x) ∧
      Unequal b ∧ 7 ≤ b.sum ∧ Tail G b.sum ∧ tally G b ≤ G.card := by
  have big : ∃ i ∈ G, a.sum < 2*i := by
    by_contra! h
    exact (strict shape pos short sem non seven h).not_ge bad
  have wide : 2 ≤ width a 0 := by
    obtain ⟨i,h,l⟩ := short
    omega
  have bound := box shape
  cases a with
  | nil => simp at seven
  | cons L b =>
    let N := L+b.length
    change 2 ≤ L at wide
    change L ≤ b.length+1 at orient
    have max := largest_gap shape pos wide (wide.trans orient)
      (N := N) (by change N+1 = L+(b.length+1); omega) sem tail bad
    obtain ⟨i,hi,l⟩ := big
    have m := max i hi
    change L+b.sum ≤ (b.length+1)*L at bound
    rw [List.sum_cons] at l m max ⊢
    have tall : 3 ≤ b.length := by
      by_contra! small
      have := Nat.mul_le_mul_right L (show b.length+1 ≤ 3 by omega)
      omega
    have tailB (j) (hj : j ∈ G) : j+4 ≤ b.sum := by
      have := max j hj
      omega
    have p := (List.pairwise_cons.mp shape).2
    have q : ∀ x ∈ b, 0 < x := fun _ h => pos _ (List.mem_cons_of_mem _ h)
    have same : width b 0 = L := by
      have le : width b 0 ≤ L := decreasing shape (show 0 ≤ 1 by decide)
      by_contra ne
      have zero : height b (L-1) = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro h
        have := (cell_iff p 0 (L-1)).mp h
        omega
      have c := clear sem (fun j hj => (tailB j hj).trans' (by omega : j ≤ j+4))
        le_rfl p bad (L-1) (by omega)
      rw [topLength,zero,show L-(L-1)+0 = 1 by omega] at c
      exact c (contains_one sem hi)
    have smaller : Unequal b := by
      obtain ⟨j,hj,lt⟩ := short
      cases j with
      | zero => exact (lt_irrefl _ lt).elim
      | succ j =>
        refine ⟨j,hj,?_⟩
        rw [same]
        exact lt
    rw [suffix] at bad
    exact ⟨b,by omega,p,q,smaller,by omega,fun j hj => by have := tailB j hj; omega,by omega⟩

theorem sharp_strict {a : Shape} (shape : a.Pairwise (· ≥ ·)) (pos : ∀ x ∈ a, 0 < x)
    (u : Unequal a) (sem : Closed G) (non : G.Nonempty)
    (seven : 7 ≤ a.sum) (tail : Tail G a.sum) : G.card < tally G a := by
  by_contra! bad
  have step : ∃ b : Shape, b.sum < a.sum ∧ b.Pairwise (· ≥ ·) ∧ (∀ x ∈ b, 0 < x) ∧
      Unequal b ∧ 7 ≤ b.sum ∧ Tail G b.sum ∧ tally G b ≤ G.card := by
    rcases le_total (width a 0) a.length with h|h
    · exact descend shape pos u h sem non seven tail bad
    have eq := transpose_size shape pos
    have k := descend (order shape) (flip_pos shape) (flip_shorter shape u pos)
      (by rwa [other shape,first_col pos,across]) sem non (by rwa [eq])
      (by rwa [eq]) (by rwa [transpose_tally shape pos])
    rwa [eq] at k
  obtain ⟨b,l,p,q,s,j,k,w⟩ := step
  exact (sharp_strict p q s sem non j k).not_ge w
termination_by a.sum

end HookAudit.Gaps
