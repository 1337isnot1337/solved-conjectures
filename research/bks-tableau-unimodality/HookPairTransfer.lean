import HookListTransfer

/-! # The two-copy criterion for tableau major indices -/

namespace HookAudit.Forms
open Finset Formula Rows Gaps Sporadic Cells

def second (p d : ℕ) := ((numbers p).erase d).erase 1

theorem number_mem {p x : ℕ} : x ∈ numbers p ↔ 1 ≤ x ∧ x ≤ p := by
  simp only [numbers,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,h,rfl⟩
    omega
  rintro ⟨a,b⟩
  exact ⟨x-1,by omega,by omega⟩

theorem number_set (G : Finset ℕ) (p : ℕ) : hits G (numbers p) ≤ G.card := by
  have nd : (numbers p).Nodup :=
    List.nodup_range.map (show Function.Injective (fun i : ℕ => i+1) from
      fun _ _ h => Nat.add_right_cancel h)
  rw [hits,← List.toFinset_card_of_nodup (nd.filter _)]
  exact card_le_card fun x m => of_decide_eq_true
    (List.mem_filter.mp (List.mem_toFinset.mp m)).2

theorem pair_bound {G : Finset ℕ} {p d : ℕ}
    (sem : Closed G) (bound : ∀ j ∈ G, j ≤ p) (hp : 1 ≤ p) (hd : d ≠ 1) :
    hits G (numbers p ++ 1 :: second p d) + (if d ∈ G then 1 else 0) ≤ 2 * G.card := by
  have one : 1 ∈ (numbers p).erase d :=
    (List.mem_erase_of_ne (Ne.symm hd)).mpr (number_mem.mpr ⟨le_rfl,hp⟩)
  have eq : hits G (1 :: second p d) = hits G ((numbers p).erase d) :=
    ((List.perm_cons_erase one).filter (fun i => decide (i ∈ G))).length_eq.symm
  rw [hits_append,eq]
  have h := number_set G p
  by_cases m : d ∈ G
  · have pos : 1 ≤ d := Nat.pos_of_ne_zero fun e => sem.zero (e ▸ m)
    have mem : d ∈ numbers p := number_mem.mpr ⟨pos,bound _ m⟩
    have e : hits G (numbers p) = 1 + hits G ((numbers p).erase d) := by
      have t := ((List.perm_cons_erase mem).filter (fun i => decide (i ∈ G))).length_eq
      simpa [hits,m,add_comm] using t
    rw [ite_eq_left m]
    omega
  have t : hits G ((numbers p).erase d) ≤ G.card := by
    have nd : (numbers p).Nodup :=
      List.nodup_range.map (show Function.Injective (fun i : ℕ => i+1) from
        fun _ _ a => Nat.add_right_cancel a)
    rw [hits,← List.toFinset_card_of_nodup ((nd.erase d).filter _)]
    exact card_le_card fun x a => of_decide_eq_true
      (List.mem_filter.mp (List.mem_toFinset.mp a)).2
  rw [ite_eq_right m]
  omega

theorem number_split {p n : ℕ} (l : p ≤ n) :
    numbers n = numbers p ++ (numbers n).drop p := by
  have cut' : (numbers n).take p = numbers p := by
    induction n,l using Nat.le_induction with
    | base => simp [numbers]
    | succ n hn ih =>
      have e : numbers (n+1) = numbers n ++ [n+1] := by simp [numbers,List.range_succ]
      rw [e,List.take_append_of_le_length (by simpa [numbers]),ih]
  exact (congrArg (fun v => v ++ (numbers n).drop p) cut'.symm).trans
    (List.take_append_drop _ _ ) |>.symm

/-- The gap count and the remaining one-variable comparison product
suffice. Take d = 0 when no second degree is removed. -/
theorem pair_transfer {a : Shape} (shape : a.Pairwise (· ≥ ·))
    {p k d : ℕ} (hp : 1 ≤ p) (le : p ≤ a.sum) (hd : d ≠ 1) {A : Seq}
    (gap : ∀ G : Finset ℕ, Closed G → (∀ j ∈ G, j ≤ p) →
      2 * G.card ≤ tally G a + (if d ∈ G then 1 else 0))
    (product : factors (second p d) A = factors ((numbers a.sum).drop p) HookAudit.start)
    (sign : ∀ j ≤ k, 0 ≤ A j) :
    ∀ j, 1 ≤ j → j ≤ k →
      distribution (diagram a) (shift a + (j-1)) ≤ distribution (diagram a) (shift a + j) := by
  refine transfer shape (p := p) (number_split le) ?_ ?_ product sign
  · intro j m
    rcases List.mem_append.mp m with h|h
    · exact (number_mem.mp h).2
    rcases List.mem_cons.mp h with rfl|h
    · exact hp
    exact (number_mem.mp (List.erase_subset (List.erase_subset h))).2
  intro G sem bound
  have u := pair_bound sem bound hp hd
  have v := gap G sem bound
  omega

end HookAudit.Forms
