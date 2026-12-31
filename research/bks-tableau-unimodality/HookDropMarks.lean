import HookAdvanceEdge

/-! # Reading individual hook multiplicities from the two boundary configurations -/

namespace HookAudit.Drops
open Finset Gaps Sporadic Formula

variable {a : Shape} {P H : Finset ℕ} {N n : ℕ}

private theorem erase_one (S : Finset ℕ) (k : ℕ) :
    (S.erase k).card + (if k ∈ S then 1 else 0) = S.card := by
  by_cases h : k ∈ S
  · rw [ite_eq_left h,card_erase_add_one h]
  rw [ite_eq_right h,erase_eq_of_notMem h,add_zero]

private theorem recorded (r : Frame P H N n) (k : ℕ) :
    markTotal {k} P H N + (if N-k ∈ H then 1 else 0) +
      (if k ∈ P then 1 else 0) + (if k = N then 1 else 0) =
        interiorMarks {k} P H + N := by
  have e : (H.filter fun b => N-b ∉ ({k} : Finset ℕ)) = H.erase (N-k) := by
    ext b
    rw [mem_filter,mem_erase,mem_singleton]
    by_cases h : b ∈ H
    · have := r.vac b h
      have invol : N-b = k ↔ b = N-k := by omega
      simp [h,invol]
    simp [h]
  have f : (P.filter fun p => p ∉ ({k} : Finset ℕ)) = P.erase k := by
    ext p
    rw [mem_filter,mem_erase,mem_singleton,and_comm]
  have := erase_one H (N-k)
  have := erase_one P k
  have := r.dim
  rw [markTotal,e,f]
  simp only [mem_singleton]
  by_cases ex : k = N
  · rw [ite_eq_left ex.symm,ite_eq_left ex]
    omega
  rw [ite_eq_right (Ne.symm ex),ite_eq_right ex]
  omega

private theorem hole (r : Frame P H N n) (i : ℕ) :
    i ∈ H ↔ 0 < i ∧ i < N ∧ i ∉ P := by
  refine ⟨fun h => ⟨(r.vac i h).1,(r.vac i h).2,fun p => disjoint_left.mp r.apart p h⟩,?_⟩
  rintro ⟨l,h,p⟩
  have m : i ∈ P ∪ H := by rw [r.positions,mem_Ioo]; exact ⟨l,h⟩
  exact (mem_union.mp m).resolve_left p

private theorem empty (r : Frame P H N n) (e : n = N) (k : ℕ) :
    interiorMarks {k} P H = 0 := by
  have side := r.hook_shape e
  apply sum_eq_zero
  intro p hp
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro b hb
  obtain ⟨m,l,_⟩ := mem_filter.mp hb
  rw [side,mem_Icc] at hp
  rw [hole r,side,mem_Icc] at m
  omega

private theorem single (r : Frame P H N n) (e : n = N+1) (k : ℕ) :
    interiorMarks {k} P H = if k = 1 then 0 else 1 := by
  have side (x : ℕ) : x ∈ P ↔ x = P.card+1 ∨ (1 ≤ x ∧ x < P.card) := by
    calc
      _ ↔ x ∈ insert (P.card+1) (Ico 1 P.card) :=
        iff_of_eq (congrArg (fun X => x ∈ X) (r.second_shape e))
      _ ↔ _ := by rw [mem_insert,mem_Ico]
  have last : P.card+1 ∈ P := by rw [side]; exact Or.inl rfl
  have only {p b : ℕ} (m : p ∈ P) (g : b ∈ marks {k} H p) :
      p = P.card+1 ∧ b = P.card ∧ k ≠ 1 := by
    obtain ⟨t,l,h⟩ := mem_filter.mp g
    rw [mem_singleton] at h
    rw [side] at m
    rw [hole r,side] at t
    omega
  rw [interiorMarks,sum_eq_single_of_mem _ last]
  · split
    · apply card_eq_zero.mpr
      exact eq_empty_of_forall_notMem fun b g => (only last g).2.2 (by assumption)
    apply card_eq_one.mpr
    refine ⟨P.card,?_⟩
    ext b
    rw [mem_singleton]
    refine ⟨fun g => (only last g).2.1,?_⟩
    rintro rfl
    have := r.tall
    have := r.dim
    rw [marks,mem_filter,hole r,side,mem_singleton]
    omega
  intro p hp ne
  apply card_eq_zero.mpr
  exact eq_empty_of_forall_notMem fun b g => ne (only hp g).1

theorem hook_count (r : Frame P H N n) (e : n = N) (k : ℕ)
    (sum : tally {k} a + markTotal {k} P H N = n) :
    tally {k} a = (if 0 < k ∧ k ≤ H.card then 1 else 0) +
      (if 0 < k ∧ k ≤ P.card then 1 else 0) + (if k = N then 1 else 0) := by
  have t := recorded r k
  have dim := r.dim
  have s (x : ℕ) : x ∈ P ↔ 1 ≤ x ∧ x ≤ P.card := by
    exact (iff_of_eq (congrArg (fun X => x ∈ X) (r.hook_shape e))).trans mem_Icc
  have h : N-k ∈ H ↔ 0 < k ∧ k ≤ H.card := by rw [hole r,s]; omega
  have p : k ∈ P ↔ 0 < k ∧ k ≤ P.card := by rw [s]; omega
  simp only [empty r e,h,p] at t
  omega

theorem pair_count (r : Frame P H N n) (e : n = N+1) (k : ℕ)
    (sum : tally {k} a + markTotal {k} P H N = n) :
    tally {k} a =
      ((if 0 < k ∧ k ≤ H.card-1 then 1 else 0) + if k = H.card+1 then 1 else 0) +
      ((if 0 < k ∧ k ≤ P.card-1 then 1 else 0) + if k = P.card+1 then 1 else 0) +
      ((if k = 1 then 1 else 0) + if k = N then 1 else 0) := by
  have t := recorded r k
  have dim := r.dim
  have tall := r.tall
  have long := r.long
  have s (x : ℕ) : x ∈ P ↔ x = P.card+1 ∨ (1 ≤ x ∧ x < P.card) := by
    exact (iff_of_eq (congrArg (fun X => x ∈ X) (r.second_shape e))).trans
      (by rw [mem_insert,mem_Ico])
  have h : (if N-k ∈ H then 1 else 0) = (if 0 < k ∧ k ≤ H.card-1 then 1 else 0) +
      (if k = H.card+1 then 1 else 0) := by
    simp only [hole r,s]
    split_ifs <;> omega
  have p : (if k ∈ P then 1 else 0) = (if 0 < k ∧ k ≤ P.card-1 then 1 else 0) +
      (if k = P.card+1 then 1 else 0) := by
    simp only [s]
    split_ifs <;> omega
  rw [h,p,single r e] at t
  by_cases one : k = 1 <;> simp only [one,ite_true,ite_false] at t sum ⊢ <;> omega

end HookAudit.Drops
