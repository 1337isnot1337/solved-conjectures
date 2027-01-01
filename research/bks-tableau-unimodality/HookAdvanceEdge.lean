import HookAdvanceEquality

/-! # The two possible pivot sets in an equality case -/

namespace HookAudit.Gaps
open Finset Moves

variable {P H : Finset ℕ} {N n : ℕ}

theorem Frame.positions (r : Frame P H N n) : P ∪ H = Ioo 0 N := by
  apply eq_of_subset_of_card_le
  · intro i hi
    exact mem_Ioo.mpr ((mem_union.mp hi).elim (r.piv i) (r.vac i))
  rw [Nat.card_Ioo,card_union_of_disjoint r.apart]
  have := r.dim
  omega

private theorem middle (r : Frame P H N n) : Area P N n 0 := by
  exact ⟨fun h => lt_irrefl _ (r.piv _ h).1,r.volume⟩

private theorem mass_initial (V : Finset ℕ) (eq : V = Icc 1 V.card) :
    mass V = mass (range (V.card+1)) := by
  have zero : 0 ∉ V := by
    intro h
    have l := (mem_Icc.mp (eq ▸ h)).1
    omega
  have e : insert 0 V = range (V.card+1) := by
    ext i
    rw [mem_insert,mem_range]
    have iff : i ∈ V ↔ 1 ≤ i ∧ i ≤ V.card := by
      calc
        _ ↔ i ∈ Icc 1 V.card := by exact iff_of_eq (congrArg (fun X => i ∈ X) eq)
        _ ↔ _ := mem_Icc
    rw [iff]
    omega
  rw [← e,mass,mass,sum_insert zero,zero_add]

private theorem full (r : Frame P H N n)
    (le : ∀ i ∈ P, i ≤ P.card) : P = Icc 1 P.card := by
  apply eq_of_subset_of_card_le
  · exact fun i h => mem_Icc.mpr ⟨(r.piv i h).1,le i h⟩
  rw [Nat.card_Icc]
  omega

theorem Frame.hook_shape (r : Frame P H N n) (hook : n = N) :
    P = Icc 1 P.card := by
  apply full r
  intro i hi
  have := (middle r).column hi
  omega

theorem Frame.second_shape (r : Frame P H N n) (pair : n = N+1) :
    P = insert (P.card+1) (Ico 1 P.card) := by
  have max : P.card+1 ∈ P := by
    by_contra no
    have e := full r (fun i hi => by
      have := (middle r).column hi
      have ne : i ≠ P.card+1 := fun h => no (h ▸ hi)
      omega)
    have := mass_initial P e
    have := r.volume
    omega
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · refine insert_subset_iff.mpr ⟨max,?_⟩
    intro i hi
    obtain ⟨l,u⟩ := mem_Ico.mp hi
    by_contra no
    have := (middle r).pair l no max
    omega
  rw [card_insert_of_notMem (by simp),Nat.card_Ico]
  omega

theorem Frame.hook_positions (r : Frame P H N n) (hook : n = N) :
    (∀ j, 0 < j → j ≤ H.card → N-j ∈ H) ∧
    (∀ j, 0 < j → j ≤ P.card → j ∈ P) := by
  have size := r.dim
  have piv := r.hook_shape hook
  constructor
  · intro j l h
    have mem : N-j ∈ P ∪ H := by rw [r.positions,mem_Ioo]; omega
    exact (mem_union.mp mem).resolve_left (by rw [piv,mem_Icc]; omega)
  intro j l h
  rw [piv,mem_Icc]
  exact ⟨l,h⟩

theorem Frame.second_positions (r : Frame P H N n) (pair : n = N+1)
    {m : ℕ} (big : 2 ≤ m) (left : m ∣ H.card+1) (right : m ∣ P.card+1) :
    (∀ j, 0 < j → j ≤ H.card+1 → m ∣ j → N-j ∈ H) ∧
    (∀ j, 0 < j → j ≤ P.card+1 → m ∣ j → j ∈ P) := by
  have size := r.dim
  have piv := r.second_shape pair
  have skip (s : ℕ) (h : m ∣ s+1) : ¬m ∣ s := by
    intro p
    exact (by omega : m ≠ 1) (Nat.dvd_one.mp ((Nat.dvd_add_right p).mp h))
  constructor
  · intro j l h d
    have := r.tall
    have mem : N-j ∈ P ∪ H := by rw [r.positions,mem_Ioo]; omega
    have ne : j ≠ H.card := fun e => skip _ left (e ▸ d)
    exact (mem_union.mp mem).resolve_left (by rw [piv,mem_insert,mem_Ico]; omega)
  intro j l h d
  have ne : j ≠ P.card := fun e => skip _ right (e ▸ d)
  rw [piv,mem_insert,mem_Ico]
  omega

end HookAudit.Gaps
