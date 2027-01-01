import HookAdvanceCount

/-!
# A second application of the weak hook inequality

If the small nongaps are multiples of m, restrict the nongaps to
those multiples. This loses at most the largest hook. Therefore
it cannot lose both N and N+t as positive nongaps.
-/

namespace HookAudit.Gaps
open Finset Moves

variable {G P H : Finset ℕ} {N n m : ℕ} {f : ℕ → ℕ}

def restrictTo (G : Finset ℕ) (m n : ℕ) :=
  (range (n+1)).filter fun i => i ∈ G ∨ ¬m ∣ i

theorem restrict_closed (sem : Closed G) (m n : ℕ) : Closed (restrictTo G m n) := by
  constructor
  · simp [restrictTo,sem.zero]
  intro i hi j hj
  simp only [restrictTo,mem_filter,mem_range] at *
  rintro ⟨l,h⟩
  have a : i ∉ G := fun e => hi ⟨by omega,Or.inl e⟩
  have b : j ∉ G := fun e => hj ⟨by omega,Or.inl e⟩
  have c : m ∣ i := by_contra fun e => hi ⟨by omega,Or.inr e⟩
  have d : m ∣ j := by_contra fun e => hj ⟨by omega,Or.inr e⟩
  exact h.elim (sem.add _ a _ b) (fun no => no (dvd_add c d))

theorem Swap.score_dvd (a : Swap G P H N f)
    (small : ∀ j, 0 < j → j < N → j ∉ G → m ∣ j) : m ∣ score H f := by
  apply Finset.dvd_sum
  intro i hi
  rcases a.left i hi with h|h
  · simp [h]
  have := (a.piv _ h.1).2
  exact small _ (by omega) (by omega) h.2.2

private theorem keep (r : Core P H N) (le : N ≤ n)
    (small : ∀ j, 0 < j → j < N → j ∉ G → m ∣ j) :
    markTotal G P H N ≤ markTotal (restrictTo G m n) P H N + 1 := by
  let D := restrictTo G m n
  have same (i) (lo : 0 < i) (hi : i < N) : i ∉ D ↔ i ∉ G := by
    have l : i < n+1 := by omega
    exact ⟨fun e h => e (mem_filter.mpr ⟨mem_range.mpr l,Or.inl h⟩),
      fun h e => (mem_filter.mp e).2.elim h (fun no => no (small i lo hi h))⟩
  have side : (P.filter fun i => i ∉ D) = P.filter fun i => i ∉ G :=
    filter_congr fun i hi => same i (r.piv _ hi).1 (r.piv _ hi).2
  have top : (H.filter fun i => N-i ∉ D) = H.filter fun i => N-i ∉ G := by
    apply filter_congr
    intro i hi
    have := r.vac i hi
    exact same _ (by omega) (by omega)
  have cells : interiorMarks D P H = interiorMarks G P H := by
    apply sum_congr rfl
    intro p hp
    congr 1
    apply filter_congr
    intro i hi
    have := r.piv p hp
    by_cases lt : i < p
    · exact and_congr_right fun _ => same _ (by omega) (by omega)
    simp [lt]
  change _ ≤ markTotal D P H N + 1
  rw [markTotal,markTotal,cells,top,side]
  split_ifs <;> omega

theorem Frame.force_zero (r : Frame P H N n) (a : Swap G P H N f)
    (sem : Closed G) (cap : ∀ i ∈ G, i+2 ≤ n)
    (bad : n ≤ G.card + markTotal G P H N)
    (bound : ∀ K : Finset ℕ, Closed K → (∀ i ∈ K, i ≤ n) → K.card + markTotal K P H N ≤ n)
    (mark : N ∉ G) (exception : ¬m ∣ N)
    (small : ∀ j, 0 < j → j < N → j ∉ G → m ∣ j) : score H f = 0 := by
  let t := score H f
  have le : t+N ≤ n := (r.area a).base
  have div : m ∣ t := a.score_dvd small
  have top : t+N ∉ G := sem.add _ (a.good sem (Subset.rfl)) _ mark
  have extra : ¬m ∣ t+N := fun h => exception ((Nat.dvd_add_right div).mp h)
  by_contra pos
  change t ≠ 0 at pos
  let D := restrictTo G m n
  have sub : insert (t+N) (insert N G) ⊆ D := by
    refine insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr extra⟩,
      insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr exception⟩,?_⟩⟩
    intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (by have := cap i hi; omega),Or.inl hi⟩
  have h := card_le_card sub
  have e : t+N ∉ insert N G := by simp [pos,top]
  rw [card_insert_of_notMem e,card_insert_of_notMem mark] at h
  have size := bound D (restrict_closed sem m n) fun i hi =>
    Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hi).1)
  have c : markTotal G P H N ≤ markTotal D P H N + 1 :=
    keep r.toCore (by omega) small
  omega

end HookAudit.Gaps
