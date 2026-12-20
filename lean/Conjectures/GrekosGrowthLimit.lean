import Conjectures.GrekosGrowthSchedule
import Conjectures.GrekosGrowthOptions

/-! Every representation of n only uses the prefix through n.
The same stabilization works for arbitrary sets of deleted marks. -/

namespace GrekosOrderGrowth.Schedule

variable {h : ℕ} {k : ℕ → ℕ} {u : ℕ → Stage}

theorem fixed_live (a : Schedule h k u) (J : Set ℕ) {x n : ℕ} (hx : x ≤ (u n).R) :
    x ∈ without (basis u) (marks u) J ↔ x ∈ (u n).live J := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [a.fixed hx]
  apply and_congr_right
  intro _
  constructor
  · intro f i hi hJ
    rw [a.mark_eq (by rwa [a.count] at hi : i < n)]
    exact f i hJ
  intro f i hJ
  rcases lt_or_ge i n with hi|hi
  · rw [← a.mark_eq hi]
    exact f i (by rwa [a.count]) hJ
  exact (hx.trans_lt (a.late hi)).ne'

theorem missing (a : Schedule h k u) {n l R : ℕ} {I J : Set ℕ} (d : I ⊆ J)
    (m : (u n).Missing I l R) :
    ∃ x > R, ¬ Rep (without (basis u) (marks u) J) (l-1) x := by
  obtain ⟨x,hx,hr,f⟩ := m
  refine ⟨x,hx,fun r => f (r.restrict ?_)⟩
  intro y hy e
  exact (a.fixed_live I (hy.trans hr)).mp ⟨e.1,fun i hi => e.2 i (d hi)⟩

theorem prescribed (a : Schedule h k u) : Prescribed (basis u) (marks u) h k := by
  have good (i : ℕ) := (a.valid (i+1)).marks i (by rw [a.count]; exact Nat.lt_succ_self _)
  refine ⟨(a.valid 0).zero,fun i => (good i).1,?_,fun i =>
    (a.fixed (good i).2.1).mpr (good i).2.2.1,?_,?_⟩
  · intro i j hi
    rw [← a.mark_eq (hi.trans_le (Nat.le_succ j))]
    exact (a.valid (j+1)).distinct i j hi (by rw [a.count]; exact Nat.lt_succ_self _)
  · intro J l m n
    have r := (a.valid n).cover J l m.1 (fun i _ hi => m.2.1 i hi) n
    exact r.restrict fun _ hx => (a.fixed_live J (hx.trans (a.high n))).mpr
  intro J l m R
  rcases m.2.2 with rfl|⟨i,hi,rfl⟩
  · obtain ⟨x,hx,e⟩ := a.missing (Set.empty_subset J) (a.next R).basic
    exact ⟨x,(a.high R).trans_lt hx,e⟩
  have g := (a.next (R+i)).marks_miss i (by rw [a.count]; omega)
  obtain ⟨x,hx,e⟩ := a.missing (Set.singleton_subset_iff.mpr hi) g
  exact ⟨x,(Nat.le_add_right R i).trans_lt ((a.high _).trans_lt hx),e⟩

end GrekosOrderGrowth.Schedule
