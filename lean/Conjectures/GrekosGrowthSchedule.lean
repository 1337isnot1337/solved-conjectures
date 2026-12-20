import Conjectures.GrekosGrowthStage

/-! Iterating the finite construction. After step n the first n marks
and all membership decisions through the cutoff are permanent. -/

namespace GrekosOrderGrowth
noncomputable section

structure Schedule (h : ℕ) (k : ℕ → ℕ) (u : ℕ → Stage) : Prop where
  start : u 0 = Stage.first
  valid : ∀ n, (u n).Valid h k
  next : ∀ n, (u n).Later (u (n+1)) h k

namespace Schedule

variable {h : ℕ} {k : ℕ → ℕ} {u : ℕ → Stage}

theorem build (hh : 3 ≤ h) (hk : ∀ i, h ≤ k i ∧ k i ≤ 2*h-2)
    (block : BlockSupply h) (supply : GapSupply h) : ∃ u, Schedule h k u := by
  let V := {s : Stage // s.Valid h k}
  have step : ∀ s : V, ∃ t : V, s.val.Later t.val h k := by
    intro s
    obtain ⟨t,v,e⟩ := s.property.later block supply hh hk
    exact ⟨⟨t,v⟩,e⟩
  let v : ℕ → V := Nat.rec ⟨Stage.first,Stage.valid_first hh k⟩
    (fun _ s => Classical.choose (step s))
  exact ⟨fun n => (v n).val, rfl,fun n => (v n).property,
    fun n => Classical.choose_spec (step (v n))⟩

theorem count (a : Schedule h k u) (n : ℕ) : (u n).count = n := by
  induction n with
  | zero => rw [a.start]; rfl
  | succ n ih => rw [(a.next n).step,ih]

theorem high (a : Schedule h k u) (n : ℕ) : n ≤ (u n).R := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact ih.trans_lt (a.next n).grow

theorem persists (a : Schedule h k u) {n t : ℕ} (ht : n ≤ t) :
    (u n).Extends (u t) := by
  induction ht with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (a.next _).toExtends

def basis (u : ℕ → Stage) : Set ℕ := {x | x ∈ (u x).A}
def marks (u : ℕ → Stage) (i : ℕ) : ℕ := (u (i+1)).b i

theorem fixed (a : Schedule h k u) {x n : ℕ} (hx : x ≤ (u n).R) :
    x ∈ basis u ↔ x ∈ (u n).A := by
  rcases le_total n x with z|z
  · exact (a.persists z).same x hx
  exact ((a.persists z).same x (a.high x)).symm

theorem mark_eq (a : Schedule h k u) {i n : ℕ} (hi : i < n) :
    (u n).b i = marks u i :=
  (a.persists (show i+1 ≤ n from hi)).marks i (by rw [a.count]; exact Nat.lt_succ_self i)

theorem late (a : Schedule h k u) {i n : ℕ} (hi : n ≤ i) :
    (u n).R < marks u i :=
  (a.persists (hi.trans (Nat.le_succ _))).fresh i (by rw [a.count]; exact hi)
    (by rw [a.count]; exact Nat.lt_succ_self i)

end Schedule
end
end GrekosOrderGrowth
