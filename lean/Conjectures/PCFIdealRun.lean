import Conjectures.PCFIdealValid

/-! Correctness for every order of exposure and every choice of
the permutations, including orders supplied by a schedule. -/

namespace PCF
open Finset Real
noncomputable section

variable {V D : Type} [DecidableEq V] [DecidableEq D]

variable {M : System V D} {x y v : V} {c d : D} {f : V → Option D}

variable [Fintype D]

theorem System.Valid.run (h : M.Valid f) (l : List V) (ω : V → Equiv.Perm D) :
    M.Valid (l.foldl (M.insert ω) f) := by
  induction l generalizing f with
  | nil => exact h
  | cons z l ih => exact ih (h.insert ω z)

theorem System.ideal_valid (M : System V D) (l : List V) (ω : V → Equiv.Perm D) :
    M.Valid (M.ideal l ω) :=
  System.Valid.run (f:=fun _ => none) ⟨by simp,by simp⟩ l ω

theorem System.run_off (M : System V D) (l : List V) (ω : V → Equiv.Perm D)
    (f : V → Option D) (v : V) (hv : v ∉ l) :
    l.foldl (M.insert ω) f v = f v := by
  induction l generalizing f with
  | nil => rfl
  | cons z l ih =>
    simp only [List.mem_cons,not_or] at hv
    rw [List.foldl_cons,ih _ hv.2]
    exact Function.update_of_ne hv.1 _ _

theorem System.run_uses (M : System V D) (ω : V → Equiv.Perm D)
    {l : List V} (nd : l.Nodup) (fresh : ∀ v ∈ l, f v = none) (hv : v ∈ l) :
    ∃ c, l.foldl (M.insert ω) f v = some c := by
  induction l generalizing f with
  | nil => simp at hv
  | cons z l ih =>
    obtain ⟨out,nd'⟩ := List.nodup_cons.mp nd
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hv with rfl|hv
    · rw [M.run_off l ω _ _ out,System.insert,Function.update_self]
      obtain ⟨c,_,hc⟩ := pick_exists (M.room (fresh _ (List.mem_cons.mpr (Or.inl rfl)))) (ω v)
      exact ⟨c,hc⟩
    refine ih nd' (fun i hi => ?_) hv
    have ne : i ≠ z := by rintro rfl; exact out hi
    rw [System.insert,Function.update_of_ne ne]
    exact fresh _ (List.mem_cons_of_mem _ hi)

theorem System.ideal_uses (M : System V D) {l : List V} (nd : l.Nodup)
    (ω : V → Equiv.Perm D) (hv : v ∈ l) : ∃ c, M.ideal l ω v = some c :=
  M.run_uses (f:=fun _ => none) ω nd (fun _ _ => rfl) hv

end
end PCF
