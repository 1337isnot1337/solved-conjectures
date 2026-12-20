import Conjectures.PCFIdealRun

/-! Relabel the unused symbols at every vertex of one group. This
commutes with the next choice when the ranks are relabeled too. -/

namespace PCF
open Finset Real
noncomputable section

variable {V D : Type} [DecidableEq V] [DecidableEq D]

variable {M : System V D} {x y v : V} {c d : D} {f : V → Option D}

omit [DecidableEq D] in
def System.rename (M : System V D) (x : V) (e : Equiv.Perm D) (f : V → Option D)
    (v : V) : Option D :=
  if v ∈ M.group x then (f v).map e.symm else f v

omit [DecidableEq D] in
def System.ranks (M : System V D) (x : V) (e : Equiv.Perm D) : Equiv.Perm (V → Equiv.Perm D) :=
  Equiv.piCongrRight fun i => if i ∈ M.group x then reorder e else Equiv.refl _

omit [DecidableEq D] [DecidableEq V] in
theorem map_some (o : Option D) (e : Equiv.Perm D) (c : D) :
    o.map e.symm = some c ↔ o = some (e c) := by
  cases o <;> simp [Equiv.symm_apply_eq]

theorem System.remaining_rename (M : System V D) (x : V) (e : Equiv.Perm D)
    (he : ∀ c, c ∈ M.colors x ↔ e c ∈ M.colors x) (f : V → Option D) (v : V)
    (hv : v ∈ M.group x) (c : D) :
    c ∈ M.remaining (M.rename x e f) v ↔ e c ∈ M.remaining f v := by
  rw [mem_remaining,mem_remaining,(M.same hv).2,he]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro y
  apply forall_congr'
  intro hy
  have hm := (System.together hy).mpr hv
  rw [rename,ite_eq_left hm,Ne,Ne,map_some]

variable [Fintype D]

theorem System.insert_rename (M : System V D) (x : V) (e : Equiv.Perm D)
    (he : ∀ c, c ∈ M.colors x ↔ e c ∈ M.colors x) (f : V → Option D) (v : V)
    (ω : V → Equiv.Perm D) :
    M.insert (M.ranks x e ω) (M.rename x e f) v = M.rename x e (M.insert ω f v) := by
  funext i
  by_cases hi : i = v
  · subst i
    unfold System.insert
    rw [Function.update_self]
    by_cases hv : v ∈ M.group x
    · have eq : M.ranks x e ω v = reorder e (ω v) := by simp [ranks,hv]
      rw [eq,System.rename,ite_eq_left hv,Function.update_self]
      apply Option.ext
      intro c
      exact (pick_reorder e (M.remaining_rename x e he f v hv)).trans (map_some _ e c).symm
    have eq : M.ranks x e ω v = ω v := by simp [ranks,hv]
    have rem : M.remaining (M.rename x e f) v = M.remaining f v := by
      ext c
      rw [mem_remaining,mem_remaining]
      apply and_congr_right
      intro _
      exact forall_congr' fun y => forall_congr' fun hy => by
        rw [System.rename,ite_eq_right (mt (System.together hy).mp hv)]
    rw [eq,rem,System.rename,ite_eq_right hv,Function.update_self]
  simp [System.insert,System.rename,hi]

end
end PCF
