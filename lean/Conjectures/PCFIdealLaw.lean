import Conjectures.PCFIdealChoice

/-! Relabeling all ranks in one group commutes with every step
in the order. The resulting symmetry acts on the original uniform
sample space, including when different groups share symbols. -/

namespace PCF
open Finset Real
noncomputable section

variable {V D : Type} [DecidableEq V] [DecidableEq D]

variable {Ω : Type}
variable {M : System V D} {x y v : V} {c d : D} {f : V → Option D}

structure System.Law (M : System V D) (F : Ω → V → Option D) : Prop where
  valid : ∀ ω, M.Valid (F ω)
  full : ∀ ω x, ∃ c, F ω x = some c
  swap : ∀ x, ∀ c ∈ M.colors x, ∀ d ∈ M.colors x, ∃ e : Equiv.Perm Ω,
    ∀ ω y, F (e ω) y = if y ∈ M.group x then (F ω y).map (Equiv.swap c d) else F ω y

variable [Fintype D]

theorem System.run_rename (M : System V D) (x : V) (e : Equiv.Perm D)
    (he : ∀ c, c ∈ M.colors x ↔ e c ∈ M.colors x) (l : List V)
    (f : V → Option D) (ω : V → Equiv.Perm D) :
    l.foldl (M.insert (M.ranks x e ω)) (M.rename x e f) =
      M.rename x e (l.foldl (M.insert ω) f) := by
  induction l generalizing f with
  | nil => rfl
  | cons y l ih =>
    rw [List.foldl_cons,List.foldl_cons,M.insert_rename x e he,ih]

theorem System.ideal_law (M : System V D) (l : List V) (nd : l.Nodup) (full : ∀ v, v ∈ l) :
    M.Law (M.ideal l) := by
  refine ⟨M.ideal_valid l,fun ω x => M.ideal_uses nd ω (full x),?_⟩
  intro x c hc d hd
  let τ := Equiv.swap c d
  refine ⟨M.ranks x τ, fun ω y => ?_⟩
  have empty : M.rename x τ (fun _ => none) = (fun _ => none) := by
    funext i; simp [rename]
  have eq := M.run_rename x τ (swap_mem hc hd) l (fun _ => none) ω
  rw [empty] at eq
  unfold ideal
  rw [eq,rename]
  simp only [τ,Equiv.symm_swap]

end
end PCF
