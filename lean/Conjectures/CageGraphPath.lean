import Conjectures.CageGraphBasic

namespace MooreGap.Cage.Graph
open Finset SimpleGraph EvenWalk
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {u v w : V}

theorem split_walk {p q : G.Walk u w} {s t : G.Walk w v} (len : p.length = q.length)
    (eq : p.append s = q.append t) : p = q ∧ s = t := by
  induction p with
  | nil =>
    cases q with
    | nil => exact ⟨rfl,eq⟩
    | cons => simp at len
  | @cons x y z e p ih =>
    cases q with
    | nil => simp at len
    | @cons _ b _ f q =>
      have h := congrArg SimpleGraph.Walk.snd eq
      rw [SimpleGraph.Walk.cons_append,SimpleGraph.Walk.cons_append,
        SimpleGraph.Walk.snd_cons,SimpleGraph.Walk.snd_cons] at h
      subst b
      rw [SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_cons] at len
      have tail : p.append s = q.append t := by simpa using eq
      obtain ⟨rfl,st⟩ := ih (Nat.succ.inj len) tail
      exact ⟨rfl,st⟩

theorem reverse_extend {p : G.Walk w v} {t : G.Walk w u}
    (rp : Walk.Reduced p) (rt : Walk.Reduced t) (diff : t.snd ≠ p.snd) :
    Walk.Reduced (t.reverse.append p) := by
  induction t with
  | nil => exact rp
  | @cons a b x e t ih =>
    rw [SimpleGraph.Walk.reverse_cons, ← SimpleGraph.Walk.append_assoc,
      SimpleGraph.Walk.cons_nil_append]
    rw [SimpleGraph.Walk.snd_cons] at diff
    exact ih (p:=p.cons e.symm) ⟨diff.symm,rp⟩ rt.2 (by rw [SimpleGraph.Walk.snd_cons]; exact rt.1)

theorem midpoint {p q : G.Walk w v} (rp : Walk.Reduced p) (rq : Walk.Reduced q)
    (diff : p.snd ≠ q.snd) {k r : ℕ}
    (lp : p.length = r+k) (lq : q.length + k = r) :
    ∃ (u : V) (a b : G.Walk u v), a.length = r ∧ b.length = r ∧
      Walk.Reduced a ∧ Walk.Reduced b ∧ a ≠ b := by
  induction k generalizing w with
  | zero =>
    exact ⟨w,p,q,lp,lq,rp,rq,fun eq => diff (congrArg SimpleGraph.Walk.snd eq)⟩
  | succ k ih =>
    cases p with
    | nil => simp at lp
    | @cons _ a _ e p =>
      rw [SimpleGraph.Walk.length_cons] at lp
      rw [SimpleGraph.Walk.snd_cons] at diff
      exact ih (p:=p) (q:=q.cons e.symm) rp.2 ⟨diff.symm,rq⟩
        (by rw [SimpleGraph.Walk.snd_cons]; exact rp.1)
        (by omega) (by rw [SimpleGraph.Walk.length_cons]; omega)

end
end MooreGap.Cage.Graph
