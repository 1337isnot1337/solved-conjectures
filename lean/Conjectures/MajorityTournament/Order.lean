module

public import Conjectures.MajorityTournament.Basic
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

/-!
# An order with the two interval bounds and a degree rule for ties
-/

@[expose] public section

noncomputable section
namespace MajorityTournament
open Finset
open scoped Classical

def interval (G : ℕ → ℕ → Prop) (x a b : ℕ) : ℕ :=
  ((Ico a b).filter (G x)).card

structure Ordered (n : ℕ) (G : ℕ → ℕ → Prop) extends Tournament (range n) G where
  left : ∀ x < n, ∀ a ≤ x, x - a ≤ 2 * interval G x a x
  right : ∀ x < n, ∀ b ≤ n, 2 * interval G x (x+1) b ≤ b - (x+1)
  tie : ∀ x < n, ∀ a ≤ x, x - a = 2 * interval G x a x →
    ∀ y, a ≤ y → y < x → deg (range n) G y ≤ deg (range n) G x

namespace Insertion
variable {α : Type*} (G : α → α → Prop) (w : α → ℕ)

def after (x : α) (b : List α) : ℕ :=
  (b.filter fun u => decide (G u x)).length

def before (x : α) (b : List α) : ℕ :=
  (b.filter fun u => decide (G x u)).length

def backlinks : List α → ℕ
  | [] => 0
  | x :: xs => after G x xs + backlinks xs

def mass (l : List α) : ℕ := (l.map w).sum

def priority : List α → ℕ
  | [] => 0
  | _ :: xs => mass w xs + priority xs

theorem link_move (x : α) (b t : List α) :
    backlinks G (b ++ x :: t) + after G x b =
    backlinks G (x :: (b ++ t)) + before G x b := by
  induction b with
  | nil => simp [before, after]
  | cons y b ih =>
    simp only [List.cons_append, backlinks, after, before, List.filter_append,
      List.filter_cons, List.length_append] at *
    split_ifs at * <;> (try simp only [List.length_cons, List.length_append] at *) <;> omega

theorem priority_move (x : α) (b t : List α) :
    priority w (b ++ x :: t) + mass w b =
    priority w (x :: (b ++ t)) + b.length * w x := by
  induction b with
  | nil => simp [mass]
  | cons y b ih =>
    simp only [List.cons_append, priority, mass, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

theorem link_ctx (p : List α) {a b : List α} (hab : a.Perm b) :
    backlinks G (p ++ a) + backlinks G b = backlinks G (p ++ b) + backlinks G a := by
  induction p with
  | nil => simp [Nat.add_comm]
  | cons x p ih =>
    have he := (hab.filter (fun y => decide (G y x))).length_eq
    simp only [List.cons_append, backlinks, after, List.filter_append, List.length_append]
    omega

theorem priority_ctx (p : List α) {a b : List α} (hab : a.Perm b) :
    priority w (p ++ a) + priority w b = priority w (p ++ b) + priority w a := by
  induction p with
  | nil => simp [Nat.add_comm]
  | cons x p ih =>
    have he := (hab.map w).sum_eq
    simp only [List.cons_append, priority, mass, List.map_append, List.sum_append]
    omega

def Best (l : List α) : Prop :=
  ∀ r : List α, r.Perm l → backlinks G r ≤ backlinks G l ∧
    (backlinks G l = backlinks G r → priority w r ≤ priority w l)

theorem exists_best (l : List α) : ∃ r : List α, r.Perm l ∧ Best G w r := by
  let F := l.permutations.toFinset
  have memF (r : List α) : r ∈ F ↔ r.Perm l := by simp [F, List.mem_permutations]
  obtain ⟨p,hp,hmax⟩ := F.exists_max_image (backlinks G) ⟨l, (memF l).mpr (.refl _)⟩
  let E := F.filter fun t => backlinks G t = backlinks G p
  have hp' : p ∈ E := mem_filter.mpr ⟨hp, rfl⟩
  obtain ⟨r,hr,hopt⟩ := E.exists_max_image (priority w) ⟨p,hp'⟩
  obtain ⟨hr', hrp⟩ := mem_filter.mp hr
  refine ⟨r, (memF r).mp hr', ?_⟩
  intro t ht
  have ht' := (memF t).mpr (ht.trans ((memF r).mp hr'))
  exact ⟨hrp.symm ▸ hmax t ht', fun h => hopt t (mem_filter.mpr ⟨ht', h.symm.trans hrp⟩)⟩

theorem move_left {l : List α} (best : Best G w l)
    (p b : List α) (x : α) (t : List α) (e : l = p ++ (b ++ x :: t)) :
    after G x b ≤ before G x b ∧
      (before G x b = after G x b → mass w b ≤ b.length * w x) := by
  subst l
  have perm : (b ++ x :: t).Perm (x :: (b ++ t)) := List.perm_middle
  have h1 := link_move G x b t
  have h2 := link_ctx G p perm
  have h3 := priority_move w x b t
  have h4 := priority_ctx w p perm
  obtain ⟨h,h'⟩ := best _ (perm.symm.append_left p)
  constructor
  · omega
  · intro he
    specialize h' (by omega)
    omega

theorem move_right {l : List α} (best : Best G w l)
    (p : List α) (x : α) (b t : List α) (e : l = p ++ (x :: (b ++ t))) :
    before G x b ≤ after G x b := by
  subst l
  have perm : (b ++ x :: t).Perm (x :: (b ++ t)) := List.perm_middle
  have h1 := link_move G x b t
  have h2 := link_ctx G p perm
  have h := (best _ (perm.append_left p)).1
  omega

end Insertion
end MajorityTournament
